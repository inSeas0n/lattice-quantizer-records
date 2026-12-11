#!/usr/bin/env python3
"""Checks a local-minimum certificate (format lq-local-min-1).

  check_local.py CERT.json

Exit 0 and a line starting ACCEPT, or exit 1 and a line starting REJECT.  The checks are the
hypotheses of the Lean theorem certificate_endpoint_int (lean/LatticeQuantizer/Certificate.lean)
other than G(L) < g, which check_pair.py certifies:

  1. the Gram matrix A is an integer symmetric positive definite matrix;
  2. every generator U is an integer matrix with U A U^T = A;
  3. the maps S -> U S U^T of the symmetric matrices over F_p have a commutant of dimension at
     most 2, bounded by the paper's Lemma 6(b), the cyclic-vector bound;
  4. the pair-bound certificate named by this one has the same Gram matrix; the smallest norm
     with a positive count is lam, and its claimed bound is g;
  5. (2 (n+1)(n+2) g)^n det A <= (n lam)^n, in exact rational arithmetic.

Exact arithmetic only: Python integers and fractions, and numpy int64 arithmetic mod a prime p
with N p^2 < 2^62.  This program reads the pair-bound certificate but does not check it.
"""
import json
import os
import sys
from fractions import Fraction

import numpy as np


class Reject(Exception):
    pass


def need(cond, why):
    if not cond:
        raise Reject(why)


def is_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def int_matrix(M, n, what):
    need(isinstance(M, list) and len(M) == n, what + ": not an n x n matrix")
    for row in M:
        need(isinstance(row, list) and len(row) == n and all(is_int(x) for x in row),
             what + ": not an integer n x n matrix")
    return M


def leading_minors(A):
    """Leading principal minors of an integer matrix, by fraction-free (Bareiss) elimination
    without pivoting; stops at the first non-positive one."""
    n = len(A)
    M = [row[:] for row in A]
    minors = []
    prev = 1
    for k in range(n):
        if M[k][k] <= 0:
            minors.append(M[k][k])
            return minors
        minors.append(M[k][k])
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return minors


def matmul(X, Y):
    n, m, k = len(X), len(Y), len(Y[0])
    return [[sum(X[i][t] * Y[t][j] for t in range(m)) for j in range(k)] for i in range(n)]


def transpose(X):
    return [list(r) for r in zip(*X)]


def is_prime(p):
    if p < 2:
        return False
    i = 2
    while i * i <= p:
        if p % i == 0:
            return False
        i += 1
    return True


def rho(U, n, p):
    """N x N matrix mod p of S -> U S U^T in the basis E_ii, E_ij + E_ji (i < j); column c holds
    the coordinates of the image of basis element c."""
    Un = np.array(U, dtype=object)
    idx = [(i, i) for i in range(n)] + [(i, j) for i in range(n) for j in range(i + 1, n)]
    N = len(idx)
    R = np.zeros((N, N), dtype=np.int64)
    for c, (i, j) in enumerate(idx):
        ui = [U[a][i] for a in range(n)]
        uj = [U[a][j] for a in range(n)]
        for r, (a, b) in enumerate(idx):
            v = ui[a] * ui[b] if i == j else ui[a] * uj[b] + uj[a] * ui[b]
            R[r, c] = v % p
    return R


class Echelon:
    """Incremental row space mod p (rows kept reduced with distinct pivot columns)."""

    def __init__(self, width, p):
        self.p = p
        self.rows = np.zeros((0, width), dtype=np.int64)
        self.pivots = []

    def reduce(self, v):
        v = v % self.p
        for k, piv in enumerate(self.pivots):
            if v[piv]:
                v = (v - v[piv] * self.rows[k]) % self.p
        return v

    def add(self, v):
        v = self.reduce(np.array(v, dtype=np.int64))
        nz = np.flatnonzero(v)
        if len(nz) == 0:
            return False
        piv = int(nz[0])
        v = (v * pow(int(v[piv]), self.p - 2, self.p)) % self.p
        self.rows = np.vstack([self.rows, v])
        self.pivots.append(piv)
        return True

    @property
    def rank(self):
        return len(self.pivots)


def inverse_mod(M, p):
    N = len(M)
    aug = np.concatenate([M % p, np.eye(N, dtype=np.int64)], axis=1)
    for c in range(N):
        nz = np.flatnonzero(aug[c:, c])
        need(len(nz) > 0, "internal: basis matrix singular mod p")
        piv = c + int(nz[0])
        if piv != c:
            aug[[c, piv]] = aug[[piv, c]]
        aug[c] = (aug[c] * pow(int(aug[c, c]), p - 2, p)) % p
        rows = np.flatnonzero(aug[:, c])
        rows = rows[rows != c]
        if len(rows):
            aug[rows] = (aug[rows] - np.outer(aug[rows, c], aug[c])) % p
    return aug[:, N:]


def commutant_bound(Rs, p, w, max_pairs):
    """The cyclic-vector bound (the paper's Lemma 6(b)) over F_p: an upper bound for the dimension
    of the commutant of the matrices Rs, or None if the vector w does not generate the whole space."""
    N = len(w)
    ech = Echelon(N, p)
    if not ech.add(w):
        return None, 0
    basis = [w % p]
    T = [np.eye(N, dtype=np.int64)]
    tree = set()
    todo = 0
    while todo < len(basis) and len(basis) < N:
        for k, R in enumerate(Rs):
            if len(basis) == N:
                break
            v = (R @ basis[todo]) % p
            if ech.add(v):
                basis.append(v)
                T.append((R @ T[todo]) % p)
                tree.add((k, todo))
        todo += 1
    if len(basis) < N:
        return None, 0
    Binv = inverse_mod(np.array(basis, dtype=np.int64).T, p)
    ker = Echelon(N, p)          # row space of the stacked matrices; kernel dimension = N - rank
    used = 0
    for i in range(N):
        for k, R in enumerate(Rs):
            if (k, i) in tree:
                continue
            a = (Binv @ ((R @ basis[i]) % p)) % p          # R_k b_i = sum_j a_j b_j
            C = (R @ T[i]) % p
            for j0 in range(0, N, 32):
                chunk = np.stack(T[j0:j0 + 32])
                C = (C - np.tensordot(a[j0:j0 + 32], chunk, axes=(0, 0))) % p
            for row in C:
                ker.add(row)
                if ker.rank >= N - 2:
                    break
            used += 1
            if ker.rank >= N - 2 or used >= max_pairs:
                return N - ker.rank, used
    return N - ker.rank, used


def check(path):
    with open(path) as f:
        cert = json.load(f)
    need(isinstance(cert, dict), "certificate is not an object")
    need(cert.get("format") == "lq-local-min-1", "format is not lq-local-min-1")
    n = cert.get("n")
    need(is_int(n) and n >= 2, "n is not an integer >= 2")
    need(n <= 64, "n > 64 is not supported by this checker")
    A = int_matrix(cert.get("gram"), n, "gram")
    need(all(A[i][j] == A[j][i] for i in range(n) for j in range(n)), "gram is not symmetric")
    minors = leading_minors(A)
    need(len(minors) == n and all(m > 0 for m in minors), "gram is not positive definite")
    D = minors[-1]
    gens = cert.get("generators")
    need(isinstance(gens, list) and len(gens) >= 1, "generators missing")
    for k, U in enumerate(gens):
        int_matrix(U, n, "generator %d" % k)
        need(matmul(matmul(U, A), transpose(U)) == A, "generator %d does not preserve the Gram matrix" % k)

    # 3. the commutant
    N = n * (n + 1) // 2
    p = cert.get("prime")
    need(is_int(p), "prime is not an integer")
    if not (1000 < p < 2 ** 26 and is_prime(p)):
        p = 1000003
    need(N * (p - 1) ** 2 < 2 ** 62, "internal: prime too large for int64 arithmetic")
    Rs = [rho(U, n, p) for U in gens]
    bound = None
    seeds = []
    for c in (0, n, 1):                     # E_11; E_12 + E_21; E_22
        w = np.zeros(N, dtype=np.int64)
        w[c % N] = 1
        seeds.append(w)
    w = np.zeros(N, dtype=np.int64)
    w[0] = 1
    w[N - 1] = 1
    seeds.append(w)
    used = 0
    for w in seeds:
        b, used = commutant_bound(Rs, p, w, max_pairs=40)
        if b is not None and (bound is None or b < bound):
            bound = b
        if bound is not None and bound <= 2:
            break
    need(bound is not None, "no seed vector generates the space of symmetric matrices mod %d" % p)
    need(bound <= 2, "commutant dimension bound is %d > 2 (prime %d)" % (bound, p))

    # 4. the pair-bound certificate
    pb_name = cert.get("pair_bound")
    need(isinstance(pb_name, str) and pb_name, "pair_bound missing")
    pb_path = os.path.join(os.path.dirname(os.path.abspath(path)), pb_name)
    need(os.path.isfile(pb_path), "pair-bound certificate not found")
    with open(pb_path) as f:
        pb = json.load(f)
    need(isinstance(pb, dict) and pb.get("format") == "lq-pair-bound-1", "pair_bound: wrong format")
    need(pb.get("kind") == "gram", "pair_bound: kind is not gram")
    need(pb.get("n") == n, "pair_bound: different n")
    need(pb.get("gram") == A, "pair_bound: different Gram matrix")
    counts = pb.get("counts")
    need(isinstance(counts, dict) and counts, "pair_bound: counts missing")
    norms = []
    for key, val in counts.items():
        need(isinstance(key, str) and key.isdigit() and is_int(val), "pair_bound: bad counts entry")
        if val > 0:
            norms.append(int(key))
    need(norms and min(norms) >= 1, "pair_bound: no positive count")
    lam = min(norms)
    gs = pb.get("claimed_upper_bound")
    need(isinstance(gs, str), "pair_bound: claimed_upper_bound is not a string")
    try:
        g = Fraction(gs)
    except (ValueError, ZeroDivisionError):
        raise Reject("pair_bound: claimed_upper_bound is not a rational")
    need(g > 0, "pair_bound: claimed_upper_bound is not positive")

    # 5. (2 (n+1)(n+2) g)^n D <= (n lam)^n
    lhs = (2 * (n + 1) * (n + 2) * g) ** n * D
    rhs = Fraction(n * lam) ** n
    thr = n * lam / (2 * (n + 1) * (n + 2) * float(D) ** (1.0 / n))
    need(lhs <= rhs, "the inequality of step 5 fails: g = %s, threshold about %.6f" % (gs, thr))
    return ("ACCEPT %s: n=%d det=%d lam=%d g=%s threshold~%.6f margin~%.4f%% generators=%d "
            "commutant<=2 (p=%d, pairs=%d)" % (cert.get("name", ""), n, D, lam, gs, thr,
                                               100 * (thr / float(g) - 1), len(gens), p, used))


def main(argv):
    if len(argv) != 2:
        print("usage: check_local_a.py CERT.json")
        return 2
    try:
        print(check(argv[1]))
        return 0
    except Reject as e:
        print("REJECT %s: %s" % (argv[1], e))
        return 1
    except (OSError, ValueError, KeyError, TypeError) as e:
        print("REJECT %s: unreadable certificate (%s)" % (argv[1], e.__class__.__name__))
        return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
