#!/usr/bin/env python3
"""Checks that the Gram matrices in certs/ are those of the named lattices (paper, Appendix D).

  identify.py identify.json            exit 0 and lines starting ok, or exit 1 and a REJECT line
  identify.py identify.json --corrupt  checks that every corrupted copy of the data is rejected

For each certificate certs/NAME.json, in exact integer and rational arithmetic:

  A2, D4, E6, E7  the Gram matrix is the Cartan matrix of the Dynkin diagram below;
  E6dual, E7dual  Y (s C^-1) Y^T = gram for the recorded integer Y with det Y = +-1, where C is
                  the Cartan matrix of E6 or E7 and s = 3 or 2: the lattice is sqrt(s) E6* or
                  sqrt(s) E7*;
  E8, Leech       the Gram matrix is even with determinant 1 (rank 8 or 24); check_pair.py's
                  enumeration gives the minimal norm (4 for the Leech lattice, so no roots);
  BW16            B B^T = 2 gram for the recorded integer basis B, whose rows lie in
                  L = {x in Z^16 : x mod 2 in RM(1,4), sum x = 0 mod 4}, and |det B| = 2^12, the
                  index of L in Z^16, so the rows of B are a basis of L and gram is L with norm
                  x.x/2;
  Lambda23        the 23 recorded integer rows of B', in the coordinates of the Leech
                  certificate, have Gram matrix B' A B'^T (A the Leech Gram matrix) equal to gram, are
                  orthogonal to the first basis vector e of A, which has norm 4, and with the
                  recorded completion row form a 24 x 24 matrix of determinant +-1. So they are a
                  basis of the vectors of the Leech lattice orthogonal to the minimal vector e.
"""
import copy
import json
import os
import sys
from fractions import Fraction

EDGES = {  # Dynkin diagrams, nodes 0..n-1
    'A2': (2, [(0, 1)]),
    'D4': (4, [(0, 1), (1, 2), (1, 3)]),
    'E6': (6, [(0, 1), (1, 2), (2, 3), (3, 4), (2, 5)]),
    'E7': (7, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (2, 6)]),
}
DUALS = {'E6dual': ('E6', 3), 'E7dual': ('E7', 2)}


class Reject(Exception):
    pass


def require(ok, why):
    if not ok:
        raise Reject(why)


def int_matrix(M, rows, cols, what):
    require(isinstance(M, list) and len(M) == rows and all(isinstance(r, list) and len(r) == cols
            and all(type(x) is int for x in r) for r in M), what + ': not a %d x %d integer matrix' % (rows, cols))
    return M


def mul(A, B):
    Bt = list(zip(*B))
    return [[sum(a * b for a, b in zip(r, c)) for c in Bt] for r in A]


def tr(A):
    return [list(r) for r in zip(*A)]


def det(M):
    """Bareiss elimination, exact for integer matrices."""
    M = [list(r) for r in M]; n = len(M); sign, prev = 1, 1
    for k in range(n - 1):
        if M[k][k] == 0:
            for i in range(k + 1, n):
                if M[i][k] != 0:
                    M[k], M[i] = M[i], M[k]; sign = -sign; break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]


def inverse(M):
    n = len(M); A = [[Fraction(x) for x in r] + [Fraction(int(i == j)) for j in range(n)] for i, r in enumerate(M)]
    for k in range(n):
        p = next(i for i in range(k, n) if A[i][k] != 0)
        A[k], A[p] = A[p], A[k]
        piv = A[k][k]; A[k] = [x / piv for x in A[k]]
        for i in range(n):
            if i != k and A[i][k] != 0:
                f = A[i][k]; A[i] = [x - f * y for x, y in zip(A[i], A[k])]
    return [r[n:] for r in A]


def cartan(name):
    n, edges = EDGES[name]
    C = [[2 * int(i == j) for j in range(n)] for i in range(n)]
    for i, j in edges:
        C[i][j] = C[j][i] = -1
    return C


def rm14():
    """The 32 words of the Reed-Muller code RM(1,4): spanned by the all-ones word and the four
    coordinate functions on F_2^4, points in lexicographic order."""
    pts = [((p >> 3) & 1, (p >> 2) & 1, (p >> 1) & 1, p & 1) for p in range(16)]
    gens = [[1] * 16] + [[q[k] for q in pts] for k in range(4)]
    words = set()
    for m in range(32):
        w = [0] * 16
        for k in range(5):
            if m >> k & 1:
                w = [(a + b) % 2 for a, b in zip(w, gens[k])]
        words.add(tuple(w))
    return words


def even_unimodular(A, n, name):
    int_matrix(A, n, n, name)
    require(A == tr(A), name + ': Gram matrix not symmetric')
    require(all(A[i][i] % 2 == 0 for i in range(n)), name + ': Gram matrix not even')
    require(det(A) == 1, name + ': determinant %d, not 1' % det(A))


def check(data, grams):
    out = []
    require(data.get('format') == 'lq-identify-1', 'format is not lq-identify-1')
    for name in EDGES:
        require(grams[name] == cartan(name), name + ': Gram matrix is not the Cartan matrix')
    out.append('A2, D4, E6, E7: the Gram matrices are the Cartan matrices')
    for name, (root, s) in DUALS.items():
        d = data[name]; n = EDGES[root][0]
        require([tuple(e) for e in d['cartan_edges']] == EDGES[root][1] and d['scale'] == s,
                name + ': not the diagram of %s with scale %d' % (root, s))
        sCinv = [[s * x for x in r] for r in inverse(cartan(root))]
        require(all(x.denominator == 1 for r in sCinv for x in r), name + ': s C^-1 is not integral')
        sCinv = [[int(x) for x in r] for r in sCinv]
        Y = int_matrix(d['Y'], n, n, name + ' Y')
        dY = det(Y)
        require(dY in (1, -1), name + ': det Y = %d' % dY)
        require(mul(mul(Y, sCinv), tr(Y)) == grams[name], name + ': Y (s C^-1) Y^T is not the Gram matrix')
        out.append('%s: Y (%d C^-1) Y^T = gram, det Y = %d: sqrt(%d) %s*' % (name, s, dY, s, root))
    even_unimodular(grams['E8'], 8, 'E8')
    out.append('E8: even, determinant 1, rank 8')
    B = int_matrix(data['BW16']['B'], 16, 16, 'BW16 B')
    code = rm14()
    require(len(code) == 32 and all(sum(w) % 2 == 0 for w in code), 'RM(1,4) is wrong')
    for x in B:
        require(tuple(v % 2 for v in x) in code, 'BW16: a basis row is not in RM(1,4) mod 2')
        require(sum(x) % 4 == 0, 'BW16: a basis row has sum not divisible by 4')
    dB = det(B)
    require(abs(dB) == 2 ** 12, 'BW16: |det B| = %d, not 2^12' % abs(dB))
    require(mul(B, tr(B)) == [[2 * x for x in r] for r in grams['BW16']], 'BW16: B B^T is not 2 gram')
    out.append('BW16: rows of B in Construction B of RM(1,4), |det B| = 2^12, B B^T = 2 gram')
    A = grams['Leech']
    even_unimodular(A, 24, 'Leech')
    out.append('Leech: even, determinant 1, rank 24')
    d = data['Lambda23']
    require(d['leech'] == 'Leech' and d['vector'] == 0, 'Lambda23: not the first basis vector of Leech')
    require(A[0][0] == 4, 'Lambda23: the first basis vector of Leech does not have norm 4')
    Cm = int_matrix(d['B_prime'], 23, 24, "Lambda23 B'")
    y = d['completion']
    require(isinstance(y, list) and len(y) == 24 and all(type(v) is int for v in y), 'Lambda23: bad completion')
    CA = mul(Cm, A)
    require(all(r[0] == 0 for r in CA), 'Lambda23: a vector is not orthogonal to the first basis vector')
    require(mul(CA, tr(Cm)) == grams['Lambda23'], "Lambda23: B' A B'^T is not the Gram matrix")
    dP = det(Cm + [y])
    require(dP in (1, -1), 'Lambda23: completed matrix has determinant %d' % dP)
    out.append("Lambda23: gram = B' A B'^T for a basis B' of the Leech vectors orthogonal to a norm-4 vector")
    return out


def corruptions(data, grams):
    """(description, data, grams) for corrupted copies, each of which check() must reject."""
    out = []

    def add(what, f):
        d, g = copy.deepcopy(data), copy.deepcopy(grams)
        f(d, g); out.append((what, d, g))
    add('E6 Gram entry changed', lambda d, g: g['E6'][0].__setitem__(1, 0))
    add('E6dual Y entry changed', lambda d, g: d['E6dual']['Y'][0].__setitem__(0, d['E6dual']['Y'][0][0] + 1))
    add('E6dual diagram of D-type', lambda d, g: d['E6dual'].__setitem__('cartan_edges', [[0, 1], [1, 2], [2, 3], [3, 4], [3, 5]]))
    add('E7dual scale 3', lambda d, g: d['E7dual'].__setitem__('scale', 3))
    add('E7dual Y row doubled', lambda d, g: d['E7dual'].__setitem__('Y', [[2 * x for x in d['E7dual']['Y'][0]]] + d['E7dual']['Y'][1:]))
    add('E8 diagonal entry odd', lambda d, g: (g['E8'][0].__setitem__(0, 3)))
    add('BW16 basis entry changed by 1', lambda d, g: d['BW16']['B'][0].__setitem__(0, d['BW16']['B'][0][0] + 1))
    add('BW16 basis entry changed by 4', lambda d, g: d['BW16']['B'][0].__setitem__(0, d['BW16']['B'][0][0] + 4))
    add('BW16 basis row doubled', lambda d, g: d['BW16'].__setitem__('B', [[2 * x for x in d['BW16']['B'][0]]] + d['BW16']['B'][1:]))
    add('BW16 Gram entry changed', lambda d, g: (g['BW16'][0].__setitem__(1, g['BW16'][0][1] + 1), g['BW16'][1].__setitem__(0, g['BW16'][1][0] + 1)))
    add('Leech diagonal entry 2', lambda d, g: g['Leech'][1].__setitem__(1, 2))
    add('Lambda23 vector not orthogonal', lambda d, g: d['Lambda23']['B_prime'][0].__setitem__(0, d['Lambda23']['B_prime'][0][0] + 1))
    add("Lambda23 B' row replaced by a sum", lambda d, g: d['Lambda23']['B_prime'].__setitem__(0, [a + b for a, b in zip(d['Lambda23']['B_prime'][0], d['Lambda23']['B_prime'][1])]))
    add('Lambda23 completion zero', lambda d, g: d['Lambda23'].__setitem__('completion', [0] * 24))
    add('Lambda23 Gram entry changed', lambda d, g: (g['Lambda23'][0].__setitem__(1, g['Lambda23'][0][1] + 1), g['Lambda23'][1].__setitem__(0, g['Lambda23'][1][0] + 1)))
    add('Lambda23 another basis vector of Leech', lambda d, g: d['Lambda23'].__setitem__('vector', 1))
    add('wrong format', lambda d, g: d.__setitem__('format', 'lq-identify-0'))
    return out


def main(argv):
    if len(argv) not in (2, 3) or (len(argv) == 3 and argv[2] != '--corrupt'):
        print('usage: identify.py identify.json [--corrupt]'); return 2
    path = argv[1]
    data = json.load(open(path))
    certs = os.path.join(os.path.dirname(os.path.abspath(path)), 'certs')
    names = list(EDGES) + list(DUALS) + ['E8', 'BW16', 'Lambda23', 'Leech']
    grams = {k: json.load(open(os.path.join(certs, k + '.json')))['gram'] for k in names}
    if len(argv) == 3:
        bad = corruptions(data, grams)
        for what, d, g in bad:
            try:
                check(d, g)
            except (Reject, KeyError, TypeError, ValueError, IndexError, StopIteration):
                continue
            print('FAIL: corrupted identification not rejected: ' + what); return 1
        print('ok: all %d corrupted identifications rejected' % len(bad)); return 0
    try:
        lines = check(data, grams)
    except (Reject, KeyError, TypeError, ValueError, IndexError, StopIteration) as e:
        print('REJECT ' + str(e)); return 1
    for line in lines:
        print('ok: ' + line)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
