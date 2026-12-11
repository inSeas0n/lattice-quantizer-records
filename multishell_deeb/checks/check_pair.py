#!/usr/bin/env python3
"""Checks a pair-bound certificate (format lq-pair-bound-1): an upper bound g for G(L).

Usage: check_pair.py CERT.json [--counter PATH] [--threads N] [--prec BITS]

Prints a line starting ACCEPT and exits 0 if every check passes; otherwise prints a line
starting REJECT with the reason and exits 1.  The bound is the paper's pair bound (Section 4,
proof in Appendix C).  Exact data are Python integers and Fractions; every real number is a
python-flint arb ball, so the final comparison is rigorous.  The vector counts are recomputed by
count_norms (PATH), never taken from the certificate; README.md, "The enumeration", explains why
the enumeration is complete.
"""
import json
import math
import os
import subprocess
import sys
from fractions import Fraction

from flint import arb, ctx, fmpq


class Reject(Exception):
    pass


def need(cond, why):
    if not cond:
        raise Reject(why)


def arb_q(x):
    x = Fraction(x)
    return arb(fmpq(x.numerator, x.denominator))


# ---------------------------------------------------------------- exact lattice data

def exact_ldl(G):
    """G = M diag(r) M^T with M unit lower triangular, in Fractions; rejects unless all r > 0."""
    n = len(G)
    mu = [[Fraction(0)] * n for _ in range(n)]
    r = [Fraction(0)] * n
    for i in range(n):
        for j in range(i):
            s = Fraction(G[i][j]) - sum(mu[i][k] * mu[j][k] * r[k] for k in range(j))
            mu[i][j] = s / r[j]
        r[i] = Fraction(G[i][i]) - sum(mu[i][k] ** 2 * r[k] for k in range(i))
        need(r[i] > 0, "Gram matrix is not positive definite")
        mu[i][i] = Fraction(1)
    return mu, r


def inverse_diagonal(mu, r):
    """Diagonal of G^{-1}: (G^{-1})_kk = sum_i w_i^2 / r_i with w the k-th column of M^{-1}."""
    n = len(r)
    out = []
    for k in range(n):
        w = [Fraction(0)] * n
        w[k] = Fraction(1)
        for i in range(k + 1, n):
            w[i] = -sum(mu[i][j] * w[j] for j in range(k, i))
        out.append(sum(w[i] ** 2 / r[i] for i in range(k, n)))
    return out


def isqrt_floor(x):
    """floor(sqrt(x)) for a nonnegative Fraction."""
    return math.isqrt(x.numerator // x.denominator)


def rounding_bound(mu, r, ginv, B):
    """Upper bound for the floating-point error of a partial sum in count_norms along the path
    of any vector of norm <= B (README.md, "The enumeration").  Evaluated in floating point with a
    factor 2 of margin; the result is many orders of magnitude below the slack 0.5."""
    n = len(r)
    u = 2.0 ** -53
    g = (n + 2) * u / (1 - (n + 2) * u)
    X = [isqrt_floor(B * ginv[i]) for i in range(n)]
    total = 0.0
    for k in range(n):
        A = float(sum(abs(mu[i][k]) * X[i] for i in range(k + 1, n)))
        Y = math.sqrt(float(B / r[k])) * (1 + 1e-12)
        eta = g * A + u * (Y + g * A)
        rk = float(r[k]) * (1 + 1e-12)
        total += rk * (2 * Y * eta + eta * eta) + 4 * u * rk * (Y + eta) ** 2
    total += n * u * (B + 1 + total)
    return 2 * total


def count_vectors(G, B, mu, r, ginv, counter, threads):
    n = len(G)
    err = rounding_bound(mu, r, ginv, B)
    need(err < 2.0 ** -10, "rounding bound of the enumeration too large: %g" % err)
    xlim = max(isqrt_floor((B + 1) * ginv[i]) for i in range(n)) + 2
    gmax = max(abs(x) for row in G for x in row)
    need(4 * n * gmax * (xlim + 1) ** 2 < 2 ** 62, "integer overflow guard")
    lines = [str(n)] + [" ".join(str(x) for x in row) for row in G] + [str(B), str(xlim)]
    lines.append(" ".join(repr(float(x)) for x in r))
    for i in range(n):
        lines.append(" ".join(repr(float(mu[i][j])) if j <= i else "0.0" for j in range(n)))
    env = dict(os.environ)
    env["OMP_NUM_THREADS"] = str(threads)
    p = subprocess.run([counter], input="\n".join(lines) + "\n", capture_output=True, text=True, env=env)
    need(p.returncode == 0, "count_norms failed: %s" % p.stderr.strip())
    out = p.stdout.split("\n")
    need(len(out) >= 2 and out[-2] == "OK" and out[-1] == "", "count_norms output incomplete")
    counts = {}
    for line in out[:-2]:
        m, c = line.split()
        counts[int(m)] = int(c)
    return counts


# ---------------------------------------------------------------- the bound

def grid_points(grid):
    pts = []
    prev = Fraction(0)
    need(len(grid) >= 1, "empty grid")
    for seg in grid:
        need(len(seg) == 3, "grid segment must be [t0, t1, steps]")
        t0, t1, steps = Fraction(seg[0]), Fraction(seg[1]), seg[2]
        need(isinstance(steps, int) and 1 <= steps <= 10 ** 6, "bad step count")
        need(t0 == prev and t1 > t0, "grid segments must start at 0, be contiguous and increasing")
        for j in range(steps):
            pts.append(t0 + (t1 - t0) * j / steps)
        prev = t1
    pts.append(prev)
    return pts


def pair_bound(n, det, counts, norm_max, pts, babai_r2):
    """Returns an arb ball containing a number that is >= G(L) (the paper's pair bound)."""
    need(counts, "no vectors counted")
    need(all(c > 0 and c % 2 == 0 for c in counts.values()), "counts must be positive and even")
    norms = sorted(counts)
    lam2 = norms[0]
    T = pts[-1]
    need(4 * T <= norm_max + 1, "grid needs norms beyond norm_max")
    vn = arb.pi().sqrt() ** n / (arb(n) / 2 + 1).gamma()
    sqrtdet = arb_q(det).sqrt()
    a = arb(n + 1) / 2
    b = arb(1) / 2

    def lower_bound(t):
        s1 = vn * arb_q(t).sqrt() ** n / sqrtdet
        w = arb(0)
        for m in norms:
            if m >= 4 * t:
                break
            w += counts[m] * arb_q(1 - Fraction(m) / (4 * t)).beta_lower(a, b, regularized=1)
        k = max(1, int(math.floor(float(w.mid()))) + 1)
        return s1 * (2 * k - w) / (k * (k + 1))

    f = arb(0)
    main = arb(0)
    for i, t in enumerate(pts):
        if t > 0:
            f = f.max(lower_bound(t)).min(1)
        if i + 1 < len(pts):
            main += (1 - f) * arb_q(pts[i + 1] - t)
    need(main.is_finite(), "non-finite sum")
    eps = (1 - f).max(0)
    eps_u = arb(eps.upper())
    r2 = None
    if babai_r2 is not None:
        r2 = arb_q(babai_r2)
    phi = vn * (arb(lam2).sqrt() / 2) ** n / sqrtdet
    if eps_u < phi:
        rb = arb_q(T).sqrt() + (eps_u * sqrtdet / vn).root(n) if eps_u > 0 else arb_q(T).sqrt()
        r2 = rb * rb if r2 is None else r2.min(rb * rb)
    need(r2 is not None, "no covering radius bound available")
    tail = eps_u * (r2 - arb_q(T)).max(0)
    return (main + tail) / (n * arb_q(det).root(n)), eps_u, r2


def check(cert, counter, threads):
    need(cert.get("format") == "lq-pair-bound-1", "unknown format")
    n = cert["n"]
    need(isinstance(n, int) and 1 <= n <= 256, "bad dimension")
    norm_max = cert["norm_max"]
    need(isinstance(norm_max, int) and 1 <= norm_max <= 10 ** 4, "bad norm_max")
    claimed_counts = {int(k): v for k, v in cert["counts"].items()}
    need(all(isinstance(v, int) for v in claimed_counts.values()), "counts must be integers")
    need(cert["kind"] == "gram", "kind must be gram")
    G = cert["gram"]
    need(n <= 64 and len(G) == n and all(len(row) == n for row in G), "bad Gram shape")
    need(all(isinstance(x, int) for row in G for x in row), "Gram entries must be integers")
    need(all(G[i][j] == G[j][i] for i in range(n) for j in range(n)), "Gram matrix not symmetric")
    mu, r = exact_ldl(G)
    det = Fraction(1)
    for x in r:
        det *= x
    need(det.denominator == 1, "internal: determinant not integral")
    ginv = inverse_diagonal(mu, r)
    counts = count_vectors(G, norm_max, mu, r, ginv, counter, threads)
    babai = sum(r) / 4
    need(counts == claimed_counts, "vector counts differ from the certificate")
    pts = grid_points(cert["grid"])
    bound, eps, r2 = pair_bound(n, det, counts, norm_max, pts, babai)
    claimed = Fraction(cert["claimed_upper_bound"])
    need(bound < arb_q(claimed), "computed bound %s is not below the claimed bound %s" % (bound.str(12), claimed))
    return bound, eps, r2, det


def main(argv):
    args = argv[1:]
    here = os.path.dirname(os.path.abspath(__file__))
    counter = os.path.join(here, "count_norms")
    threads = 2
    prec = 400
    paths = []
    while args:
        x = args.pop(0)
        if x == "--counter":
            counter = args.pop(0)
        elif x == "--threads":
            threads = int(args.pop(0))
        elif x == "--prec":
            prec = int(args.pop(0))
        else:
            paths.append(x)
    if len(paths) != 1:
        print(__doc__)
        return 2
    ctx.prec = prec
    try:
        with open(paths[0]) as fh:
            cert = json.load(fh)
        bound, eps, r2, det = check(cert, counter, threads)
    except Reject as e:
        print("REJECT: %s" % e)
        return 1
    except (KeyError, TypeError, ValueError, ZeroDivisionError) as e:
        print("REJECT: malformed certificate (%s: %s)" % (type(e).__name__, e))
        return 1
    print("ACCEPT name=%s n=%d det=%s bound=%s claimed=%s eps=%s R2=%s" % (
        cert.get("name"), cert["n"], det, bound.str(10), cert["claimed_upper_bound"], eps.str(5), r2.str(8)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
