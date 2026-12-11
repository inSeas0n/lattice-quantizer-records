#!/usr/bin/env python3
"""Writes corrupted certificates, each of which the checkers must reject.

  corrupt.py CERTS_DIR OUT_DIR      (CERTS_DIR = checks/certs)

Each corrupted local-minimum certificate is OUT_DIR/NAME.json, with its pair-bound certificate
copied next to it as OUT_DIR/pair-NAME.json; each corrupted pair-bound certificate is
OUT_DIR/NAME.json alone.  Prints one line per file: "local" or "pair" (the checker that must
reject it), the file name and what was changed, separated by tabs.
"""
import copy
import json
import os
import sys
from fractions import Fraction

src, out = sys.argv[1], sys.argv[2]
os.makedirs(out, exist_ok=True)


def load(name):
    cert = json.load(open(os.path.join(src, name + ".json")))
    pair = json.load(open(os.path.join(src, cert["pair_bound"])))
    return cert, pair


def write(tag, cert, pair, what):
    cert = copy.deepcopy(cert)
    if pair is not None:
        cert["pair_bound"] = "pair-%s.json" % tag
        json.dump(pair, open(os.path.join(out, "pair-%s.json" % tag), "w"))
    json.dump(cert, open(os.path.join(out, tag + ".json"), "w"))
    print("local\t%s.json\t%s" % (tag, what))


def identity(n, s=1):
    return [[s if i == j else 0 for j in range(n)] for i in range(n)]


c, p = load("E6")
c["gram"][0][1] += 1
write("gram-asymmetric", c, p, "E6: one off-diagonal Gram entry changed (not symmetric)")

c, p = load("A2")
c["gram"] = [[2, -3], [-3, 2]]
p["gram"] = [[2, -3], [-3, 2]]
write("gram-indefinite", c, p, "A2: Gram matrix replaced by an indefinite one (also in the pair-bound copy)")

c, p = load("E8")
c["generators"][0][0][0] += 1
write("generator-entry", c, p, "E8: one generator entry changed (no longer preserves the Gram matrix)")

c, p = load("E7")
c["generators"][0][0][0] = 0.5
write("generator-noninteger", c, p, "E7: a generator entry is 0.5")

c, p = load("Leech")
c["generators"] = [identity(24, -1)]
write("group-minus-identity", c, p, "Leech: generators replaced by -I (an automorphism; commutant is everything)")

c, p = load("E8")
c["generators"] = c["generators"][:1]
write("group-cyclic", c, p, "E8: only the first generator kept (cyclic group; commutant larger than 2)")

c, p = load("D4")
A = c["gram"]
assert A == [[2, -1, 0, 0], [-1, 2, -1, -1], [0, -1, 2, 0], [0, -1, 0, 2]]
refl = []
for i in range(4):          # reflection in the i-th simple root: e_j -> e_j - A[j][i] e_i
    U = identity(4)
    for j in range(4):
        U[j][i] -= A[j][i]
    refl.append(U)
c["generators"] = refl
write("group-weyl-d4", c, p, "D4: generators replaced by the four simple reflections (Weyl group W(D4) without "
      "triality; reducible on trace-zero symmetric matrices)")

c, p = load("E7")
_, p2 = load("E7dual")
write("pair-other-gram", c, p2, "E7: pair_bound names the certificate of E7* (same n, different Gram matrix)")

c, p = load("E8")
p["kind"] = "extremal_modular"
write("pair-wrong-kind", c, p, "E8: the pair-bound copy's kind is not gram")

c, p = load("E7dual")
p["claimed_upper_bound"] = "0.0806"
write("bound-above-threshold", c, p, "E7*: pair-bound copy claims only G < 0.0806, above the threshold 0.080507")

c, p = load("Leech")
p["claimed_upper_bound"] = "0.07385"
write("bound-just-above", c, p, "Leech: pair-bound copy claims only G < 0.07385 (threshold is 12/162.5 = 0.0738461...)")

c, p = load("A2")
c["format"] = "lq-local-min-0"
write("wrong-format", c, p, "A2: format string changed")

c, p = load("D4")
c["n"] = 5
write("n-mismatch", c, p, "D4: n changed to 5")

c, p = load("BW16")
c["pair_bound"] = "no-such-file.json"
write("pair-missing", c, None, "BW16: pair_bound names a file that does not exist")

c, p = load("E6dual")
del c["generators"]
write("no-generators", c, p, "E6*: generators field removed")


def write_pair(tag, pair, what):
    json.dump(pair, open(os.path.join(out, tag + ".json"), "w"))
    print("pair\t%s.json\t%s" % (tag, what))


_, p = load("D4")
p["counts"]["4"] += 2
write_pair("pair-count", p, "D4 pair-bound certificate: the count of norm 4 raised by 2")

_, p = load("E6")
p["gram"][0][0] += 2
write_pair("pair-gram-entry", p, "E6 pair-bound certificate: a diagonal Gram entry raised by 2")

_, p = load("E8")
p["claimed_upper_bound"] = "0.07549"
write_pair("pair-bound-too-low", p, "E8 pair-bound certificate: claims G < 0.07549, below the bound 0.0754916 it proves")

_, p = load("A2")
p["grid"][-1][1] = str(Fraction(p["norm_max"] + 2, 4))
write_pair("pair-grid-too-long", p, "A2 pair-bound certificate: the grid ends beyond (norm_max + 1)/4")
