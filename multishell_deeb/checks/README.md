# The certificates

`sh checks/run.sh`, run from the result's folder after
`python3 -m pip install -r checks/requirements.txt`, checks the facts about the ten lattices that
the Lean theorem `certificate_endpoint_int` takes as hypotheses. It needs Python 3.10 or later and
a C compiler (`cc`, or the one named by `CC`; OpenMP is used when the compiler supports it). It
takes five to eleven minutes of processor time, most of it the enumeration for `Λ23`, and prints 29
lines starting `ok:`: one per pair-bound certificate, one per local certificate, seven for the
identification of the lattices, one for the corrupted certificates and one for the corrupted
identification data. Any failure stops it with a line starting `FAIL:`. Everything it builds
goes to a temporary folder that is removed at the end.

## What is checked

`certificate_endpoint_int` (`lean/LatticeQuantizer/Certificate.lean`) says: let `b` be a basis of
`ℝⁿ`, `n ≥ 2`, with integer Gram matrix `A`; let `U_1, …, U_r` be integer matrices with
`U_k A U_kᵀ = A`, and `p` a prime such that the linear maps of the symmetric matrices over `F_p`
commuting with every `S ↦ U_k S U_kᵀ` form a space of dimension at most 2; if `0 ≤ λ ≤ λ(L)`,
`0 < g`, `G(L) < g` and `(2(n+1)(n+2)g)ⁿ det A ≤ (nλ)ⁿ`, then `L` is a strict local minimum of `G`.

- `check_local.py certs/NAME.json` uses exact arithmetic only: Python integers and fractions, and
  64-bit integer arithmetic modulo `p` in numpy. It checks that `A` is symmetric and positive
  definite (its leading minors, by fraction-free elimination), that each `U_k` is an integer
  matrix with `U_k A U_kᵀ = A`, and the commutant bound by the paper's Lemma 6(b): from a vector
  `w`, a breadth-first search over products of the maps `ρ(U_k)` finds products `T_i` for which
  the `T_i w` form a basis, and the common kernel of some of the maps `ρ(U_k) T_i − Σ_j a_kij T_j`
  is shown to have dimension at most 2. It reads `λ` (the smallest norm with a positive count) and
  `g` from the pair-bound certificate the certificate names, which must have the same Gram
  matrix, and checks the last inequality in rational arithmetic.
- `check_pair.py pair/NAME.json` recomputes the number `c_m` of lattice vectors of each norm
  `m ≤ N` with `count_norms` and requires the certificate's counts to equal them, which also makes
  `λ` exact. It then evaluates the pair bound (the paper's Proposition 7) at the certificate's grid
  in ball arithmetic (Arb, through python-flint, at 400 bits) and requires the result to be below
  the claimed `g`, the upper bound `Ḡ` of the paper's Table 1. `check_local.py` prints the margin
  as `threshold/g − 1`; Table 1 gives `1 − g/threshold`, which is smaller (3.1% against 3.24% for
  `E7*`).
- `corrupt.py` writes 15 altered local certificates and 4 altered pair-bound certificates, each of
  which `run.sh` requires the corresponding program to reject: a Gram matrix made asymmetric or
  indefinite, a changed or non-integer generator entry, generators that leave the commutant too
  large (`−I`, a single generator, or the Weyl group of `D4` without triality), a pair-bound
  certificate for a different Gram matrix or of the wrong kind, bounds too weak for the
  inequality, a wrong format, dimension or file, missing generators, a vector count raised, a
  Gram entry changed, a claimed bound below the computed one, and a grid longer than the counts
  allow.

- `identify.py identify.json` checks, in exact integer and rational arithmetic, that the Gram
  matrices are those of the named lattices (Appendix D of the paper). Those of `A2`, `D4`, `E6`
  and `E7` are their Cartan matrices. Those of `E6dual` and `E7dual` are `Y (3 C⁻¹) Yᵀ` and
  `Y′ (2 C⁻¹) Y′ᵀ` for the recorded integer matrices `Y`, `Y′` of determinant ±1, `C` the Cartan
  matrix of `E6` or `E7`. Those of `E8` and `Leech` are even with determinant 1; `check_pair.py`'s
  enumeration gives their minimal norms. The recorded basis `B` of `BW16` has rows in
  `{x ∈ ℤ¹⁶ : x mod 2 ∈ RM(1,4), Σ xᵢ ≡ 0 mod 4}` and `|det B| = 2¹²`, the index of that lattice
  in `ℤ¹⁶`, and `B Bᵀ` is twice the Gram matrix. The 23 recorded rows `B′` of integers, in the
  coordinates of `Leech`, are orthogonal to its first basis vector, which has norm 4, have
  `B′ A B′ᵀ` equal to the Gram matrix of `Lambda23`, and form a matrix of determinant ±1 with the
  recorded completion row: so they are a basis of the vectors of the Leech lattice orthogonal to a
  minimal vector. With `--corrupt` it requires each of 17 altered copies of its data to be
  rejected.

The programs do not check the proof of the pair bound (Appendix C of the paper), or the published
facts that Appendix D uses to name the lattices: that `E8` and the Leech lattice are the only
even unimodular lattices of their ranks (without roots, for the Leech lattice), that the lattice
above is `BW16`, and that the Leech vectors orthogonal to a minimal vector form `Λ23`.

## The certificates

`certs/NAME.json` (format `lq-local-min-1`) holds `n`, the Gram matrix `gram`, the integer
matrices `generators`, the prime `prime` (`1000003` throughout) and `pair_bound`, the path of
its pair-bound certificate. `pair/NAME.json` (format `lq-pair-bound-1`, kind `gram`) holds `n`,
the same Gram matrix, `norm_max` (the paper's `N`), `counts` (the `c_m > 0` for `m ≤ N`), the grid
as segments `[t0, t1, steps]` with rational end points, and `claimed_upper_bound`, the `g` of the
claim `G(L) < g`. The files `E6dual` and `E7dual` are `√3 E6*` and `√2 E7*`. `identify.json`
(format `lq-identify-1`) holds, for `E6dual` and `E7dual`, the Dynkin diagram `cartan_edges`, the
scale and the matrix `Y` (the `Y` or `Y′` above); for `BW16`, the matrix `B`; and for
`Lambda23`, the rows `B_prime` (the `B′` above), the index `vector` of the Leech basis vector they
are orthogonal to, and the row `completion`.

## The enumeration

`count_norms.c` counts the vectors `x ∈ ℤⁿ` with `x A xᵀ = m` for every `m ≤ N` by a
Fincke–Pohst search over `x_{n−1}, …, x_0`. It prunes branches with floating-point partial sums
`P_k = Σ_{i≥k} r_i (x_i + Σ_{j>i} μ_ji x_j)²` against `N + 1/2`, where `r` and `μ` are the
correctly rounded values of the exact decomposition `A = M diag(r) Mᵀ` (`M` unit lower
triangular), and computes the norm of every visited vector exactly in 64-bit integers. A vector of
norm at most `N` has all exact partial sums at most `N`, and its coordinates satisfy
`|x_i| ≤ X_i = ⌊√(N (A⁻¹)_ii)⌋`. With `u = 2⁻⁵³`, `γ = (n+2)u/(1 − (n+2)u)`,
`A_k = Σ_{i>k} |μ_ik| X_i` and `Y_k = √(N/r_k)`, the computed inner sum has error at most
`η_k = γ A_k + u (Y_k + γ A_k)`, the computed term `r_k y_k²` has error at most
`r_k (2 Y_k η_k + η_k²) + 4u r_k (Y_k + η_k)²`, and the `n` additions add at most
`n u (N + 1 + total)`. `check_pair.py` evaluates this bound, doubles it and requires the result to
be below `2⁻¹⁰`, far below the slack `1/2`, so no vector of norm at most `N` is pruned. A
coordinate limit checked at every node rules out integer overflow.

## Further credits

The Gram matrices of `Λ23` and the Leech lattice come from Gabriele Nebe and Neil Sloane's
[catalog of lattices](https://www.math.rwth-aachen.de/~Gabriele.Nebe/LATTICES/); the
construction of `BW16` follows Conway and Sloane's *Sphere Packings, Lattices and Groups*. The
enumeration is Fincke and Pohst's (Math. Comp. 44, 1985), the pair bound rests on Dawson and
Sankoff's inequality (Proc. Amer. Math. Soc. 18, 1967) and on Babai's nearest-plane bound
(Combinatorica 6, 1986), and Torquato (Phys. Rev. E 82, 2010) bounded the quantizer error through
the void probability. The ball arithmetic is Fredrik Johansson's Arb, now part of FLINT, used
through python-flint; the modular linear algebra uses numpy.

The paper cites the work on lattice quantizers this result builds on. Velásquez Soto (2012) and
Zimmermann (2017) proved that `D4` and `A4*` are local minima from explicit formulas on each type
of Voronoi cell, and Zimmermann observed that the number of local quantizer problems grows to be
inaccessible beyond dimension 5. Bourne, Cagnetti and Roper
([arXiv:2610.39705](https://arxiv.org/abs/2610.39705)), Luo
([arXiv:2611.09523](https://arxiv.org/abs/2611.09523)), Aydın and Iacobelli
([arXiv:2610.28547](https://arxiv.org/abs/2610.28547)) and Luo and Xie
([arXiv:2610.26553](https://arxiv.org/abs/2610.26553)) studied the body-centered cubic lattice in
dimension 3, and Novaga and Song ([arXiv:2610.01653](https://arxiv.org/abs/2610.01653)) computed a
second variation at `D4` for the isoperimetric problem of four-dimensional parallelohedra. Du,
Faber and Gunzburger (SIAM Rev. 41, 1999) surveyed centroidal Voronoi tessellations, and Urschel
(SIAM J. Numer. Anal. 55, 2017) characterized their second variation.
