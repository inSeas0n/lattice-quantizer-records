# Zero-Monte-Carlo, Zero-Quadrature Computer-Assisted Proof that $`G(\mathrm{NR}_{16}) < G(BW_{16})`$

This directory contains the complete, self-contained, zero-Monte-Carlo, zero-numerical-quadrature computer-assisted proof that the 16-dimensional Nordstrom–Robinson Construction A periodic non-lattice quantizer $`\mathrm{NR}_{16} = (2\mathbb{Z}^{16} + N_{16}) / \sqrt{2}`$ achieves strictly lower normalized second moment than the 16-dimensional Barnes–Wall lattice $BW_{16}$:

```math
G(\mathrm{NR}_{16}) \;\le\; \frac{32{,}375{,}733{,}944{,}221{,}123{,}722{,}977{,}393{,}896}{475{,}368{,}975{,}085{,}586{,}025{,}561{,}263{,}702{,}016} \;=\; 0.068106535430488
\;<\;
0.068124209041980 \;=\; \frac{68{,}124{,}209{,}041{,}980}{10^{15}} \;\le\; G(BW_{16}),
```

with certified strict separation margin $> 1.76736 \times 10^{-5}$.

> **Epistemic Scope:** This proves rigorously, with zero Monte Carlo sampling and zero numerical quadrature, that $`G(\mathrm{NR}_{16}) < G(BW_{16})`$. Because $BW_{16}$ is conjectured (and formally proved locally optimal among 16D lattices by Deeb / Graham 2026) but not yet proved *globally* optimal among all 16D lattices, proving unconditionally that $`G(\mathrm{NR}_{16}) < \inf_{\Lambda \in \mathcal{L}_{16}} G(\Lambda)`$ additionally depends on the open 16D lattice optimality problem.

## Proof Architecture

### Half A — Zero-Quadrature 400-Bit Arb Lower Bound on $G(BW_{16})$ (`certify_bw16_lb_arb.py`)
1. Constructs $`BW_{16} = 4\mathbb{Z}^{16} + 2\,\mathrm{RM}(3,4) + \mathrm{RM}(1,4)`$ explicitly via exact integer Hermite Normal Form, verifies Bareiss exact determinant $\det(BW_{16}) = 4096 = 2^{12}$, enumerates all `4,320` minimal vectors of squared norm `8`, and verifies the exact uniform pairwise inner-product histogram `{-8: 1, -4: 280, -2: 1024, 0: 1710, 2: 1024, 4: 280, 8: 1}` on **all 4,320** minimal vectors (`4320 * 4319 / 2 = 9,329,040` unordered pairs).
2. Evaluates the 16D spherical-ball cap measure $\mathrm{cap}_1(c)$ and pairwise cap intersection $\mathrm{cap}_2(c, \rho)$ in closed form via exact trigonometric antiderivatives and degree-15 polynomials in 120-decimal-digit (`~400-bit`) `python-flint` Arb ball arithmetic (**zero numerical quadrature**), cross-checked against independent Simpson quadrature (`max_err_cap1 = 1.39e-14`, `max_err_cap2 = 1.90e-11`).
3. Applies the Dawson–Sankoff union lower bound on $`P_{\mathrm{ball}}(r)`$ and the exact $`r^{16}`$ monotone subinterval integral lower bound across `M = 16,000` rational subintervals of $`[h, r_{\max}]`$ (`r_max = 1.15`), asserting strict non-straddling ball endpoints (`c.upper() < c_max.lower()`, `x_root.lower() > c.upper()`), yielding $`G(BW_{16}) \ge 68{,}124{,}209{,}041{,}980 / 10^{15}`$ (ball radius `1.202e-117`) in `~4 s`.
4. Runs a failing negative control verifying that inflating $S_2$ by `1.05x` drops the certified bound to `0.0680799 < 0.06810`.

### Half B — Exact Rational Tables + Exhaustive `__int128` $L = 4$ Upper Bound on $G(\mathrm{NR}_{16})$
1. **Exact `AGL(4, 2)` 5-Orbit Partition (`build_nr16_exact_tables.py`):** Verifies across all `322,560` permutations of $`\mathrm{AGL}(4, 2) = 2^4 \rtimes A_8`$ that the `65,536` binary syndromes $`b \in \mathbb{F}_2^{16}`$ (`2,048` cosets of $`\mathrm{RM}(1, 4)`$) partition under pure coordinate permutations into exactly **5 orbits** (`256 + 4096 + 30720 + 28672 + 1792 = 65536`; exact orbit-stabilizer products `40320*8 = 2520*128 = 336*960 = 360*896 = 5760*56 = 322560`).
2. **Exact Rational 1D $w = u + v$ Integral Tables (`build_nr16_exact_tables.py`):** Uses the exact simultaneous same-sign identity (`r_- = 0` simultaneously for all contenders) and exact 1D piecewise-polynomial `fractions.Fraction` integration over $Q = 9$ rational intervals `u_edges = [0, 1/4, 1/2, 3/4, 1, 3/2, 2, 3, 4, 8]` to compute all `20` single-event and `303` pair-event Irwin–Hall integrals exactly, exporting sound integer bounds `sing_lo = floor(I_1 * 2^50)` and `pair_hi = ceil(I_2 * 2^50)` into `results/nr16_exact_tables.bin` (deterministic `171,516` bytes, SHA-256 `7a9494079f9367b3853e6e026ba225c5c593cb21fc7be4c83e79ed3e6a9831cd`; regenerated cleanly in `~12 s`, omitted from git so the archival repo remains binary-free).
3. **Exhaustive `__int128` Symmetry-Reduced $L = 4$ Verification (`verify_nr16_l4_exact.cpp`):** Independently verifies all stabilizer group axioms (bijection, identity, inverses, full closure) and `N_16` codeword/distance-spectrum invariance at runtime; validates bit-exact $G$-invariant checksums against brute-force `65,536`-box `L = 2` enumeration on all 4 orbits plus the `L = 2` negative control (`0.0683997 > 0.0681242`); and exhaustively certifies all `27,534,026` canonical orbit representatives covering **`17,179,869,184`** 16D boxes (`4^16 = 4,294,967,296` exact conservation per orbit) in pure `__int128` arithmetic (zero floating-point arithmetic) in `~4.1 s` on 16 threads.

### Lean 4.36.0 Formalizations (`0 sorry`, Standard Axioms Only)
- **Standalone Pure `Init`-Only (`../lean/NR16SeparationCert.lean` + `../lean/NR16SeparationCert_Neg.lean`):** Compiles in `< 1 s` with bare `lean` (zero Mathlib dependencies); proves 13 theorems (9 with zero axioms, 4 with `[propext, Quot.sound]`) covering pointwise + integer floor/ceil Dawson–Sankoff soundness, sign-flip and simultaneous same-sign identities, exact combinatorial orbit/box/pair conservation, exact big-integer aggregation, strict separation `G_NR16_ub < G_BW16_lb`, margin `> 1.76736e-5`, and `L = 2` separation failure (mirrored by failing negative control `NR16SeparationCert_Neg.lean`).
- **Mathlib Measure-Theoretic Formalization (`../multishell_deeb/lean/LatticeQuantizer/NR16VsBW16.lean` + `NR16VsBW16Axioms.lean` + `NR16VsBW16Neg.lean`):** Proves measure-theoretic `dawson_sankoff_measure` on arbitrary finite measure spaces `(Ω, μ)`, `nr16_base_integral` (`= 1/12`), `binary_diff_simultaneous_same_sign`, `radial_monotone_subinterval_lb`, and `nr16_lt_bw16_certified_endpoint` with strictly `[propext, Classical.choice, Quot.sound]` and failing negative control `NR16VsBW16Neg.lean`.

## Reproduction Commands

```bash
# 1. Half A: Zero-quadrature 400-bit Arb lower bound on G(BW_16) (~4 s; requires python-flint)
uv run --extra arb python nr16_bw16_proof/certify_bw16_lb_arb.py

# 2. Half B (tables): Exact AGL(4,2) 5-orbit verification + exact rational tables (~12 s)
uv run python nr16_bw16_proof/build_nr16_exact_tables.py

# 3. Half B (exhaustive L=4): Compile & run zero-FP __int128 C++20 verifier (~4 s on 16 threads)
g++ -O3 -fopenmp -std=c++20 nr16_bw16_proof/verify_nr16_l4_exact.cpp -o nr16_bw16_proof/verify_nr16_l4_exact
./nr16_bw16_proof/verify_nr16_l4_exact \
    --tables nr16_bw16_proof/results/nr16_exact_tables.bin \
    --out nr16_bw16_proof/results/nr16_l4_ub_cert.json

# 4. Assemble unified certificate & independent raw Construction-A MC sanity audit (~6 s)
uv run python nr16_bw16_proof/assemble_and_audit_certificate.py

# 5. Lean 4.36.0 standalone Init-only certificate + failing negative control (< 1 s)
lean lean/NR16SeparationCert.lean
! lean lean/NR16SeparationCert_Neg.lean

# 6. Lean 4.36.0 + Mathlib measure-theoretic formalization + axiom audit + negative control
(cd multishell_deeb/lean && lake build LatticeQuantizer Challenge && lake env lean NR16VsBW16Axioms.lean)
(cd multishell_deeb/lean && ! lake env lean NR16VsBW16Neg.lean)
```
