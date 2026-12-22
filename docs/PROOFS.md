# Zero-Monte-Carlo Mathematical Proofs, Conventions & References

Companion formal proof inventory, file conventions, and literature bibliography offloaded from [`../README.md`](../README.md).

> **Strict Epistemic Boundary (Zero-MC Proofs Only):** Every result in Sections 1–4 below is proved with **zero Monte Carlo sampling** and **zero numerical quadrature** — combining kernel-checked Lean 4.36.0 theorems (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` or pure `Init`-only with zero `Classical.choice`), 400-bit/160-bit `python-flint` Arb ball arithmetic, exact rational/`__int128` enumeration, and unmodified `6/clank-lab@e3934ac3` checkers. Global 7D *lattice* optimality of $`E_7^{\ast}`$ and global 16D *lattice* optimality of $`BW_{16}`$ remain open. For FP64 Monte Carlo numerical frontier tables, see [`RECORDS.md`](RECORDS.md).

---

## 1. Track 1A: Zero-MC Multi-Shell Deeb Local Optimality Proofs (`../multishell_deeb/`)

Single-shell Deeb local optimality ($`G(L) < \frac{n \lambda_1(L)}{2(n+1)(n+2)\,\mathrm{vol}(L)^{2/n}}`$ for $`\mathrm{commutant} \le 2`$) certifies primal $`\Lambda_{22}`$ directly, but fails structurally on duals $`\Lambda_{23}^{\ast}`$ ($`\lambda_1 = 3`$, RHS `0.06107`) and $`\Lambda_{22}^{\ast}`$ ($`\lambda_1 = 8/3`$, RHS `0.05950`) because their minimal shells carry only a small share of Voronoi cone volume.

We formalized the **Multi-Shell Deeb Theorem** (`multishell_deeb/lean/LatticeQuantizer/MultiShell.lean`, atop `6/clank-lab@e3934ac3`, Lean 4.36.0, `18,303` Lake build jobs, `0 sorry`, audited via `MultiShellAxioms.lean` to use strictly `[propext, Classical.choice, Quot.sound]`, paired with failing negative control `MultiShellNeg.lean`): for pairwise-disjoint transitive higher shells $`S_k`$ of squared norm $`r_k > \lambda_0`$ with certified Voronoi cone-volume fractions $`\theta_k > 0`$, positive facet area automatically implies Voronoi relevance ($`S_k \subset Z_0(L)`$, **zero external covering-radius theorem required**) and upgrades $`\lambda_1`$ to $`\lambda_{\mathrm{eff}} = \lambda_0 + \sum_k \theta_k (r_k - \lambda_0)`$.

| Lattice | Mode | Cutoff $`B`$ | Enumerated Vecs | Pure-DS $`\overline{G}_{\mathrm{ub}}`$ (400-bit Arb) | Certified $`\lambda_{\mathrm{eff}}`$ (160-bit Arb) | Deeb $`\mathrm{RHS}_{\mathrm{lb}}`$ | Certified Margin LB |
|---|---|---:|---:|---:|---:|---:|---:|
| **$`\Lambda_{22}`$** (primal) | Single-shell (`check_local.py` ACCEPT) | `11` (`10`) | `520,800,918` | `<= 0.0690322` | `4.0000000` | `>= 0.0711967` | **`>= +3.1356%`** |
| **$`\Lambda_{23}^{\ast}`$** (dual) | Multi-shell Reverse Facet Stratification | `35` | `372,681,514` | `<= 0.0692437` | `>= 3.4536779` | `>= 0.0703080` | **`>= +1.5370%`** |
| **$`\Lambda_{22}^{\ast}`$** (dual) | Multi-shell Reverse Facet Stratification | `53` (`51`) | `541,307,388` | `<= 0.0687614` | `>= 3.1046512` | `>= 0.0692660` | **`>= +0.7339%`** |

Certified transitive higher shells (exact `int64` BFS transitivity, `0` nonfinite fallbacks, `beyond_B_zero_cuts_verified = True`):
- **$`\Lambda_{23}^{\ast}`$** (`scale = 4`): $`r = 15/4`$ (`94,208` vecs, $`\theta \ge 0.4314205`$) and $`r = 4`$ (`93,150` vecs, $`\theta \ge 0.1301125`$).
- **$`\Lambda_{22}^{\ast}`$** (`scale = 6`): $`r = 3`$ (`8,448` vecs, $`\theta \ge 0.3104760`$), $`r = 11/3`$ (`124,416` vecs, $`\theta \ge 0.3120564`$), and $`r = 4`$ (`49,896` vecs, $`\theta \ge 0.0168270`$).

See [`multishell_deeb/README.md`](../multishell_deeb/README.md) for deterministic Pure-DeepLLL hashes, upstream provenance (`Apache-2.0`), and exact reproduction commands.

*(Note: Documented $`\mathrm{Stab}(z)`$-anisotropy obstruction precludes single-block Deeb certification on $`\Lambda_{21}^{\ast}`$ and $`\Lambda_{20}^{\ast}`$; their Riemannian Hessian blocks are audited empirically in [`RECORDS.md`](RECORDS.md).)*

---

## 2. Zero-MC, Zero-Quadrature Proof: $`G(\mathrm{NR}_{16}) < G(BW_{16})`$ & Exact $`\Theta(\mathrm{NR}_{16})`$

- **Zero-MC, Zero-Quadrature Proof that $`G(\mathrm{NR}_{16}) < G(BW_{16})`$ (`nr16_bw16_proof/`):** Elevating the empirical separation (below the exact Barnes–Wall constant $`G(BW_{16}) = \frac{207{,}049{,}815{,}983\sqrt{2}}{4{,}287{,}303{,}820{,}800} \approx 0.068297622489`$, Pook-Kolb–Agrell–Allen, IEEE JSAIT 2023) to a fully self-contained machine-checked mathematical theorem that does not rely on unformalized face-hierarchy code, Half A (`certify_bw16_lb_arb.py`, `3.9 s`) constructs $`BW_{16}`$ explicitly (`det = 4096`), verifies the uniform inner-product histogram across all `4,320` minimal vectors (`9,329,040` pairs), and applies closed-form 400-bit Arb spherical-cap Dawson–Sankoff bounds across `M = 16,000` monotone subintervals to prove $`G(BW_{16}) \ge 68{,}124{,}209{,}041{,}980 / 10^{15} = 0.068124209042`$ (zero quadrature, no covering-radius hypothesis). Half B (`build_nr16_exact_tables.py` + `verify_nr16_l4_exact.cpp`, `16 s` total) verifies the exact `AGL(4,2)` 5-orbit syndrome partition (`256 + 4096 + 30720 + 28672 + 1792 = 65536`), computes exact rational 1D $`w = u + v`$ Box-DS tables (`fractions.Fraction`), and exhaustively certifies all `27,534,026` canonical orbit representatives covering `17,179,869,184` 16D boxes in pure `__int128` arithmetic (zero floating-point operations) to prove $`G(\mathrm{NR}_{16}) \le 32375733944221123722977393896 / 475368975085586025561263702016 = 0.068106535430`$, clearing Half A's formal lower bound by $`> 1.76736 \times 10^{-5}`$ (and the exact $`G(BW_{16})`$ value by $`1.91087 \times 10^{-4}`$; machine-checked in Lean 4.36.0 via `lean/NR16SeparationCert.lean` and `multishell_deeb/lean/LatticeQuantizer/NR16VsBW16.lean`; see [`nr16_bw16_proof/README.md`](../nr16_bw16_proof/README.md)).
- **Exact Covering Thickness Remark ($`\mathrm{NR}_{16}`$ vs. $`BW_{16}`$ and $`A_{16}^{\ast}`$, `v1.2.1`):** Across all five $`\mathrm{AGL}(4,2)`$ syndrome orbits of $`N_{16}`$, explicit codeword mixtures have per-coordinate error probability $`\le 1/4`$, proving exact covering radius $`R_{\mathrm{cov}}^2(\mathrm{NR}_{16}) = 2`$ (attained at $`(\frac{1}{2\sqrt{2}}, \dots, \frac{1}{2\sqrt{2}})`$ and at $`\mathbf{b}/\sqrt{2}`$ for all $`1{,}792`$ distance-4 syndromes $`\mathbf{b} \in \mathbb{F}_2^{16}`$) and exact covering thickness $`\Theta(\mathrm{NR}_{16}) = \frac{2\pi^8}{315} \approx 60.244641`$. While `37.57%` thinner than $`\Theta(BW_{16}) = \frac{729\pi^8}{71{,}680} \approx 96.500267`$, $`\mathrm{NR}_{16}`$ is $`3.93\times`$ thicker than $`\Theta(A_{16}^{\ast}) \approx 15.310927`$ (and $`5.19\times`$ thicker than the Dec 2026 lattice covering SOTA $`\Theta_{16} \le 11.614026`$), underscoring that optimal high-dimensional quantizers optimize *average* squared error rather than worst-case covering radius.

---

## 3. 100% Pure-Lean 4.36.0 + Mathlib Proof: $`G(D_7^+) < G(E_7^{\ast})`$ (`v1.2.1`)

- **100% Pure-Lean 4.36.0 Closed-Form Proof that $`G(D_7^+) < G(E_7^{\ast})`$ (`D7PlusVsE7Dual.lean` & `lean/D7PlusSeparationCert.lean`, `v1.2.1`):** In 7D, we eliminate every external binary, floating-point/Arb step, and Riemann-sum discretization to prove $`G(D_7^+) < G(E_7^{\ast})`$ **100% inside the Lean 4.36.0 + Mathlib kernel** (`0 sorry`, `0 warnings` under `-D warningAsError=true`, standard axioms `[propext, Classical.choice, Quot.sound]` only across all 19 exported theorems). On the upper-bound side (`d7PlusSet_not_lattice`, `d7Plus_exact_volume`, `d7Plus_exact_G`, `G_d7Plus_eq_periodic_nsm`), point-transitivity identifies $`G(D_7^+)`$ with the periodic fundamental-domain `Metric.infDist` NSM over `ZSpan.fundamentalDomain d7Basis`, and the even-sign-parity stabilizer $`\lvert\mathrm{Aut}_0(D_7^+)\rvert = \lvert S_7 \ltimes (\mathbb{Z}_2^6)_{\mathrm{even}}\rvert = 322{,}560`$ reduces $`\mathrm{Vor}(D_7^+)`$ to $`322{,}560`$ isometric copies of $`C^+ \cup \sigma_7(C^-)`$ ($`35 + 35 = 70`$ exact rational 7-simplices via recursive binary edge-bisection), certifying $`\mathrm{Vol}(\mathrm{Vor}(D_7^+)) = 1`$ and $`G(D_7^+) = \frac{178{,}751}{2{,}457{,}600} = 0.0727339680989583\dots`$. On the lower-bound side (`e7DualGram_dual_even_E7`, `e7Dual_G_lb`), certifying $`A R = 2 I_7`$ against the symmetric, even, $`\det = 2`$ $`E_7`$ root Gram matrix $`R`$, enumerating all `56` minimal vectors of $`E_7^{\ast}`$ (`756` $`+1/3`$-pairs, `756` $`-1/3`$-pairs, `28` $`-1`$-pairs), applying a 3-line geometric enclosing-cap inclusion (`cap_inter_subset_mid_cap`) plus exact $`-1/3`$ and $`-1`$ cap disjointness on $`(0, 1119/1000]`$ (`cap_disjoint_of_neg_inner`), `k = 1` Bonferroni, the exact degree-5 $`S^6`$ cap polynomial (`s6_cap_fraction_poly`), and the closed-form Bathtub integral at $`R_0 = \frac{1119}{1000}`$ (`bathtub_radial_lb`) proves $`G(E_7^{\ast}) > \frac{72{,}747{,}945{,}969}{10^{12}} = 0.072747945969`$ for *every* basis of $`E_7^{\ast}`$, yielding `d7Plus_lt_e7Dual_zero_mc` and `d7Plus_periodic_nsm_lt_e7Dual` with margin $`> 1.3977 \times 10^{-5} > \frac{139}{10^7}`$. Paired with P. Graham's Dec 2026 Lean 4 local-optimality certificate for $`E_7^{\ast}`$ (`doi:10.5281/zenodo.24989653`), this gives a fully kernel-checked 7D separation (global 7D *lattice* optimality of $`E_7^{\ast}`$ remains open).

---

## 4. Pure-`Init` Lean 4.36.0 Estimator & Separation Certificates (`../lean/`)

- **`../lean/LatticeQuantizerCRN.lean` (+ `_Neg.lean`):** 11 pure `Init`-only theorems certifying Paired-CRN, Babai-CV, and $`\mathfrak{sl}(n)`$ descent identities (`0` Mathlib, `0` `Classical.choice`).
- **`../lean/NR16SeparationCert.lean` (+ `_Neg.lean`):** 13 pure `Init`-only theorems certifying the exact rational separation $`G(\mathrm{NR}_{16}) < G(BW_{16})`$ + failing `L = 2` negative control.
- **`../lean/D7PlusSeparationCert.lean` (+ `_Neg.lean`):** 22 pure `Init`-only theorems (zero `Classical.choice`, division-free integer LU determinant certification, `~5 s`) + failing `1.5e-5` overclaimed-margin control.

---

## Matrix & Periodic Codebook Conventions

- **Single-Lattice Matrices (`data/matrices/`):** Lower-triangular $`n \times n`$ **row-generator matrix** $`L`$ ($`\Lambda = \{u L : u \in \mathbb{Z}^n\}`$) normalized to exact unit covolume $`\prod_{i=0}^{n-1} L_{i,i} = 1`$, with positive diagonal entries and size-reduced off-diagonals $`\lvert L_{i,j}\rvert \le \frac{1}{2} L_{j,j}`$, archived identically in `.npy`, `.csv`, and `.txt`.
- **Periodic Codebooks (`data/periodic/candidates/*.npz`):** Dual-LLL-reduced lower-triangular base lattice `L` ($`\det(L) = K`$) and fractional coset table `C` of shape `(K, n)` in $`[0, 1)^n`$ representing $`\mathcal{P} = \bigcup_{k=0}^{K-1} (\mathbb{Z}^n + c_k) L`$ with exact unit average cell volume $`\det(L)/K = 1`$.

## Repository Layout

- `data/matrices/` — Canonical `n = 17..23` single-lattice generator matrices (`CC0-1.0`).
- `data/canonical_records_n17_23.json`, `data/steiner_parametric_n17_20.json`, `data/parametric_n17_sweep.json` — Reconciled `v1.1.0` single-lattice records and sweeps (`CC0-1.0`).
- `data/n17_268m_and_frontier_audit.json`, `data/s_star_precision_bracket_n17_19.json`, `data/aut_irrep_curvature_n20_23.json` — `v1.2.0` `268.4M` $`n = 17`$ certification, Paired-CRN $`s^{\ast}`$ brackets, non-Leech runner-up audit, and $`\mathrm{Aut}`$-irrep curvature audit (`CC0-1.0`).
- `data/periodic/periodic_quantizer_frontier_n7_20.json`, `data/periodic/candidates/*.npz` — Track 1B certified multi-coset periodic frontier (`n = 7, 9..20`) and all 13 champion codebooks (`CC0-1.0`).
- `lean/LatticeQuantizerCRN.lean`, `lean/LatticeQuantizerCRN_Neg.lean` — Pure `Init`-only Lean 4.36.0 estimator certificates and failing negative control (`CC0-1.0`).
- `lean/NR16SeparationCert.lean`, `lean/NR16SeparationCert_Neg.lean` — Pure `Init`-only Lean 4.36.0 exact separation certificates for $`G(\mathrm{NR}_{16}) < G(BW_{16})`$ (13 theorems) and failing `L = 2` negative control (`CC0-1.0`).
- `lean/D7PlusSeparationCert.lean`, `lean/D7PlusSeparationCert_Neg.lean` — Pure `Init`-only Lean 4.36.0 exact rational separation certificate for $`G(D_7^+) < G(E_7^{\ast})`$ (22 theorems, zero `Classical.choice`, division-free integer LU determinant certification, `~5 s`, zero Mathlib) and failing `1.5e-5` overclaimed-margin negative control (`CC0-1.0`).
- `multishell_deeb/` — Track 1A Lean 4.36.0 Multi-Shell Deeb formalization (`MultiShell.lean`, `MultiShellAxioms.lean`, `MultiShellNeg.lean`), Mathlib measure-theoretic `NR16VsBW16.lean` (`NR16VsBW16Axioms.lean`, `NR16VsBW16Neg.lean`), 100% pure-Lean closed-form `D7PlusVsE7Dual.lean` (`D7PlusVsE7DualAxioms.lean`, `D7PlusVsE7DualNeg.lean`), unmodified `6/clank-lab@e3934ac3` checkers (`Apache-2.0`), 160-bit Arb facet certifier (`check_facet_arb.py`), and proof receipts (`results/`, `CC0-1.0`).
- `nr16_bw16_proof/` — Zero-MC, zero-quadrature computer-assisted proof that $`G(\mathrm{NR}_{16}) < G(BW_{16})`$: 400-bit Arb lower bound (`certify_bw16_lb_arb.py`), exact `AGL(4,2)` rational table builder (`build_nr16_exact_tables.py`), exhaustive `__int128` C++20 certifier (`verify_nr16_l4_exact.cpp`), independent audit assembler (`assemble_and_audit_certificate.py`, `MIT`), and JSON proof certificates (`results/`, `CC0-1.0`).
- `paper/` — arXiv-ready LaTeX preprint (`main.tex`, `references.bib`, `README.md`, `CC-BY-4.0`).
- `python/`, `cuda/`, `verify_quantizers.py`, `tests/` — Exact CPU/GPU single-lattice and multi-coset periodic CVP engines, periodic zoo constructors, standalone CPU verifier, and regression test suite (`MIT`).
- `SHA256SUMS.txt` — LF-normalized SHA-256 manifest of all tracked repository files (`CC0-1.0`).

## Literature References

- E. Agrell and T. Eriksson, *"Optimization of lattices for quantization,"* IEEE Trans. Inf. Theory, vol. 44, no. 5, pp. 1814–1828, 1998.
- E. Agrell and B. Allen, *"On the best lattice quantizers,"* IEEE Trans. Inf. Theory, vol. 69, no. 12, pp. 7650–7658, 2023 (`arXiv:2202.09605`).
- D. Pook-Kolb, E. Agrell, and B. Allen, *"The Voronoi region of the Barnes–Wall lattice $`\Lambda_{16}`$,"* IEEE J. Sel. Areas Inf. Theory, vol. 4, pp. 16–23, 2023 (`doi:10.1109/JSAIT.2023.3276897`, `arXiv:2301.06092`).
- E. Agrell, D. Pook-Kolb, and B. Allen, *"Optimization and identification of lattice quantizers,"* IEEE Trans. Inf. Theory, vol. 71, no. 8, pp. 6490–6501, Aug. 2025 (`arXiv:2401.01799`).
- D. Pook-Kolb, E. Agrell, and B. Allen, *"Parametric lattices are better quantizers in dimensions 13 and 14,"* IEEE Trans. Inf. Theory, 2026 (IEEE Xplore doc. `11644130`, `arXiv:2411.19250`).
- S. Ahrend and M. Dutour Sikirić, *"New best-known coverings, packing-coverings and quantizers in low dimensions,"* Nov. 2026 (`arXiv:2609.30513v2`).
- S. Lyu, Z. Wang, C. Ling, and H. Chen, *"Better lattice quantizers constructed from complex integers,"* IEEE Trans. Commun., vol. 70, no. 12, pp. 7932–7940, 2022 (`arXiv:2204.01105`).
- L. Zhang, H. Cao, J. Li, and M. Yu, *"Gradient based method for the fusion of lattice quantizers,"* Feb. 2025 (`arXiv:2502.06887`).
- A. D. Aydın and M. Iacobelli, *"Local crystallization in three-dimensional quantization,"* Oct. 2026 (`arXiv:2610.28547`).
- T. Liu, *"The optimal four-dimensional lattice quantizer and bounds from Voronoi facets,"* Nov. 2026 (`arXiv:2611.00100`).
- M. Deeb, *"Locally optimal lattice quantizers and curvature of the quantizer constant,"* Dec. 2026 (`github.com/mikewolfd/fast-silicon`).
- P. Graham, *"E6, E7, their duals and $`\Lambda_{23}`$ are locally optimal lattice quantizers,"* Dec. 2026 (`doi:10.5281/zenodo.24989653`, `github.com/6/clank-lab`).
- D. A. Dawson and D. Sankoff, *"An inequality for probabilities,"* Proc. Amer. Math. Soc., vol. 18, no. 3, pp. 504–507, 1967.
- A. R. Hammons, P. V. Kumar, A. R. Calderbank, N. J. A. Sloane, and P. Solé, *"The $`\mathbb{Z}_4`$-linearity of Kerdock, Preparata, Goethals, and related codes,"* IEEE Trans. Inf. Theory, vol. 40, no. 2, pp. 301–319, 1994.
- J. H. Conway and N. J. A. Sloane, *"A lower bound on the average error of vector quantizers,"* IEEE Trans. Inf. Theory, vol. 31, no. 1, pp. 106–109, 1985; *Sphere Packings, Lattices and Groups* (SPLAG), 3rd ed., Springer, 1999.
