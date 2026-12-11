# Release Notes: `v1.2.0` — Formal Multi-Shell Local Optimality Proofs (Track 1A), Multi-Coset Periodic Non-Lattice Quantizers (Track 1B), and arXiv Preprint

**Concept DOI:** [`10.5281/zenodo.25025975`](https://doi.org/10.5281/zenodo.25025975) *(prior archived `v1.1.0`: [`10.5281/zenodo.25057862`](https://doi.org/10.5281/zenodo.25057862))*

`v1.2.0` expands `lattice-quantizer-records` from the `v1.1.0` single-lattice $n = 17..23$ frontier into a three-pillar archival release with strict epistemic separation between **zero-Monte-Carlo mathematical proofs** and **unbiased FP64 Monte Carlo empirical records**, accompanied by an arXiv-ready LaTeX preprint (`paper/main.tex`).

## Highlights

### 1. Track 1A — Zero-MC Formal Local Optimality Proofs (`multishell_deeb/`)
- **Formalized Multi-Shell Deeb Theorem in Lean 4.36.0** (`multishell_deeb/lean/LatticeQuantizer/MultiShell.lean`, atop `6/clank-lab@e3934ac3`): proves 8 new theorems (`sum_hJ_le_multishell`, `faceArea_eq_of_word`, `coneVol_sum_eq_of_transitive`, `mem_Z0_of_faceArea_pos`, `sum_coneVol_filter_Z0`, `c_lt_of_eq3_multishell`, `five_of_seven_eff`, `certificate_endpoint_int_multishell`) with `0 sorry` and standard Lean axioms `[propext, Classical.choice, Quot.sound]` only (audited by `MultiShellAxioms.lean`; invalid overlapping-shell control rejected by `MultiShellNeg.lean`). Eliminates any external covering-radius theorem via an in-kernel positive-facet-area lemma.
- **Zero-MC Strict Local Optimality Certificates** (400-bit Arb unmodified `check_pair.py` + `count_norms.c`, 160-bit Arb `check_facet_arb.py` Reverse Facet Stratification, deterministic exact-rational Pure-DeepLLL bases, exact `int64` BFS shell transitivity, `0` nonfinite fallbacks):
  - **Primal $\Lambda_{22}$** (unmodified single-shell `check_local.py` ACCEPT): $\overline{G}_{\mathrm{ub}} \le 0.0690322 < 0.0711967$ (**`>= +3.1356%`** margin).
  - **World-Record Dual $\Lambda_{23}^{\ast}$** (`scale = 4`): $\theta(15/4) \ge 0.4314205$, $\theta(4) \ge 0.1301125$, $\lambda_{\mathrm{eff}} \ge 3.4536779$, $\overline{G}_{\mathrm{ub}} \le 0.0692437 < 0.0703080$ (**`>= +1.5370%`** margin).
  - **World-Record Dual $\Lambda_{22}^{\ast}$** (`scale = 6`): $\theta(3) \ge 0.3104760$, $\theta(11/3) \ge 0.3120564$, $\theta(4) \ge 0.0168270$, $\lambda_{\mathrm{eff}} \ge 3.1046512$, $\overline{G}_{\mathrm{ub}} \le 0.0687614 < 0.0692660$ (**`>= +0.7339%`** margin).

### 2. Track 1B — Multi-Coset Periodic Non-Lattice Quantizers (`n = 7, 9..20`)
- **Exact FP64 GPU/CPU $K$-Coset Schnorr–Euchner CVP Engine** (`cuda/periodic_cvp_kernels.cu`, `python/periodic_quantizer_core.py`, `python/periodic_zoo.py`) with exact unit average covolume $\det(L)/K = 1$ ($\le 2.5 \times 10^{-15}$), algebraic non-lattice certification ($\delta_{\mathrm{lat}} > 0.9999$), and Paired-CRN across arbitrary $K_0, K_1$ (VRF up to `3.14e6x`).
- **Ten Certified SOTA-Beating Non-Lattice Dimensions (`n = 7, 9..17`, 8 New in `n = 10..17`):**
  - Classical sphere-packing non-lattices fail as quantizers (`P10c` `+91.8σ`, `P11a` `+116.5σ`, `P12a` `+100.2σ`, `P13a` `+65.2σ`).
  - Swapped-Glue $D_a \times D_b$ (`D5xD5_P4s_opt` `-107.3σ` in $n = 10$; `D6xD5_P4s_opt` `-57.4σ` in $n = 11$) and $\mathbb{F}_4$-MDS $[4,2,3]_4$ coded products (`D3x4_mds423_sw1` `-101.9σ` in $n = 12$; `D4_D3x3_mds423_sw4` `-100.5σ` in $n = 13$).
  - Stabilizer-compressed Nordstrom–Robinson Construction A (`K = 8` over $L_{\mathrm{RM}(1,4)}$): `NR14_ps128_d5_opt` (`-122.3σ`), `NR15_short128_d6` (`-186.4σ`), **`NR16_256_d6` (`0.0680779 ± 1.52e-6`, `-144.7σ` below $BW_{16}$, independently confirmed with zero CUDA and zero CVP via brute-force NumPy torus sampling `0.0680712 ± 2.54e-5`)**, and two-/three-layer **`NR17_2L_h110` (`0.0680924`, `-17.4σ`) / `NR17_3L_h110` (`0.0680899`, `-18.9σ`)** beating our own `Parametric Lambda_17*(s*)`.
- **Local Periodic Stability Audit (`n = 16..20`):** `0/32` locally unstable coset-buckling directions at $K \in \{2, 3\}$ everywhere, establishing that local lattice optimality + local periodic stability fail to imply global lattice optimality by $n = 16$.

### 3. Single-Lattice `v1.2.0` Precision & Curvature Audits (`data/`)
- **`n = 17` 268.4M-Sample Certification:** `0.06811969 ± 5.10e-7` ($\chi^2/\mathrm{dof} = 0.593$), agreeing with Erik Agrell's independent optimization (`0.06812020 ± 5.5e-7 [2σ]`, $z = -0.88$).
- **Re-Centered Paired-CRN $s^{\ast}$ Brackets (`n = 17..19`):** `1.08512 ± 0.00042`, `1.03393 ± 0.00040`, `1.01798 ± 0.00068` (`2σ`); canonical archived $s^{\ast}$ matrices lie within $|\Delta G| \le 7.4 \times 10^{-9}$ of the exact curve minima.
- **Non-Leech Runner-Up Audit (`n = 18..20`):** Best non-Leech candidates remain `+8.4σ` to `+37.4σ` worse than our Leech-derived records.
- **$\mathrm{Aut}$-Irrep Riemannian Hessian Audit (`n = 20..23`):** All irreducible $\mathrm{Sym}_0^2$ blocks strictly positive definite (`0` alerts, $\min z \in [5.65\sigma, 7.75\sigma]$).

### 4. Preprint, Verification Suite & Hybrid Licensing
- Added arXiv-ready LaTeX preprint (`paper/main.tex`, `paper/references.bib`, `CC-BY-4.0`).
- Upgraded `verify_quantizers.py`, `tests/test_v12_breakthroughs.py`, and `.github/workflows/verify.yml` to verify all 7 single-lattice records, all 3 Track 1A receipts, all 13 Track 1B periodic codebooks (including exact point-by-point `K = 256` vs. `K = 8` `NR16` equivalence), Lean lexical hygiene across all `.lean` files, and LF-normalized `SHA256SUMS.txt`.
- Hybrid SPDX licensing: `CC0-1.0` (data/matrices/proof witnesses), `MIT` (original code), `Apache-2.0` (vendored `6/clank-lab` components in `multishell_deeb/`), and `CC-BY-4.0` (`paper/` manuscript).
