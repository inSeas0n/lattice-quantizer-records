<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="Lattice and Periodic Quantizer Records (v1.2.1: Single-Lattice n = 17..23, Track 1A Zero-MC Multi-Shell Deeb Proofs, Track 1B Multi-Coset Periodic Quantizers n = 7, 9..20, and Zero-MC Proofs G(NR_16) < G(BW_16) and G(D_7^+) < G(E_7^*))" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<p align="center">
  <a href="https://github.com/inSeas0n/lattice-quantizer-records/releases/tag/v1.2.1"><img src="https://img.shields.io/github/v/release/inSeas0n/lattice-quantizer-records?style=flat-square&color=e5a000&label=Release" alt="Release v1.2.1"></a>
  <a href="https://doi.org/10.5281/zenodo.25100226"><img src="https://img.shields.io/badge/v1.2.1_DOI-10.5281%2Fzenodo.25100226-e5a000?style=flat-square" alt="v1.2.1 DOI"></a>
  <a href="https://doi.org/10.5281/zenodo.25025975"><img src="https://img.shields.io/badge/Concept_DOI-10.5281%2Fzenodo.25025975-5c6370?style=flat-square" alt="Concept DOI"></a>
</p>

<p align="center">
  <a href="https://github.com/inSeas0n/lattice-quantizer-records/actions/workflows/verify.yml"><img src="https://img.shields.io/github/actions/workflow/status/inSeas0n/lattice-quantizer-records/verify.yml?branch=main&style=flat-square&label=CI" alt="Verify Lattice Quantizer Records"></a>
  <a href="https://orcid.org/0009-0007-1081-324X"><img src="https://img.shields.io/badge/ORCID-0009--0007--1081--324X-a6ce39?style=flat-square&logo=orcid&logoColor=white" alt="ORCID"></a>
  <a href="https://jordanendres.com/records#lattice-quantizers"><img src="https://img.shields.io/badge/Interactive_Showcase-jordanendres.com-7472fe?style=flat-square" alt="Interactive Showcase"></a>
</p>

<p align="center">
  <a href="LICENSE-DATA-CC0"><img src="https://img.shields.io/badge/Data_%26_Witnesses-CC0--1.0-30b89b?style=flat-square" alt="Data License: CC0-1.0"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/Code-MIT-3085ff?style=flat-square" alt="Code License: MIT"></a>
  <a href="multishell_deeb/LICENSE_CLANK_LAB"><img src="https://img.shields.io/badge/Track_1A_Upstream-Apache--2.0-d27b2d?style=flat-square" alt="Upstream Track 1A License: Apache-2.0"></a>
  <a href="LICENSE-DOCS-CC-BY-4.0"><img src="https://img.shields.io/badge/Preprint-CC--BY--4.0-8b5cf6?style=flat-square" alt="Preprint License: CC-BY-4.0"></a>
</p>

# Lattice and Periodic Vector Quantizer Records (`v1.2.1`)

**Version `v1.2.1` DOI:** [`10.5281/zenodo.25100226`](https://doi.org/10.5281/zenodo.25100226) *(Concept: [`10.5281/zenodo.25025975`](https://doi.org/10.5281/zenodo.25025975); prior `v1.2.0`: [`10.5281/zenodo.25079969`](https://doi.org/10.5281/zenodo.25079969); `v1.1.0`: [`10.5281/zenodo.25057862`](https://doi.org/10.5281/zenodo.25057862); `v1.0.1`: [`10.5281/zenodo.25025976`](https://doi.org/10.5281/zenodo.25025976))* · **Preprint Source:** [`paper/main.tex`](paper/main.tex) · **Showcase:** [jordanendres.com/records#lattice-quantizers](https://jordanendres.com/records#lattice-quantizers)

> **Three complementary advances in high-dimensional Euclidean vector quantization, maintaining strict epistemic separation between zero-Monte-Carlo mathematical proofs and unbiased FP64 Monte Carlo empirical records:**
> 1. **Single-Lattice Frontier (`n = 17..23`):** Exact Steiner $S(5,8,24)$ / Schur's Lemma anisotropy dichotomy yielding parametric $\Lambda_{17}^{\ast}(s^{\ast}) \dots \Lambda_{19}^{\ast}(s^{\ast})$ and rigid $\Lambda_{20}^{\ast} \dots \Lambda_{23}^{\ast}$ (with `268.4M`-sample $n = 17$ certification agreeing with Erik Agrell at $z = -0.88$, Paired-CRN $s^{\ast}$ brackets, non-Leech runner-up audits, $\mathrm{Aut}$-irrep curvature audits, and pure `Init`-only Lean 4.36.0 estimator certificates).
> 2. **Track 1A — Zero-MC Formal Local Optimality Proofs (`multishell_deeb/`):** Formalized **Multi-Shell Deeb Theorem** in Lean 4.36.0 (`0 sorry`, standard axioms only) + 400-bit/160-bit Arb Reverse Facet Stratification certifying strict local optimality with **zero Monte Carlo** and **zero external covering-radius hypotheses** for primal $\Lambda_{22}$ (`>= +3.1356%`) and world-record duals $\Lambda_{23}^{\ast}$ (`>= +1.5370%`) and $\Lambda_{22}^{\ast}$ (`>= +0.7339%`).
> 3. **Track 1B — Multi-Coset Periodic Non-Lattice Quantizers (`n = 7, 9..20`) & Zero-MC Proofs $`G(\mathrm{NR}_{16}) < G(BW_{16})`$ and $`G(D_7^+) < G(E_7^{\ast})`$ (`nr16_bw16_proof/`, `multishell_deeb/lean/`, `lean/`):** Exact FP64 GPU/CPU $K$-coset Schnorr–Euchner CVP codebooks beating single-lattice SOTA in **ten** dimensions $n = 7, 9..17$ (eight new dimensions $n = 10..17$), including stabilizer-compressed Nordstrom–Robinson `NR16` (`K = 8` over $`\mathrm{RM}(1,4)`$) beating $BW_{16}$ by `-144.7σ` (independently confirmed with zero CUDA and zero CVP) and two-/three-layer `NR17` stackings beating our own $\Lambda_{17}^{\ast}(s^{\ast})$ by `-17.4σ` / `-18.9σ`, crowned by two **zero-Monte-Carlo, zero-quadrature formal proofs**: (a) $`G(\mathrm{NR}_{16}) \le 0.068106535 < 0.068124209 \le G(BW_{16})`$ (margin $> 1.767 \times 10^{-5}$; 400-bit Arb + exhaustive `__int128` over `17.18B` boxes + Lean 4.36.0), and (b) **new in `v1.2.1`**, a **100% pure-Lean 4.36.0 + Mathlib closed-form proof** (zero Arb, zero C++, zero discretization) certifying $`G(D_7^+) = \frac{178{,}751}{2{,}457{,}600} < \frac{72{,}747{,}945{,}969}{10^{12}} < G(E_7^{\ast})`$ (margin $> 1.3977 \times 10^{-5}$), paired with P. Graham's Dec 2026 Lean 4 local-optimality certificate for $E_7^{\ast}$ (`doi:10.5281/zenodo.24989653`).

> **Strict Epistemic Boundary:**
> - **Zero-MC Mathematical Proofs (Track 1A, `nr16_bw16_proof/`, & `lean/`):** `multishell_deeb/` combines kernel-checked **Lean 4.36.0** theorems (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only) with unmodified `6/clank-lab@e3934ac3` checkers (`check_local.py`, `check_pair.py`, `count_norms.c`) and 400-bit/160-bit `python-flint` Arb ball arithmetic (`check_facet_arb.py`, `enumerate_shells.c`). `nr16_bw16_proof/` proves $`G(\mathrm{NR}_{16}) < G(BW_{16})`$ with zero Monte Carlo and zero numerical quadrature via closed-form 400-bit Arb caps, exact `AGL(4,2)` rational Box-DS tables, exhaustive `__int128` verification over `17,179,869,184` boxes, Mathlib Lean 4.36.0 (`NR16VsBW16.lean`), and standalone pure `Init`-only Lean 4.36.0 (`lean/NR16SeparationCert.lean`, 13 theorems); note that global 16D *lattice* optimality of $BW_{16}$ remains open. In 7D, `multishell_deeb/lean/LatticeQuantizer/D7PlusVsE7Dual.lean` proves $`G(D_7^+) = \frac{178{,}751}{2{,}457{,}600} < \frac{72{,}747{,}945{,}969}{10^{12}} < G(E_7^{\ast})`$ (`d7Plus_lt_e7Dual_zero_mc`, margin $> 1.3977 \times 10^{-5}$) **100% inside the Lean 4.36.0 + Mathlib kernel** with zero Arb, zero C++, and zero numerical discretization (19 theorems, 0 warnings under `-D warningAsError=true`; mirrored by standalone pure `Init`-only `lean/D7PlusSeparationCert.lean`, 22 theorems with zero `Classical.choice`); global 7D *lattice* optimality of $E_7^{\ast}$ likewise remains open. `lean/LatticeQuantizerCRN.lean` proves 11 pure `Init`-only theorems certifying our Paired-CRN, Babai-CV, and $\mathfrak{sl}(n)$ descent identities.
> - **Unbiased FP64 Monte Carlo Numerical Frontier (Single-Lattice `n = 17..23` & Track 1B):** All absolute normalized second moments $\hat{G}$ reported below are **unbiased IEEE-754 FP64 Monte Carlo estimates** via exact unbounded Schnorr–Euchner sphere decoding (NOT closed-form analytic Voronoi polytope integrals), cross-checked via paired CPU/GPU exact parity, zero-CUDA brute-force NumPy verification (`NR16`), and Unimodular-Torus Paired Common Random Numbers (CRN). Global optimality remains open in $n \ge 5$.

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/nsm-frontier-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/nsm-frontier-light.svg">
    <img alt="Normalized second moment frontier across n = 17..23 and parametric Lambda_17*(s) Paired-CRN sweep" src="assets/nsm-frontier-light.svg" width="100%">
  </picture>
</p>

---

## Pillar 1: Single-Lattice Frontier (`n = 17..23`, FP64 Monte Carlo + Paired-CRN)

| $n$ | Canonical Lattice | Samples ($N$) | $\hat{G}$ (FP64 Babai-CV) | $\pm 2\sigma$ | Paired-CRN $\Delta G$ vs. Rigid | 2025–2026 SOTA | CS85 LB | Gap Closed | Local Optimality Status |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---|
| 17 | **Parametric $\Lambda_{17}^{\ast}(s^{\ast}=1.08691)$** (`1+16`) | 268,435,456 | **`0.06811969`** | `1.02e-6` | **`-1.846e-5 ± 1.86e-7`** (`+198.9σ`, `67.1M`) | `0.0682308` (Zhang '25) | `0.0672706` | `11.6%` | Matches E. Agrell (`z = -0.88`); beaten by `NR17` (Track 1B) |
| 18 | **Parametric $\Lambda_{18}^{\ast}(s^{\ast}=1.03420)$** (`2+16`) | 67,108,864 | **`0.06785880`** | `1.96e-6` | **`-4.308e-6 ± 1.45e-7`** (`+59.3σ`, `33.6M`) | `0.06800` (Zhang '25) | `0.0669787` | `13.8%` | Best non-Leech `BW16xZ2*` `+22.3σ` worse |
| 19 | **Parametric $\Lambda_{19}^{\ast}(s^{\ast}=1.01870)$** (`3+16`) | 67,108,864 | **`0.06759004`** | `1.87e-6` | **`-1.240e-6 ± 9.30e-8`** (`+26.7σ`, `33.6M`) | `0.06784419` (Zhang '25) | `0.0667085` | `22.4%` | Best non-Leech `NS_dim19*` `+37.4σ` worse |
| 20 | **Rigid $\Lambda_{20}^{\ast}$** ($D_4^{\perp}$ dual, $\mathrm{Aut}$ irred.) | 33,554,432 | **`0.06725068`** | `2.52e-6` | Stationary ($C = G I_{20}$) | `0.06769` (Kudryashov '10) | `0.0664575` | `35.6%` | $\mathrm{Aut}$-irreps `160 + 45 + 4`, PD `min z = 7.75σ` |
| 21 | **Rigid $\Lambda_{21}^{\ast}$** ($A_3^{\perp}$ dual, $\mathrm{Aut}$ irred.) | 16,777,216 | **`0.06695780`** | `3.41e-6` | Stationary ($C = G I_{21}$) | `0.067770876` (Zhang '25) | `0.0662236` | `52.5%` | $\mathrm{Aut}$-irreps `210 + 20`, PD `min z = 5.65σ` |
| 22 | **Rigid $\Lambda_{22}^{\ast}$** ($A_2^{\perp}$ dual, $\mathrm{Aut}$ irred.) | 16,777,216 | **`0.06659928`** | `3.23e-6` | Stationary ($C = G I_{22}$) | `0.067177728` (Zhang '25) | `0.0660050` | `49.3%` | **PROVED strict local min (Zero-MC, Track 1A)** |
| 23 | **Rigid $\Lambda_{23}^{\ast}$** ($A_1^{\perp}$ dual, $\mathrm{Aut}$ irred.) | 16,777,216 | **`0.06622712`** | `3.05e-6` | Stationary ($C = G I_{23}$) | `0.06912` (Lyu '22; primal $\Lambda_{23}$ `0.0662705`) | `0.0658002` | `87.1%` | **PROVED strict local min (Zero-MC, Track 1A)** |

*(CS85 LB denotes the Conway–Sloane 1985 conjectured simplex lower bound tabulated in Agrell & Allen 2023, Table I; Zador's unconditional sphere lower bound runs from `0.0662743` at $`n = 17`$ to `0.0649244` at $`n = 23`$.)*

### `v1.2.0` Precision, Curvature, & Non-Leech Audits (`data/`)

- **268.4M-Sample $n = 17$ Certification & Independent Confirmation (`data/n17_268m_and_frontier_audit.json`):** Eight independent `33.55M` Babai-CV chunks ($\chi^2/\mathrm{dof} = 0.593$) give $\hat{G} = 0.06811969 \pm 5.10 \times 10^{-7}$ ($2\sigma = 1.02 \times 10^{-6}$), agreeing closely with Erik Agrell's independent unpublished optimization of the same $1 + 16$ $BW_{16}$-projected family ($`0.06812020 \pm 5.5 \times 10^{-7}\ [2\sigma]`$, $s \approx 1.09$, private communication, Dec. 2026; combined $z = -0.88$).
- **Re-Centered Paired-CRN $s^{\ast}$ Precision Brackets (`data/s_star_precision_bracket_n17_19.json`):** Weighted-least-squares quadratic fits across symmetric step brackets (VRF up to `196,824x`, $\chi^2/\mathrm{dof} \in [0.32, 0.95]$) pin the continuous bowl minima to $`s^{\ast}_{17} = 1.08512 \pm 0.00042\ (2\sigma)`$, $`s^{\ast}_{18} = 1.03393 \pm 0.00040\ (2\sigma)`$, and $`s^{\ast}_{19} = 1.01798 \pm 0.00068\ (2\sigma)`$, confirming that the canonical archived matrices sit within $|\Delta G| \le 7.4 \times 10^{-9}$ of the exact curve bottoms (two orders of magnitude below $\sigma$). Direct `33.55M` Paired-CRN at $n = 17$ resolves $G(1.09) - G(1.08691) = +5.02 \times 10^{-8} \pm 4.74 \times 10^{-9}$ (`10.6σ`).
- **Non-Leech Runner-Up Audit (`n = 18..20`):** Screened non-Leech $BW_{16}$-glued products and Nebe–Sloane duals remain strictly worse: `BW16xZ2_n2=0_n3=3*` in $n = 18$ (`0.06790754`, `+22.3σ`), `NS_dim19kis9480min4det160*` in $n = 19$ (`0.06766863`, `+37.4σ`), and `BW16xD4_idx16_n2=3_n3=12*` in $n = 20$ (`0.06727446`, `+8.4σ`).
- **$\mathrm{Aut}(\Lambda_{n}^{\ast})$-Irrep Riemannian Hessian Curvature Audit (`data/aut_irrep_curvature_n20_23.json`):** Exact shell fourth-moment decomposition partitions $\mathrm{Sym}_0^2(\mathbb{R}^n)$ into `160 + 45 + 4` ($n = 20$, commutant 4), `210 + 20` ($n = 21$, commutant 3), `252` ($n = 22$, commutant 2), and `275` ($n = 23$, commutant 2). Paired-CRN probes ($`\varepsilon \in \{0.03, 0.05\}`$) certify strictly positive curvature on **every** irrep block (`0` alerts; $H \in [0.000943, 0.001676]$, $\min z \in [5.65\sigma, 7.75\sigma]$).
- **Steiner $S(5,8,24)$ / Schur's Lemma Dichotomy:** Exact enumeration of all `196,560` minimal vectors of $\Lambda_{24}$ (reproduced in `< 0.5 s` by `verify_quantizers.py`) proves the exact $(n - 16) \oplus 16$ eigenvalue split in $n = 17, 18, 19$ (`1032 vs 1272`, `1548 vs 1656`, `2192 vs 2256`) versus exact scalar 2-design isotropy in $n = 20, 21, 22, 23$ (`3480`, `5280`, `9072`, `16200`).

---

## Pillar 2 (Track 1A): Zero-MC Multi-Shell Deeb Local Optimality Proofs (`multishell_deeb/`)

Single-shell Deeb local optimality ($`G(L) < \frac{n \lambda_1(L)}{2(n+1)(n+2)\,\mathrm{vol}(L)^{2/n}}`$ for $\mathrm{commutant} \le 2$) certifies primal $\Lambda_{22}$ directly, but fails structurally on duals $\Lambda_{23}^{\ast}$ ($\lambda_1 = 3$, RHS `0.06107`) and $\Lambda_{22}^{\ast}$ ($\lambda_1 = 8/3$, RHS `0.05950`) because their minimal shells carry only a small share of Voronoi cone volume.

We formalized the **Multi-Shell Deeb Theorem** (`multishell_deeb/lean/LatticeQuantizer/MultiShell.lean`, atop `6/clank-lab@e3934ac3`, Lean 4.36.0, `18,303` Lake build jobs, `0 sorry`, audited via `MultiShellAxioms.lean` to use strictly `[propext, Classical.choice, Quot.sound]`, paired with failing negative control `MultiShellNeg.lean`): for pairwise-disjoint transitive higher shells $S_k$ of squared norm $r_k > \lambda_0$ with certified Voronoi cone-volume fractions $\theta_k > 0$, positive facet area automatically implies Voronoi relevance ($S_k \subset Z_0(L)$, **zero external covering-radius theorem required**) and upgrades $\lambda_1$ to $\lambda_{\mathrm{eff}} = \lambda_0 + \sum_k \theta_k (r_k - \lambda_0)$.

| Lattice | Mode | Cutoff $B$ | Enumerated Vecs | Pure-DS $\overline{G}_{\mathrm{ub}}$ (400-bit Arb) | Certified $\lambda_{\mathrm{eff}}$ (160-bit Arb) | Deeb $\mathrm{RHS}_{\mathrm{lb}}$ | Certified Margin LB |
|---|---|---:|---:|---:|---:|---:|---:|
| **$\Lambda_{22}$** (primal) | Single-shell (`check_local.py` ACCEPT) | `11` (`10`) | `520,800,918` | `<= 0.0690322` | `4.0000000` | `>= 0.0711967` | **`>= +3.1356%`** |
| **$\Lambda_{23}^{\ast}$** (dual) | Multi-shell Reverse Facet Stratification | `35` | `372,681,514` | `<= 0.0692437` | `>= 3.4536779` | `>= 0.0703080` | **`>= +1.5370%`** |
| **$\Lambda_{22}^{\ast}$** (dual) | Multi-shell Reverse Facet Stratification | `53` (`51`) | `541,307,388` | `<= 0.0687614` | `>= 3.1046512` | `>= 0.0692660` | **`>= +0.7339%`** |

Certified transitive higher shells (exact `int64` BFS transitivity, `0` nonfinite fallbacks, `beyond_B_zero_cuts_verified = True`):
- **$\Lambda_{23}^{\ast}$** (`scale = 4`): $r = 15/4$ (`94,208` vecs, $\theta \ge 0.4314205$) and $r = 4$ (`93,150` vecs, $\theta \ge 0.1301125$).
- **$\Lambda_{22}^{\ast}$** (`scale = 6`): $r = 3$ (`8,448` vecs, $\theta \ge 0.3104760$), $r = 11/3$ (`124,416` vecs, $\theta \ge 0.3120564$), and $r = 4$ (`49,896` vecs, $\theta \ge 0.0168270$).

See [`multishell_deeb/README.md`](multishell_deeb/README.md) for deterministic Pure-DeepLLL hashes, upstream provenance (`Apache-2.0`), and exact reproduction commands.

---

## Pillar 3 (Track 1B): Multi-Coset Periodic Non-Lattice Quantizers (`n = 7, 9..20`)

Using an exact FP64 GPU/CPU $K$-coset Schnorr–Euchner CVP engine (`cuda/periodic_cvp_kernels.cu`, `python/periodic_quantizer_core.py`, `python/periodic_zoo.py`), we evaluate periodic unions $\mathcal{P} = \bigcup_{k=0}^{K-1}(\Lambda + t_k)$ normalized to exact unit average covolume $\det(L)/K = 1$ (error $\le 2.5 \times 10^{-15}$) with algebraic non-lattice certification ($\delta_{\mathrm{lat}} > 0.9999$, $d_{\min} > 1.279$).

| $n$ | Single-Lattice SOTA ($G_{\mathrm{SOTA}}$) | Track 1B Non-Lattice Champion (`data/periodic/candidates/`) | $K$ | $\hat{G} \pm 1\sigma$ (`134M` / `33.6M` / `8.4M`) | $\Delta G$ vs. SOTA ($z$) | Status |
|---:|---|---|---:|---:|---:|---|
| 7 | $E_7^{\ast}$ (`0.0731160`) | `D7_plus_canonical` | 2 | `0.0727342 ± 1.54e-6` | `-0.0003818` (`-207.6σ`) | Beats (AE98) |
| 9 | $\mathrm{AE}_9$ (`0.0716226`) | `D9_plus_canonical` | 2 | `0.0711044 ± 1.24e-6` | `-0.0005182` (`-418.6σ`) | Beats (AE98) |
| 10 | $D_{10}^{+}$ (`0.0708138`) | **`D5xD5_P4s_opt`** *(Swapped-Glue; `P10c` fails `+91.8σ`)* | 4 | **`0.0705697 ± 2.27e-6`** | **`-0.0002441` (`-107.3σ`)** | **NEW** |
| 11 | $A_{11}^{3}$ (`0.0704263`) | **`D6xD5_P4s_opt`** *(Swapped-Glue; `P11a` fails `+116.5σ`)* | 4 | **`0.0703038 ± 2.13e-6`** | **`-0.0001225` (`-57.4σ`)** | **NEW** |
| 12 | Glued $D_6 \times D_6$ (`0.0700312`) | **`D3x4_mds423_sw1`** *($`\mathbb{F}_4`$-MDS; `P12a` fails `+100.2σ`)* | 16 | **`0.0698292 ± 1.98e-6`** | **`-0.0002020` (`-101.9σ`)** | **NEW** |
| 13 | Glued $A_7 \times D_5 \times \mathbb{Z}$ (`0.0696976`) | **`D4_D3x3_mds423_sw4`** *($`\mathbb{F}_4`$-MDS; `P13a` fails `+65.2σ`)* | 16 | **`0.0695099 ± 1.87e-6`** | **`-0.0001877` (`-100.5σ`)** | **NEW** |
| 14 | Glued $K'_{10} \times D_4$ (`0.0692618`) | **`NR14_ps128_d5_opt`** *(Punctured/Shortened NR)* | 8 | **`0.0690479 ± 1.75e-6`** | **`-0.0002139` (`-122.3σ`)** | **NEW** |
| 15 | $\Lambda_{15}^{\ast}$ (`0.0688717`) | **`NR15_short128_d6`** *(Shortened NR)* | 8 | **`0.0685678 ± 1.63e-6`** | **`-0.0003039` (`-186.4σ`)** | **NEW** |
| 16 | $BW_{16}$ (`0.0682976`) | **`NR16_256_d6`** *(Exact $`(2\mathbb{Z}^{16} + N_{16})/\sqrt{2}`$)* | 8 | **`0.0680779 ± 1.52e-6`** | **`-0.0002197` (`-144.7σ`)** | **NEW** |
| 17 | $\Lambda_{17}^{\ast}(s^{\ast})$ (`0.0681197`) | **`NR17_2L_h110`** *(2-layer NR; `3L` `K=24`: `0.0680899`, `-18.9σ`)* | 16 | **`0.0680924 ± 1.49e-6`** | **`-0.0000273` (`-17.4σ`)** | **NEW** |
| 18 | $\Lambda_{18}^{\ast}(s^{\ast})$ (`0.0678588`) | `D3x6_hex6_swAll` | 64 | `0.0679211 ± 2.84e-6` | `+0.0000623` (`+20.7σ`) | Lattice SOTA holds |
| 19 | $\Lambda_{19}^{\ast}(s^{\ast})$ (`0.0675900`) | `L18star_ABC_h072` | 3 | `0.0677579 ± 2.74e-6` | `+0.0001678` (`+58.0σ`) | Lattice SOTA holds |
| 20 | Rigid $\Lambda_{20}^{\ast}$ (`0.0672507`) | `L19star_ABC_h072` | 3 | `0.0674824 ± 2.61e-6` | `+0.0002317` (`+79.8σ`) | Lattice SOTA holds |

Key structural findings from Track 1B:
- **Zero-CUDA, Zero-CVP Independent Verification of `NR16` vs. $BW_{16}$:** Because the Nordstrom–Robinson $(16, 256, 6)$ code $N_{16}$ has translation stabilizer $\mathrm{RM}(1,4)$ of order 32, $(2\mathbb{Z}^{16} + N_{16})/\sqrt{2}$ compresses **identically** from $K = 256$ over $2\mathbb{Z}^{16}$ to $K = 8$ over $L_{\mathrm{RM}(1,4)}$ (verified point-by-point to `< 1e-12` in `verify_quantizers.py` and `pytest`). A brute-force pure-NumPy torus Monte Carlo over all 256 codewords (`120,000` samples, zero CUDA, zero CVP) gives `0.0680712 ± 2.54e-5` (`-0.26σ` vs. GPU, `-8.9σ` below $BW_{16}$).
- **Zero-MC, Zero-Quadrature Proof that $`G(\mathrm{NR}_{16}) < G(BW_{16})`$ (`nr16_bw16_proof/`):** Elevating the `-144.7σ` empirical gap to a rigorous mathematical theorem, Half A (`certify_bw16_lb_arb.py`, `3.9 s`) constructs $BW_{16}$ explicitly (`det = 4096`), verifies the uniform inner-product histogram across all `4,320` minimal vectors (`9,329,040` pairs), and applies closed-form 400-bit Arb spherical-cap Dawson–Sankoff bounds across `M = 16,000` monotone subintervals to prove $`G(BW_{16}) \ge 68{,}124{,}209{,}041{,}980 / 10^{15} = 0.068124209042`$ (zero quadrature, no covering-radius hypothesis). Half B (`build_nr16_exact_tables.py` + `verify_nr16_l4_exact.cpp`, `16 s` total) verifies the exact `AGL(4,2)` 5-orbit syndrome partition (`256 + 4096 + 30720 + 28672 + 1792 = 65536`), computes exact rational 1D $w = u + v$ Box-DS tables (`fractions.Fraction`), and exhaustively certifies all `27,534,026` canonical orbit representatives covering `17,179,869,184` 16D boxes in pure `__int128` arithmetic (zero floating-point operations) to prove $`G(\mathrm{NR}_{16}) \le 32375733944221123722977393896 / 475368975085586025561263702016 = 0.068106535430`$, clearing $`BW_{16}`$ by $> 1.76736 \times 10^{-5}$ (machine-checked in Lean 4.36.0 via `lean/NR16SeparationCert.lean` and `multishell_deeb/lean/LatticeQuantizer/NR16VsBW16.lean`; see [`nr16_bw16_proof/README.md`](nr16_bw16_proof/README.md)).
- **100% Pure-Lean 4.36.0 Closed-Form Proof that $`G(D_7^+) < G(E_7^{\ast})`$ (`D7PlusVsE7Dual.lean` & `lean/D7PlusSeparationCert.lean`, `v1.2.1`):** In 7D, we eliminate every external binary, floating-point/Arb step, and Riemann-sum discretization to prove $`G(D_7^+) < G(E_7^{\ast})`$ **100% inside the Lean 4.36.0 + Mathlib kernel** (`0 sorry`, `0 warnings` under `-D warningAsError=true`, standard axioms `[propext, Classical.choice, Quot.sound]` only across all 19 exported theorems). On the upper-bound side (`d7PlusSet_not_lattice`, `d7Plus_exact_volume`, `d7Plus_exact_G`, `G_d7Plus_eq_periodic_nsm`), point-transitivity identifies $G(D_7^+)$ with the periodic fundamental-domain `Metric.infDist` NSM over `ZSpan.fundamentalDomain d7Basis`, and the even-sign-parity stabilizer $`|\mathrm{Aut}_0(D_7^+)| = |S_7 \ltimes (\mathbb{Z}_2^6)_{\mathrm{even}}| = 322{,}560`$ reduces $\mathrm{Vor}(D_7^+)$ to $322{,}560$ isometric copies of $C^+ \cup \sigma_7(C^-)$ ($35 + 35 = 70$ exact rational 7-simplices via recursive binary edge-bisection), certifying $\mathrm{Vol}(\mathrm{Vor}(D_7^+)) = 1$ and $G(D_7^+) = \frac{178{,}751}{2{,}457{,}600} = 0.0727339680989583\dots$. On the lower-bound side (`e7DualGram_dual_even_E7`, `e7Dual_G_lb`), certifying $A R = 2 I_7$ against the symmetric, even, $\det = 2$ $E_7$ root Gram matrix $R$, enumerating all `56` minimal vectors of $E_7^{\ast}$ (`756` $+1/3$-pairs, `756` $-1/3$-pairs, `28` $-1$-pairs), applying a 3-line geometric enclosing-cap inclusion (`cap_inter_subset_mid_cap`) plus exact $-1/3$ and $-1$ cap disjointness on $(0, 1119/1000]$ (`cap_disjoint_of_neg_inner`), `k = 1` Bonferroni, the exact degree-5 $S^6$ cap polynomial (`s6_cap_fraction_poly`), and the closed-form Bathtub integral at $R_0 = \frac{1119}{1000}$ (`bathtub_radial_lb`) proves $G(E_7^{\ast}) > \frac{72{,}747{,}945{,}969}{10^{12}} = 0.072747945969$ for *every* basis of $E_7^{\ast}$, yielding `d7Plus_lt_e7Dual_zero_mc` and `d7Plus_periodic_nsm_lt_e7Dual` with margin $> 1.3977 \times 10^{-5} > \frac{139}{10^7}$. Paired with P. Graham's Dec 2026 Lean 4 local-optimality certificate for $E_7^{\ast}$ (`doi:10.5281/zenodo.24989653`), this gives a fully kernel-checked 7D separation (global 7D *lattice* optimality of $E_7^{\ast}$ remains open).
- **Exact Covering Thickness Remark ($`\mathrm{NR}_{16}`$ vs. $`BW_{16}`$ and $`A_{16}^{\ast}`$, `v1.2.1`):** Across all five $\mathrm{AGL}(4,2)$ syndrome orbits of $N_{16}$, explicit codeword mixtures have per-coordinate error probability $\le 1/4$, proving exact covering radius $`R_{\mathrm{cov}}^2(\mathrm{NR}_{16}) = 2`$ (attained at $`(\frac{1}{2\sqrt{2}}, \dots, \frac{1}{2\sqrt{2}})`$ and at $`\mathbf{b}/\sqrt{2}`$ for all $`1{,}792`$ distance-4 syndromes $`\mathbf{b} \in \mathbb{F}_2^{16}`$) and exact covering thickness $`\Theta(\mathrm{NR}_{16}) = \frac{2\pi^8}{315} \approx 60.244641`$. While `37.57%` thinner than $`\Theta(BW_{16}) = \frac{729\pi^8}{71{,}680} \approx 96.500267`$, $`\mathrm{NR}_{16}`$ is $`3.93\times`$ thicker than $`\Theta(A_{16}^{\ast}) \approx 15.310927`$ (and $`5.19\times`$ thicker than the Dec 2026 lattice covering SOTA $`\Theta_{16} \le 11.614026`$), underscoring that optimal high-dimensional quantizers optimize *average* squared error rather than worst-case covering radius.
- **Local Periodic Stability Fails to Imply Global Lattice Optimality:** Probing 32 random sublattice coset-buckling directions at $`K \in \{2, 3\}`$ across $n = 16..20$ via Paired-CRN (`median VRF = 99x–200x`) finds **`0/32`** unstable directions ($z < -2$) everywhere. Thus $BW_{16}$ is formally locally optimal among lattices (Deeb / Graham 2026) and empirically locally stable against continuous periodic buckling, yet is rigorously beaten globally by the disconnected nonlinear codebook `NR16`.

---

## Quick Verification (CPU-Only, Zero GPU Required)

```bash
# 1. Standalone CPU verifier: n = 17..23 single-lattice + 196,560-vector Steiner dichotomy
#    + Track 1A receipts + Track 1B 13 periodic codebooks (incl. exact K=256 vs K=8 NR16)
#    + Zero-MC G(NR_16) < G(BW_16) proof receipt + SHA-256
python verify_quantizers.py --samples 64 --periodic-samples 4 --check-sha256

# 2. Full lint + pytest suite (includes Lean lexical hygiene across lean/ and multishell_deeb/lean/)
uv sync --dev
uv run ruff check verify_quantizers.py python/ tests/ multishell_deeb/checks/build_certificates.py multishell_deeb/checks/check_facet_arb.py nr16_bw16_proof/certify_bw16_lb_arb.py nr16_bw16_proof/build_nr16_exact_tables.py nr16_bw16_proof/assemble_and_audit_certificate.py
uv run pytest tests/ -v

# 3. (Optional) Verify pure Init-only Lean 4.36.0 certificates (zero Mathlib)
lean lean/LatticeQuantizerCRN.lean
! lean lean/LatticeQuantizerCRN_Neg.lean   # negative soundness control (must fail)
lean lean/NR16SeparationCert.lean
! lean lean/NR16SeparationCert_Neg.lean    # L=2 negative control (must fail)
lean lean/D7PlusSeparationCert.lean
! lean lean/D7PlusSeparationCert_Neg.lean  # 1.5e-5 overclaimed-margin control (must fail)

# 4. (Optional) Full Lean 4.36.0 + Mathlib, Arb & __int128 recomputation
#    See multishell_deeb/README.md and nr16_bw16_proof/README.md for exact commands.
```

### Matrix & Periodic Codebook Conventions

- **Single-Lattice Matrices (`data/matrices/`):** Lower-triangular $n \times n$ **row-generator matrix** $L$ ($`\Lambda = \{u L : u \in \mathbb{Z}^n\}`$) normalized to exact unit covolume $\prod_{i=0}^{n-1} L_{i,i} = 1$, with positive diagonal entries and size-reduced off-diagonals $|L_{i,j}| \le \frac{1}{2} L_{j,j}$, archived identically in `.npy`, `.csv`, and `.txt`.
- **Periodic Codebooks (`data/periodic/candidates/*.npz`):** Dual-LLL-reduced lower-triangular base lattice `L` ($\det(L) = K$) and fractional coset table `C` of shape `(K, n)` in $[0, 1)^n$ representing $\mathcal{P} = \bigcup_{k=0}^{K-1} (\mathbb{Z}^n + c_k) L$ with exact unit average cell volume $\det(L)/K = 1$.

---

## Repository Layout

- `data/matrices/` — Canonical `n = 17..23` single-lattice generator matrices (`CC0-1.0`).
- `data/canonical_records_n17_23.json`, `data/steiner_parametric_n17_20.json`, `data/parametric_n17_sweep.json` — Reconciled `v1.1.0` single-lattice records and sweeps (`CC0-1.0`).
- `data/n17_268m_and_frontier_audit.json`, `data/s_star_precision_bracket_n17_19.json`, `data/aut_irrep_curvature_n20_23.json` — `v1.2.0` `268.4M` $n = 17$ certification, Paired-CRN $s^{\ast}$ brackets, non-Leech runner-up audit, and $\mathrm{Aut}$-irrep curvature audit (`CC0-1.0`).
- `data/periodic/periodic_quantizer_frontier_n7_20.json`, `data/periodic/candidates/*.npz` — Track 1B certified multi-coset periodic frontier (`n = 7, 9..20`) and all 13 champion codebooks (`CC0-1.0`).
- `lean/LatticeQuantizerCRN.lean`, `lean/LatticeQuantizerCRN_Neg.lean` — Pure `Init`-only Lean 4.36.0 estimator certificates and failing negative control (`CC0-1.0`).
- `lean/NR16SeparationCert.lean`, `lean/NR16SeparationCert_Neg.lean` — Pure `Init`-only Lean 4.36.0 exact separation certificates for $`G(\mathrm{NR}_{16}) < G(BW_{16})`$ (13 theorems) and failing `L = 2` negative control (`CC0-1.0`).
- `lean/D7PlusSeparationCert.lean`, `lean/D7PlusSeparationCert_Neg.lean` — Pure `Init`-only Lean 4.36.0 exact rational separation certificate for $`G(D_7^+) < G(E_7^{\ast})`$ (22 theorems, zero `Classical.choice`, division-free integer LU determinant certification, `~5 s`, zero Mathlib) and failing `1.5e-5` overclaimed-margin negative control (`CC0-1.0`).
- `multishell_deeb/` — Track 1A Lean 4.36.0 Multi-Shell Deeb formalization (`MultiShell.lean`, `MultiShellAxioms.lean`, `MultiShellNeg.lean`), Mathlib measure-theoretic `NR16VsBW16.lean` (`NR16VsBW16Axioms.lean`, `NR16VsBW16Neg.lean`), 100% pure-Lean closed-form `D7PlusVsE7Dual.lean` (`D7PlusVsE7DualAxioms.lean`, `D7PlusVsE7DualNeg.lean`), unmodified `6/clank-lab@e3934ac3` checkers (`Apache-2.0`), 160-bit Arb facet certifier (`check_facet_arb.py`), and proof receipts (`results/`, `CC0-1.0`).
- `nr16_bw16_proof/` — Zero-MC, zero-quadrature computer-assisted proof that $`G(\mathrm{NR}_{16}) < G(BW_{16})`$: 400-bit Arb lower bound (`certify_bw16_lb_arb.py`), exact `AGL(4,2)` rational table builder (`build_nr16_exact_tables.py`), exhaustive `__int128` C++20 certifier (`verify_nr16_l4_exact.cpp`), independent audit assembler (`assemble_and_audit_certificate.py`, `MIT`), and JSON proof certificates (`results/`, `CC0-1.0`).
- `paper/` — arXiv-ready LaTeX preprint (`main.tex`, `references.bib`, `README.md`, `CC-BY-4.0`).
- `python/`, `cuda/`, `verify_quantizers.py`, `tests/` — Exact CPU/GPU single-lattice and multi-coset periodic CVP engines, periodic zoo constructors, standalone CPU verifier, and regression test suite (`MIT`).
- `SHA256SUMS.txt` — LF-normalized SHA-256 manifest of all tracked repository files (`CC0-1.0`).

---

## Literature References

- E. Agrell and T. Eriksson, *"Optimization of lattices for quantization,"* IEEE Trans. Inf. Theory, vol. 44, no. 5, pp. 1814–1828, 1998.
- E. Agrell and B. Allen, *"On the best lattice quantizers,"* IEEE Trans. Inf. Theory, vol. 69, no. 12, pp. 7650–7658, 2023 (`arXiv:2202.09605`).
- E. Agrell, D. Pook-Kolb, and B. Allen, *"Optimization and identification of lattice quantizers,"* IEEE Trans. Inf. Theory, vol. 71, no. 8, pp. 6490–6501, Aug. 2025 (`arXiv:2401.01799`).
- D. Pook-Kolb, E. Agrell, and B. Allen, *"Parametric lattices are better quantizers in dimensions 13 and 14,"* Nov. 2024 (`arXiv:2411.19250`).
- S. Lyu, Z. Wang, C. Ling, and H. Chen, *"Better lattice quantizers constructed from complex integers,"* IEEE Trans. Commun., vol. 70, no. 12, pp. 7932–7940, 2022 (`arXiv:2204.01105`).
- L. Zhang, H. Cao, J. Li, and M. Yu, *"Gradient based method for the fusion of lattice quantizers,"* Feb. 2025 (`arXiv:2502.06887`).
- A. D. Aydın and M. Iacobelli, *"Local crystallization in three-dimensional quantization,"* Oct. 2026 (`arXiv:2610.28547`).
- T. Liu, *"The optimal four-dimensional lattice quantizer and bounds from Voronoi facets,"* Nov. 2026 (`arXiv:2611.00100`).
- M. Deeb, *"Locally optimal lattice quantizers and curvature of the quantizer constant,"* Dec. 2026 (`github.com/mikewolfd/fast-silicon`).
- P. Graham, *"E6, E7, their duals and $`\Lambda_{23}`$ are locally optimal lattice quantizers,"* Dec. 2026 (`doi:10.5281/zenodo.24989653`, `github.com/6/clank-lab`).
- D. A. Dawson and D. Sankoff, *"An inequality for probabilities,"* Proc. Amer. Math. Soc., vol. 18, no. 3, pp. 504–507, 1967.
- A. R. Hammons, P. V. Kumar, A. R. Calderbank, N. J. A. Sloane, and P. Solé, *"The $`\mathbb{Z}_4`$-linearity of Kerdock, Preparata, Goethals, and related codes,"* IEEE Trans. Inf. Theory, vol. 40, no. 2, pp. 301–319, 1994.
- J. H. Conway and N. J. A. Sloane, *"A lower bound on the average error of vector quantizers,"* IEEE Trans. Inf. Theory, vol. 31, no. 1, pp. 106–109, 1985; *Sphere Packings, Lattices and Groups* (SPLAG), 3rd ed., Springer, 1999.

---

## Author & AI Disclosure

**Jordan D. Endres** — Independent Researcher ([https://jordanendres.com](https://jordanendres.com), [jdendres93@gmail.com](mailto:jdendres93@gmail.com), ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X)).

*AI Assistance Disclosure:* This work made use of **Gemini 4 Neon xHigh** AI assistance for CUDA/Python/C/C++ tooling, Lean 4 proof structuring, Arb verification scaffolding, and manuscript preparation. Every formal theorem was machine-checked in the Lean 4.36.0 kernel (`0 sorry`, standard axioms only), every zero-MC bound was verified via 400-bit/160-bit Arb ball arithmetic, exact rational/`__int128` certification, and unmodified upstream checkers, and every numerical record was independently verified by the author via paired CPU/GPU parity and zero-CUDA NumPy cross-checks.

*Affiliation Disclaimer:* This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, or Alphabet Inc. Any references to Gemini or Google products denote third-party tools used or evaluated; all trademarks belong to their respective owners.

## Licensing

- **Data, generator matrices, periodic codebooks, tables, and proof witnesses** (`data/`, `lean/`, `multishell_deeb/results/`, `nr16_bw16_proof/results/`, `SHA256SUMS.txt`): **CC0 1.0 Universal (Public Domain)** — see [`LICENSE-DATA-CC0`](LICENSE-DATA-CC0).
- **Original software, CPU verifier, CUDA/C++ kernels, and tests** (`verify_quantizers.py`, `python/`, `cuda/`, `tests/`, `nr16_bw16_proof/*.py`, `nr16_bw16_proof/*.cpp`, `multishell_deeb/checks/build_certificates.py`, `multishell_deeb/checks/check_facet_arb.py`, `multishell_deeb/checks/enumerate_shells.c`): **MIT License** — see [`LICENSE`](LICENSE).
- **Vendored `6/clank-lab` Lean and checker files** (`multishell_deeb/` upstream components): **Apache License 2.0** — see [`multishell_deeb/LICENSE_CLANK_LAB`](multishell_deeb/LICENSE_CLANK_LAB).
- **Preprint manuscript** (`paper/`): **Creative Commons Attribution 4.0 International (CC-BY-4.0)** — see [`LICENSE-DOCS-CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0).
