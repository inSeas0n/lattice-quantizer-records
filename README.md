<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="Lattice Quantizer Records (n = 17..23, v1.0.1: Parametric Lambda_17*(s*) and Rigid Lambda_18*..Lambda_23*)" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<p align="center">
  <a href="https://github.com/inSeas0n/lattice-quantizer-records/releases/tag/v1.0.1"><img src="https://img.shields.io/github/v/release/inSeas0n/lattice-quantizer-records?style=flat-square&color=e5a000&label=Release" alt="Release v1.0.1"></a>
  <a href="https://doi.org/10.5281/zenodo.25025976"><img src="https://img.shields.io/badge/v1.0.1_DOI-10.5281%2Fzenodo.25025976-e5a000?style=flat-square" alt="v1.0.1 DOI"></a>
  <a href="https://doi.org/10.5281/zenodo.25025975"><img src="https://img.shields.io/badge/Concept_DOI-10.5281%2Fzenodo.25025975-5c6370?style=flat-square" alt="Concept DOI"></a>
  <a href="https://github.com/inSeas0n/lattice-quantizer-records/actions/workflows/verify.yml"><img src="https://img.shields.io/github/actions/workflow/status/inSeas0n/lattice-quantizer-records/verify.yml?branch=main&style=flat-square&label=CI" alt="Verify Lattice Quantizer Records"></a>
  <a href="LICENSE-DATA-CC0"><img src="https://img.shields.io/badge/Matrices_%26_Data-CC0--1.0-30b89b?style=flat-square" alt="Data License: CC0-1.0"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/Code-MIT-3085ff?style=flat-square" alt="Code License: MIT"></a>
  <a href="https://orcid.org/0009-0007-1081-324X"><img src="https://img.shields.io/badge/ORCID-0009--0007--1081--324X-a6ce39?style=flat-square&logo=orcid&logoColor=white" alt="ORCID"></a>
  <a href="https://jordanendres.com/records#lattice-quantizers"><img src="https://img.shields.io/badge/Interactive_Showcase-jordanendres.com-7472fe?style=flat-square" alt="Interactive Showcase"></a>
</p>

# Lattice Quantizer Records (`n = 17..23`, `v1.0.1`)

**Version `v1.0.1` DOI:** [`10.5281/zenodo.25025976`](https://doi.org/10.5281/zenodo.25025976) *(Concept: [`10.5281/zenodo.25025975`](https://doi.org/10.5281/zenodo.25025975))* · **Showcase:** [jordanendres.com/records#lattice-quantizers](https://jordanendres.com/records#lattice-quantizers)

> **Improved lattice vector quantizers in dimensions 17 through 23: Parametric $\Lambda_{17}^{\ast}(s^{\ast} = 1.067834931)$ and exact algebraic dual laminated Leech cross-sections $\Lambda_{18}^{\ast} \dots \Lambda_{23}^{\ast}$, with standalone exact FP64 CPU/GPU Schnorr–Euchner verification.**

This archival repository provides unit-covolume lower-triangular row-generator matrices (`.npy`, `.csv`, and `.txt` under **CC0-1.0**), one single reconciled high-sample FP64 Monte Carlo evaluation table (`data/canonical_records_n17_23.json`), a standalone NumPy/Python CPU exact Schnorr–Euchner verifier (`verify_quantizers.py`), and the optional CUDA FP64 sphere-decoder kernel (`cuda/lattice_cvp_kernels.cu`).

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/nsm-frontier-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/nsm-frontier-light.svg">
    <img alt="Normalized second moment frontier across n=17..23 and parametric Lambda_17*(s) sweep with reconciled 33.55M canonical marker" src="assets/nsm-frontier-light.svg" width="100%">
  </picture>
</p>

## Canonical Results (`n = 17..23`, Reconciled FP64 Monte Carlo)

> **Methodology & Epistemic Scope Note:** Unlike exact analytic Voronoi polytope integrals known for $n \le 16$ (Agrell, Pook-Kolb, & Allen, IEEE TIT 2025), all normalized second moment (NSM) values $\hat{G}$ below are **unbiased FP64 Monte Carlo estimates** obtained from $8.39\text{M}$ to $33.55\text{M}$ exact unbounded Schnorr–Euchner closest-vector solves per dimension on unit-covolume lower-triangular bases (`covolume = 1 ± 1.11e-15`). Both $\pm 1\sigma$ and $\pm 2\sigma$ standard errors are reported explicitly. Every canonical matrix passes bit-exact paired CPU vs. GPU CVP parity (`|G_gpu - G_cpu| <= 2.78e-17`, identical exact visited tree node counts, and `blockDim.x = 1 < n` stride-loop guard verification).

| $n$ | Canonical Lattice | Samples ($N$) | $\hat{G}$ (FP64 MC) | $\pm 1\sigma$ | $\pm 2\sigma$ | 2022–2023 Baseline | 2025–2026 SOTA | $\Delta$ vs. 2025–2026 SOTA | Gram $\kappa(G)$ |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 17 | **Parametric $\Lambda_{17}^{\ast}(s^{\ast}=1.067834931)$** | 33,554,432 | **`0.06811925`** | `1.49e-6` | `2.98e-6` | `0.06910` (Agrell–Allen '23) | `0.0682308` (Zhang '25) | **`-1.12e-4`** | `444.9` |
| 18 | **Rigid $\Lambda_{18}^{\ast}$** ($E_6^\perp$ dual) | 16,777,216 | **`0.06786361`** | `2.00e-6` | `4.01e-6` | `0.06866` (Lyu–Ling '22) | `0.06800` (Zhang '25) | **`-1.36e-4`** | `742.5` |
| 19 | **Rigid $\Lambda_{19}^{\ast}$** ($D_5^\perp$ dual) | 16,777,216 | **`0.06758838`** | `1.91e-6` | `3.81e-6` | `0.06936` (Lyu–Ling '22) | `0.06784419` (Zhang '25) | **`-2.56e-4`** | `570.5` |
| 20 | **Rigid $\Lambda_{20}^{\ast}$** ($D_4^\perp$ dual) | 16,777,216 | **`0.06725367`** | `1.81e-6` | `3.61e-6` | `0.06769` (Kudryashov '10) | `0.06769` (Zhang '25: `0.067881`) | **`-4.36e-4`** | `444.4` |
| 21 | **Rigid $\Lambda_{21}^{\ast}$** ($A_3^\perp$ dual) | 8,388,608 | **`0.06696324`** | `2.43e-6` | `4.86e-6` | `0.06836` (Lyu–Ling '22) | `0.067770876` (Zhang '25) | **`-8.08e-4`** | `3,287.1` |
| 22 | **Rigid $\Lambda_{22}^{\ast}$** ($A_2^\perp$ dual) | 8,388,608 | **`0.06660003`** | `2.30e-6` | `4.59e-6` | `0.06853` (Lyu–Ling '22) | `0.067177728` (Zhang '25) | **`-5.78e-4`** | `1,152.0` |
| 23 | **Rigid $\Lambda_{23}^{\ast}$** ($A_1^\perp$ dual) | 8,388,608 | **`0.06622678`** | `2.17e-6` | `4.33e-6` | `0.06912` (Lyu–Ling '22) | `0.06912` (Graham '26 primal $\overline{G}=0.068292$) | **`-2.89e-3`** | `3,363.4` |

### Key Structural Findings & Calibration Checks

1. **Exact $E_8$ Calibration:** `4,194,304` GPU samples yield $\hat{G}(E_8) = 0.071684011 \pm 7.69 \times 10^{-6}$ ($1\sigma$; $\pm 1.54 \times 10^{-5}$ at $2\sigma$) vs. exact analytic $929/12960 = 0.071682099$ ($z = +0.25$).
2. **Exact Leech $\Lambda_{24}$ & SPLAG Table 6.1 Authenticity:** Primal cross-sections $\Lambda_n = \Lambda_{24} \cap (\sqrt{2} R_{24-n})^\perp$ along the Bourbaki root chain $A_1 \subset A_2 \subset A_3 \subset D_4 \subset D_5 \subset E_6 \subset E_7 \subset E_8$ embedded on a Golay octad reproduce Conway–Sloane SPLAG Table 6.1 Gram determinants identically: `16: 256, 17: 256, 18: 192, 19: 128, 20: 64, 21: 32, 22: 12, 23: 4`.
3. **Parametric $\Lambda_{17}^{\ast}(s^{\ast} = 1.067834931)$ Beats Rigid $\Lambda_{17}^{\ast}$ by $+8.38\sigma$:** Rigid $\Lambda_{17}^{\ast}$ has one distinguished anisotropic covariance eigenvector (`0.06417` vs. 16 clustered hyperplane eigenvalues `~0.0684`, see `data/parametric_n17_sweep.json`). Applying the unit-determinant stretch $T(s) = s^{-1/17}(I + (s-1) v v^\top)$ at $s^{\ast} = 1.067834931$ lowers $\hat{G}$ from `0.06813689 ± 1.49e-6` (rigid, 33.55M samples) to `0.06811925 ± 1.49e-6` (33.55M samples), a gain of `-1.76e-5` ($+8.38\sigma$).
4. **Exact Algebraic Rigid $\Lambda_{18}^{\ast} \dots \Lambda_{23}^{\ast}$:** For $n \in \{18, \dots, 23\}$, our audit confirmed that unconstrained numerical Zamir–Feder MM perturbations offered zero proven gain over the exact algebraic dual laminated lattices (and degraded $n=20$ by $-3.05\sigma$ under finite-batch noise); accordingly, the canonical archive publishes exact algebraic **Rigid $\Lambda_{18}^{\ast} \dots \Lambda_{23}^{\ast}$** exclusively.
5. **Dual $\Lambda_{23}^{\ast}$ vs. Primal $\Lambda_{23}$ (`+13.00σ`):** Following Peter Graham's December 2026 local-optimality proof for primal $\Lambda_{23}$ (`doi:10.5281/zenodo.24989652`, rigorous interval upper bound $\overline{G}(\Lambda_{23}) = 0.068292$), our paired 8.39M-sample evaluation confirms primal $\hat{G}(\Lambda_{23}) = 0.06626703 \pm 2.21\times 10^{-6}$ while dual **$\Lambda_{23}^{\ast}$** achieves **`0.06622678 ± 2.17e-6`**, strictly lower by `-4.03e-5` (`+13.00σ`).

## Literature References

- E. Agrell and B. Allen, *"On the best lattice quantizers,"* IEEE Trans. Inf. Theory, vol. 69, no. 12, pp. 7650–7658, 2023 (`arXiv:2202.09605`).
- S. Lyu, Z. Wang, C. Ling, and H. Chen, *"Better lattice quantizers constructed from complex integers,"* IEEE Trans. Commun., vol. 70, no. 12, pp. 7932–7940, 2022 (`arXiv:2204.01105`).
- Y. Zhang, Z. Cao, J. Li, and Y. Yu, *"Gradient based method for the fusion of lattice quantizers,"* Feb. 2025 (`arXiv:2502.06887`).
- E. Agrell, D. Pook-Kolb, and B. Allen, *"Optimization and identification of lattice quantizers,"* IEEE Trans. Inf. Theory, Aug. 2025 (`arXiv:2401.01799`).
- P. Graham, *"Local optimality of the laminated lattice $`\Lambda_{23}`$,"* Dec. 2026 (`doi:10.5281/zenodo.24989652`).
- J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups* (SPLAG), 3rd ed., Springer, 1999.

## Quick Verification (CPU-Only, Zero GPU Required)

```bash
# 1. Run standalone CPU exact Schnorr-Euchner verifier + SHA-256 check
python verify_quantizers.py --samples 64 --check-sha256

# 2. Run pytest & ruff checks
uv sync
uv run ruff check verify_quantizers.py python/ tests/
uv run pytest tests/ -q
```

### Matrix Format Convention

Each file in `data/matrices/` stores a lower-triangular $n \times n$ **row-generator matrix** $L$ ($\Lambda = \{u L : u \in \mathbb{Z}^n\}$) normalized to exact unit covolume $\prod_{i=0}^{n-1} L_{i,i} = 1$, with positive diagonal entries and size-reduced off-diagonals $|L_{i,j}| \le \frac{1}{2} L_{j,j}$. Every lattice is provided identically in binary NumPy (`.npy`), comma-separated float64 (`.csv`), and human-readable scientific notation (`.txt`).

## Repository Layout

- `data/matrices/` — Canonical generator matrices `lambda17_star_parametric.{npy,csv,txt}` and `lambda{18..23}_star_rigid.{npy,csv,txt}` (`CC0-1.0`).
- `data/canonical_records_n17_23.json` — Single reconciled high-sample FP64 Monte Carlo & paired CPU/GPU parity record (`CC0-1.0`).
- `data/parametric_n17_sweep.json` — 10-point 16.78M-sample sweep and 33.55M-sample proof for Parametric $\Lambda_{17}^{\ast}(s^{\ast})$ (`CC0-1.0`).
- `verify_quantizers.py` — Standalone NumPy/Python CPU exact Schnorr–Euchner verifier (`MIT`).
- `python/lattice_core.py` — Exact Leech $\Lambda_{24}$ / laminated cross-section constructors, Dual-LLL reduction, and CPU/GPU CVP engine (`MIT`).
- `python/reconcile_canonical_sweep.py` — Reproducible GPU+CPU certification runner (`MIT`).
- `cuda/lattice_cvp_kernels.cu`, `cuda/lattice_cvp_sm89.cpp` — Optional CUDA FP64 Schnorr–Euchner sphere decoder with stride-loop shared-memory guards (`MIT`).
- `SHA256SUMS.txt` — LF-normalized SHA-256 manifest of all archival matrices, tables, and scripts (`CC0-1.0`).

## Author & AI Disclosure

**Jordan D. Endres** — Independent Researcher ([https://jordanendres.com](https://jordanendres.com), [jdendres93@gmail.com](mailto:jdendres93@gmail.com)).

*AI Assistance Disclosure:* This work made use of **Gemini 4 Neon xHigh** AI assistance for CUDA/Python tooling, literature audit automation, and packaging. All mathematical constructions, exact Leech cross-section invariants, paired CPU/GPU Schnorr–Euchner verification runs, and reported empirical results were independently verified by the author.

## Licensing

- **Data, generator matrices, and tables** (`data/`, `SHA256SUMS.txt`): **CC0 1.0 Universal (Public Domain)** — see [LICENSE-DATA-CC0](LICENSE-DATA-CC0).
- **Software, verifier, and CUDA kernels** (`verify_quantizers.py`, `python/`, `cuda/`, `tests/`): **MIT License** — see [LICENSE](LICENSE).
