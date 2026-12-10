<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="Lattice Quantizer Records (n = 17..23, v1.1.0: Steiner S(5,8,24) Parametric Lambda_17*..Lambda_19* and Rigid Lambda_20*..Lambda_23*)" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<p align="center">
  <a href="https://github.com/inSeas0n/lattice-quantizer-records/releases/tag/v1.1.0"><img src="https://img.shields.io/github/v/release/inSeas0n/lattice-quantizer-records?style=flat-square&color=e5a000&label=Release" alt="Release v1.1.0"></a>
  <a href="https://doi.org/10.5281/zenodo.25057862"><img src="https://img.shields.io/badge/v1.1.0_DOI-10.5281%2Fzenodo.25057862-e5a000?style=flat-square" alt="v1.1.0 DOI"></a>
  <a href="https://doi.org/10.5281/zenodo.25025975"><img src="https://img.shields.io/badge/Concept_DOI-10.5281%2Fzenodo.25025975-5c6370?style=flat-square" alt="Concept DOI"></a>
  <a href="https://github.com/inSeas0n/lattice-quantizer-records/actions/workflows/verify.yml"><img src="https://img.shields.io/github/actions/workflow/status/inSeas0n/lattice-quantizer-records/verify.yml?branch=main&style=flat-square&label=CI" alt="Verify Lattice Quantizer Records"></a>
  <a href="LICENSE-DATA-CC0"><img src="https://img.shields.io/badge/Matrices_%26_Data-CC0--1.0-30b89b?style=flat-square" alt="Data License: CC0-1.0"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/Code-MIT-3085ff?style=flat-square" alt="Code License: MIT"></a>
  <a href="https://orcid.org/0009-0007-1081-324X"><img src="https://img.shields.io/badge/ORCID-0009--0007--1081--324X-a6ce39?style=flat-square&logo=orcid&logoColor=white" alt="ORCID"></a>
  <a href="https://jordanendres.com/records#lattice-quantizers"><img src="https://img.shields.io/badge/Interactive_Showcase-jordanendres.com-7472fe?style=flat-square" alt="Interactive Showcase"></a>
</p>

# Lattice Quantizer Records (`n = 17..23`, `v1.1.0`)

**Version `v1.1.0` DOI:** [`10.5281/zenodo.25057862`](https://doi.org/10.5281/zenodo.25057862) *(Concept: [`10.5281/zenodo.25025975`](https://doi.org/10.5281/zenodo.25025975); prior `v1.0.1`: [`10.5281/zenodo.25025976`](https://doi.org/10.5281/zenodo.25025976))* · **Showcase:** [jordanendres.com/records#lattice-quantizers](https://jordanendres.com/records#lattice-quantizers)

> **Improved lattice vector quantizers in dimensions 17 through 23 via the Steiner $S(5,8,24)$ / Schur's Lemma anisotropy dichotomy: exact algebraic 1-parameter octad-stretched families $\Lambda_{17}^{\ast}(s^{\ast}=1.08691)$, $\Lambda_{18}^{\ast}(s^{\ast}=1.03420)$, and $\Lambda_{19}^{\ast}(s^{\ast}=1.01870)$ (each projecting orthogonally onto Barnes–Wall $BW_{16}$) and exact algebraic rigid dual laminated Leech cross-sections $\Lambda_{20}^{\ast} \dots \Lambda_{23}^{\ast}$, backed by 16.78M–67.11M FP64 Babai control-variate samples, 33.55M Unimodular-Torus Paired-CRN certifications, standalone CPU verification, and pure `Init`-only Lean 4.36.0 formal certificates.**

This archival repository provides 100% algebraically reconstructible unit-covolume lower-triangular row-generator matrices (`.npy`, `.csv`, and `.txt` under **CC0-1.0**), reconciled high-sample FP64 Monte Carlo and Paired-CRN tables (`data/canonical_records_n17_23.json`, `data/steiner_parametric_n17_20.json`), a standalone NumPy/Python CPU verifier (`verify_quantizers.py`), optional CUDA FP64 sphere-decoding / Paired-CRN / Babai-CV kernels (`cuda/lattice_cvp_kernels.cu`), and pure `Init`-only Lean 4.36.0 formal certificates (`lean/LatticeQuantizerCRN.lean`).

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/nsm-frontier-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/nsm-frontier-light.svg">
    <img alt="Normalized second moment frontier across n=17..23 and parametric Lambda_17*(s) Paired-CRN sweep with reconciled 67.11M canonical marker" src="assets/nsm-frontier-light.svg" width="100%">
  </picture>
</p>

## Canonical Results (`n = 17..23`, Reconciled `v1.1.0` FP64 Monte Carlo + Paired-CRN)

> **Methodology & Epistemic Scope Note:** Unlike exact analytic Voronoi polytope integrals known for $n \le 16$ (Agrell, Pook-Kolb, & Allen, IEEE TIT 2025), all absolute normalized second moment (NSM) values $\hat{G}$ below are **strictly unbiased FP64 Monte Carlo estimates** obtained from $16.78\text{M}$ to $67.11\text{M}$ exact unbounded Schnorr–Euchner closest-vector solves per dimension using split-half cross-fitted Babai nearest-plane control variates on unit-covolume lower-triangular bases (`covolume = 1 ± 1.89e-15`). Relative improvements $\Delta G$ over rigid $\Lambda_{n}^{\ast}$ ($n = 17, 18, 19$) and local stationarity at $n = 20$ are certified via exact **Unimodular-Torus Paired Common Random Numbers (CRN)** ($258\times$–$26{,}500\times$ variance reduction). Every canonical matrix passes bit-exact paired CPU vs. GPU CVP parity (`|G_gpu - G_cpu| <= 2.78e-17`, identical exact visited tree node counts, and `blockDim.x = 1 < n` stride-loop guard verification). Global optimality in $n = 17..23$ remains open.

| $n$ | Canonical Lattice | Samples ($N$) | $\hat{G}$ (FP64 Babai-CV) | $\pm 2\sigma$ | Paired-CRN $\Delta G$ vs. Rigid (`33.55M`) | 2022–2023 Baseline | 2025–2026 SOTA | $\Delta$ vs. 2025–2026 SOTA | Gram $\kappa(G)$ |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 17 | **Parametric $\Lambda_{17}^{\ast}(s^{\ast}=1.08691)$** (`1+16`) | 67,108,864 | **`0.06811925`** | `2.04e-6` | **`-1.844e-5 ± 2.62e-7`** (`+140.6σ`) | `0.06910` (Agrell–Allen '23) | `0.0682308` (Zhang '25) | **`-1.12e-4`** | `850.2` |
| 18 | **Parametric $\Lambda_{18}^{\ast}(s^{\ast}=1.03420)$** (`2+16`) | 67,108,864 | **`0.06785880`** | `1.96e-6` | **`-4.308e-6 ± 1.45e-7`** (`+59.3σ`) | `0.06866` (Lyu–Ling '22) | `0.06800` (Zhang '25) | **`-1.41e-4`** | `399.5` |
| 19 | **Parametric $\Lambda_{19}^{\ast}(s^{\ast}=1.01870)$** (`3+16`) | 67,108,864 | **`0.06759004`** | `1.87e-6` | **`-1.240e-6 ± 9.30e-8`** (`+26.7σ`) | `0.06936` (Lyu–Ling '22) | `0.06784419` (Zhang '25) | **`-2.54e-4`** | `1,108.6` |
| 20 | **Rigid $\Lambda_{20}^{\ast}$** ($D_4^\perp$ dual, $\mathrm{Aut}$ irred.) | 33,554,432 | **`0.06725068`** | `2.52e-6` | Stationary ($C = G I_{20}$, `a = +2.66e-3`) | `0.06769` (Kudryashov '10) | `0.06769` (Zhang '25: `0.067881`) | **`-4.39e-4`** | `545.7` |
| 21 | **Rigid $\Lambda_{21}^{\ast}$** ($A_3^\perp$ dual, $\mathrm{Aut}$ irred.) | 16,777,216 | **`0.06695780`** | `3.41e-6` | Stationary ($C = G I_{21}$) | `0.06836` (Lyu–Ling '22) | `0.067770876` (Zhang '25) | **`-8.13e-4`** | `1,654.9` |
| 22 | **Rigid $\Lambda_{22}^{\ast}$** ($A_2^\perp$ dual, $\mathrm{Aut}$ irred.) | 16,777,216 | **`0.06659928`** | `3.23e-6` | Stationary ($C = G I_{22}$) | `0.06853` (Lyu–Ling '22) | `0.067177728` (Zhang '25) | **`-5.78e-4`** | `1,214.6` |
| 23 | **Rigid $\Lambda_{23}^{\ast}$** ($A_1^\perp$ dual, $\mathrm{Aut}$ irred.) | 16,777,216 | **`0.06622712`** | `3.05e-6` | Stationary ($C = G I_{23}$) | `0.06912` (Lyu–Ling '22) | `0.06912` (Graham '26 primal $\overline{G}=0.068292$) | **`-2.89e-3`** | `1,305.5` |

## The Steiner $S(5,8,24)$ / Schur's Lemma Dichotomy ($n = 17..19$ vs. $n = 20..23$)

Along the canonical Bourbaki root chain $A_1 \subset A_2 \subset A_3 \subset D_4 \subset D_5 \subset E_6 \subset E_7 \subset E_8$ embedded as $\sqrt{2} R_{24-n} \subset \sqrt{2} E_8 \subset \Lambda_{24}$ on a Golay octad $\mathcal{O}$, every dual laminated lattice $\Lambda_{n}^{\ast} = \pi_{R_{24-n}^{\perp}}(\Lambda_{24})$ sits in the orthogonal splitting $\mathbb{R}^{n} = (\mathbb{R}^{\mathcal{O}} \cap R_{24-n}^{\perp}) \oplus W_{16} \cong \mathbb{R}^{n-16} \oplus \mathbb{R}^{16}$, where the orthogonal projection onto $W_{16} = (\sqrt{2} E_8)^{\perp}$ is Barnes–Wall $\Lambda_{16}^{\ast} \cong BW_{16}$ (up to scale).

Evaluating the exact minimal-vector second-moment matrix $M(\Lambda_n) = \sum_{v \in \mathrm{Min}(\Lambda_n)} v v^{\top}$ directly across all **196,560 minimal vectors of $\Lambda_{24}$** (reproduced in `< 0.5 s` by `verify_quantizers.py`) proves a sharp structural transition between $n = 19$ and $n = 20$:

| $n$ | Codim $k$ | Complement $R_k^{\perp} \cap E_8$ | Kissing $\tau(\Lambda_n)$ | $M(\Lambda_n)$ Eigenvalue on $\mathbb{R}^{n-16}$ | $M(\Lambda_n)$ Eigenvalue on $W_{16}$ | Quantizer Regime |
|---:|---:|---|---:|---:|---:|---|
| 17 | 7 ($E_7$) | $A_1$ (dim 1) | 5,346 | **1,032** (mult 1) | **1,272** (mult 16) | **Anisotropic** $\to$ 1-param $\Lambda_{17}^{\ast}(s^{\ast}=1.08691)$ (`+140.6σ` CRN) |
| 18 | 6 ($E_6$) | $A_2$ (dim 2) | 7,398 | **1,548** (mult 2) | **1,656** (mult 16) | **Anisotropic** $\to$ 1-param $\Lambda_{18}^{\ast}(s^{\ast}=1.03420)$ (`+59.3σ` CRN) |
| 19 | 5 ($D_5$) | $A_3$ (dim 3) | 10,668 | **2,192** (mult 3) | **2,256** (mult 16) | **Anisotropic** $\to$ 1-param $\Lambda_{19}^{\ast}(s^{\ast}=1.01870)$ (`+26.7σ` CRN) |
| 20 | 4 ($D_4$) | $D_4$ (tetrad sextet) | 17,400 | **3,480** (mult 20) | **3,480** (mult 20) | **$\mathrm{Aut}$ irreducible** $\implies C = G I_{20}$ (local min at $s = 1$) |
| 21 | 3 ($A_3$) | $D_5$ | 27,720 | **5,280** (mult 21) | **5,280** (mult 21) | **$\mathrm{Aut}$ irreducible** ($U_4(3)$) $\implies C = G I_{21}$ |
| 22 | 2 ($A_2$) | $E_6$ | 49,896 | **9,072** (mult 22) | **9,072** (mult 22) | **$\mathrm{Aut}$ irreducible** ($\mathrm{McL}$) $\implies C = G I_{22}$ |
| 23 | 1 ($A_1$) | $E_7$ | 93,150 | **16,200** (mult 23) | **16,200** (mult 23) | **$\mathrm{Aut}$ irreducible** ($\mathrm{Co}_2$) $\implies C = G I_{23}$ |

- **Parametric families in $n = 17, 18, 19$:** Because $M(\Lambda_n)$ is $\mathrm{Aut}(\Lambda_n)$-invariant with distinct eigenvalues on $\mathbb{R}^{n-16}$ vs. $W_{16}$, $\mathrm{Aut}(\Lambda_{n}^{\ast})$ preserves the exact orthogonal projector $P_{n-16}$ (reflecting uniqueness of the Golay octad for $k \ge 5$ in $S(5,8,24)$), while $W(A_1), W(A_2), W(A_3)$ act irreducibly on $\mathbb{R}^{n-16}$. Rigid $\Lambda_{17}^{\ast}$, $\Lambda_{18}^{\ast}$, and $\Lambda_{19}^{\ast}$ are therefore **provably non-stationary** for quantization; applying the exact unit-determinant deformation $T(s) = s^{-(n-16)/n}(I + (s - 1) P_{n-16})$ whitens the error covariance $C$ and strictly lowers $G$ in all three dimensions while preserving the exact $BW_{16}$ orthogonal projection.
- **Sharp cutoff at $n = 20..23$:** At $n = 20$, the four deleted coordinates form a tetrad lying in five octads (a sextet of $S(5,8,24)$); the 256 Golay sign-flips vanishing on the tetrad separate all 20 remaining coordinates pairwise while the tetrad stabilizer in $M_{24}$ permutes them transitively, forcing $\mathrm{Aut}(\Lambda_{20}^{\ast})$ to act irreducibly on $\mathbb{R}^{20}$ (and similarly $U_4(3), \mathrm{McL}, \mathrm{Co}_2$ for $n = 21, 22, 23$). By Schur's Lemma, $C(\Lambda_{n}^{\ast}) = G I_n$ identically for $n = 20..23$. An 8.39M-sample/point Paired-CRN sweep on $\Lambda_{20}^{\ast}(s)$ (`4+16`, $s \in [0.970, 1.030]$) confirms zero slope and strict positive curvature ($a = +2.66 \times 10^{-3}$, every off-1 perturbation strictly higher).

### Calibration, Dual vs. Primal, & Lean 4 Formal Scope

1. **Exact $E_8$ Calibration:** `4,194,304` GPU samples yield $\hat{G}(E_8) = 0.071684011 \pm 7.69 \times 10^{-6}$ ($1\sigma$) vs. exact analytic $929/12960 = 0.071682099$ ($z = +0.25$).
2. **Exact Leech $\Lambda_{24}$ & SPLAG Table 6.1 Authenticity:** Primal cross-sections reproduce Conway–Sloane SPLAG Table 6.1 Gram determinants identically: `16: 256, 17: 256, 18: 192, 19: 128, 20: 64, 21: 32, 22: 12, 23: 4`, and `verify_quantizers.py` deterministically reconstructs all three parametric lattices ($n = 17..19$) from pure algebra plus SNF/Gram invariants for rigid $n = 20..23$.
3. **Dual $\Lambda_{23}^{\ast}$ vs. Primal $\Lambda_{23}$ (`+16.14σ`):** Following Peter Graham's December 2026 local-optimality proof for primal $\Lambda_{23}$ (`doi:10.5281/zenodo.24989652`, rigorous interval upper bound $\overline{G}(\Lambda_{23}) = 0.068292$), our 16.78M-sample dual vs. 8.39M-sample primal evaluation confirms primal $\hat{G}(\Lambda_{23}) = 0.06627048 \pm 2.21\times 10^{-6}$ while dual **$\Lambda_{23}^{\ast}$** achieves **`0.06622712 ± 1.53e-6`**, strictly lower by `-4.34e-5` (`+16.14σ`).
4. **Pure `Init`-Only Lean 4.36.0 Estimator Certificates (`lean/`):** `lean/LatticeQuantizerCRN.lean` provides 11 `#print axioms`-audited theorems (zero `sorry`, zero `native_decide`, standard axioms only, paired with the negative soundness control `lean/LatticeQuantizerCRN_Neg.lean` that fails typechecking as required) proving the discrete integer core of our variance-reduction estimators: unimodular torus bijection mod $M$, exact 64-bit GPU wraparound commutation mod $2^{53}$, exact integer lattice shift coupling, paired-CRN sum unbiasedness, warm-start CVP soundness, Babai midpoint $1/12$ second-moment identity, optimal control-variate variance dominance, and Zamir–Feder traceless $\mathfrak{sl}(n)$ strict descent under anisotropy. *(Scope note: these Lean theorems certify the estimator and algebraic coupling identities; the reported NSM values themselves remain unbiased FP64 Monte Carlo estimates.)*

## Literature References

- E. Agrell and B. Allen, *"On the best lattice quantizers,"* IEEE Trans. Inf. Theory, vol. 69, no. 12, pp. 7650–7658, 2023 (`arXiv:2202.09605`).
- S. Lyu, Z. Wang, C. Ling, and H. Chen, *"Better lattice quantizers constructed from complex integers,"* IEEE Trans. Commun., vol. 70, no. 12, pp. 7932–7940, 2022 (`arXiv:2204.01105`).
- Y. Zhang, Z. Cao, J. Li, and Y. Yu, *"Gradient based method for the fusion of lattice quantizers,"* Feb. 2025 (`arXiv:2502.06887`).
- E. Agrell, D. Pook-Kolb, and B. Allen, *"Optimization and identification of lattice quantizers,"* IEEE Trans. Inf. Theory, Aug. 2025 (`arXiv:2401.01799`).
- P. Graham, *"Local optimality of the laminated lattice $`\Lambda_{23}`$,"* Dec. 2026 (`doi:10.5281/zenodo.24989652`).
- J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups* (SPLAG), 3rd ed., Springer, 1999.

## Quick Verification (CPU-Only, Zero GPU Required)

```bash
# 1. Run standalone CPU exact Schnorr-Euchner, Steiner 196,560-vector shell & SHA-256 verifier
python verify_quantizers.py --samples 64 --check-sha256

# 2. Run pytest & ruff checks
uv sync
uv run ruff check verify_quantizers.py python/ tests/
uv run pytest tests/ -q

# 3. (Optional) Verify pure Init-only Lean 4.36.0 estimator certificates
lean lean/LatticeQuantizerCRN.lean
```

### Matrix Format Convention

Each file in `data/matrices/` stores a lower-triangular $n \times n$ **row-generator matrix** $L$ ($\Lambda = \{u L : u \in \mathbb{Z}^n\}$) normalized to exact unit covolume $\prod_{i=0}^{n-1} L_{i,i} = 1$, with positive diagonal entries and size-reduced off-diagonals $|L_{i,j}| \le \frac{1}{2} L_{j,j}$. Every lattice is provided identically in binary NumPy (`.npy`), comma-separated float64 (`.csv`), and human-readable scientific notation (`.txt`).

## Repository Layout

- `data/matrices/` — Canonical generator matrices `lambda{17,18,19}_star_parametric.{npy,csv,txt}` and `lambda{20..23}_star_rigid.{npy,csv,txt}` (`CC0-1.0`).
- `data/canonical_records_n17_23.json` — Reconciled 16.78M–67.11M Babai-CV, 33.55M Paired-CRN, minimal-shell dichotomy, and paired CPU/GPU parity record (`CC0-1.0`).
- `data/steiner_parametric_n17_20.json` — Coarse/fine Paired-CRN sweeps for $n = 17, 18, 19$, $n = 20$ Schur stationarity sweep, and 196,560-vector shell verification (`CC0-1.0`).
- `data/parametric_n17_sweep.json` — 10-point 8.39M Paired-CRN sweep and 33.55M CRN proof for Parametric $\Lambda_{17}^{\ast}(s^{\ast})$ (`CC0-1.0`).
- `lean/LatticeQuantizerCRN.lean`, `lean/LatticeQuantizerCRN_Neg.lean` — Pure `Init`-only Lean 4.36.0 estimator certificates and negative soundness control (`CC0-1.0`).
- `verify_quantizers.py` — Standalone NumPy/Python CPU exact Schnorr–Euchner & Steiner algebraic verifier (`MIT`).
- `python/lattice_core.py` — Exact Leech $\Lambda_{24}$ / laminated cross-section / Steiner octad projector constructors, Dual-LLL with exact `GL(n, Z)` inverse tracking, and CPU/GPU CVP engine (`MIT`).
- `python/reconcile_canonical_sweep.py` — Reproducible GPU+CPU `v1.1.0` certification runner (`MIT`).
- `cuda/lattice_cvp_kernels.cu`, `cuda/lattice_cvp_sm89.cpp` — Optional CUDA FP64 Schnorr–Euchner, Paired-CRN, and Babai-CV kernels with stride-loop shared-memory guards (`MIT`).
- `SHA256SUMS.txt` — LF-normalized SHA-256 manifest of all archival matrices, tables, proofs, and scripts (`CC0-1.0`).

## Author & AI Disclosure

**Jordan D. Endres** — Independent Researcher ([https://jordanendres.com](https://jordanendres.com), [jdendres93@gmail.com](mailto:jdendres93@gmail.com)).

*AI Assistance Disclosure:* This work made use of **Gemini 4 Neon xHigh** AI assistance for CUDA/Python tooling, Lean 4 certificate scaffolding, literature audit automation, and packaging. All mathematical constructions, exact Leech cross-section and minimal-shell invariants, paired CPU/GPU Schnorr–Euchner verification runs, and reported empirical results were independently verified by the author.

## Licensing

- **Data, generator matrices, tables, and proof witnesses** (`data/`, `lean/`, `SHA256SUMS.txt`): **CC0 1.0 Universal (Public Domain)** — see [LICENSE-DATA-CC0](LICENSE-DATA-CC0).
- **Software, verifier, and CUDA kernels** (`verify_quantizers.py`, `python/`, `cuda/`, `tests/`): **MIT License** — see [LICENSE](LICENSE).
