# Unbiased FP64 Monte Carlo Numerical Frontier (`n = 7, 9..23`)

Companion numerical frontier catalog offloaded from [`../README.md`](../README.md).

> **Strict Epistemic Boundary (FP64 Monte Carlo Only):** Every absolute normalized second moment $`\hat{G}`$ on this page is an **unbiased IEEE-754 FP64 Monte Carlo estimate** via exact unbounded Schnorr–Euchner sphere decoding (NOT a closed-form analytic Voronoi polytope integral), cross-checked via paired CPU/GPU parity, zero-CUDA brute-force NumPy verification (`NR16`), and Unimodular-Torus Paired Common Random Numbers (CRN). Global optimality remains open in $`n \ge 5`$. For **Zero-Monte-Carlo mathematical proofs** (Multi-Shell Deeb, $`G(\mathrm{NR}_{16}) < G(BW_{16})`$, and pure-Lean $`G(D_7^+) < G(E_7^{\ast})`$), see [`PROOFS.md`](PROOFS.md).

---

## Pillar 1: Single-Lattice Frontier (`n = 17..23`, FP64 Monte Carlo + Paired-CRN)

| $`n`$ | Canonical Lattice | Samples ($`N`$) | $`\hat{G}`$ (FP64 Babai-CV) | $`\pm 2\sigma`$ | Paired-CRN $`\Delta G`$ vs. Rigid | 2025–2026 SOTA | CS85 LB | Gap Closed | Local Optimality Status |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---|
| 17 | **Parametric $`\Lambda_{17}^{\ast}(s^{\ast}=1.08691)`$** (`1+16`) | 268,435,456 | **`0.06811969`** | `1.02e-6` | **`-1.846e-5 ± 1.86e-7`** (`+198.9σ`, `67.1M`) | `0.0682308` (Zhang '25) | `0.0672706` | `11.6%` | Matches E. Agrell (`z = -0.88`); beaten by `NR17` (Track 1B) |
| 18 | **Parametric $`\Lambda_{18}^{\ast}(s^{\ast}=1.03420)`$** (`2+16`) | 67,108,864 | **`0.06785880`** | `1.96e-6` | **`-4.308e-6 ± 1.45e-7`** (`+59.3σ`, `33.6M`) | `0.06800` (Zhang '25) | `0.0669787` | `13.8%` | Best non-Leech `BW16xZ2*` `+22.3σ` worse |
| 19 | **Parametric $`\Lambda_{19}^{\ast}(s^{\ast}=1.01870)`$** (`3+16`) | 67,108,864 | **`0.06759004`** | `1.87e-6` | **`-1.240e-6 ± 9.30e-8`** (`+26.7σ`, `33.6M`) | `0.06784419` (Zhang '25) | `0.0667085` | `22.4%` | Best non-Leech `NS_dim19*` `+37.4σ` worse |
| 20 | **Rigid $`\Lambda_{20}^{\ast}`$** ($`D_4^{\perp}`$ dual, $`\mathrm{Aut}`$ irred.) | 33,554,432 | **`0.06725068`** | `2.52e-6` | Stationary ($`C = G I_{20}`$) | `0.06769` (Kudryashov '10) | `0.0664575` | `35.6%` | $`\mathrm{Aut}`$-irreps `160 + 45 + 4`, PD `min z = 7.75σ` |
| 21 | **Rigid $`\Lambda_{21}^{\ast}`$** ($`A_3^{\perp}`$ dual, $`\mathrm{Aut}`$ irred.) | 16,777,216 | **`0.06695780`** | `3.41e-6` | Stationary ($`C = G I_{21}`$) | `0.067770876` (Zhang '25) | `0.0662236` | `52.5%` | $`\mathrm{Aut}`$-irreps `210 + 20`, PD `min z = 5.65σ` |
| 22 | **Rigid $`\Lambda_{22}^{\ast}`$** ($`A_2^{\perp}`$ dual, $`\mathrm{Aut}`$ irred.) | 16,777,216 | **`0.06659928`** | `3.23e-6` | Stationary ($`C = G I_{22}`$) | `0.067177728` (Zhang '25) | `0.0660050` | `49.3%` | **PROVED strict local min (Zero-MC, Track 1A)** |
| 23 | **Rigid $`\Lambda_{23}^{\ast}`$** ($`A_1^{\perp}`$ dual, $`\mathrm{Aut}`$ irred.) | 16,777,216 | **`0.06622712`** | `3.05e-6` | Stationary ($`C = G I_{23}`$) | `0.06912` (Lyu '22; primal $`\Lambda_{23}`$ `0.0662705`) | `0.0658002` | `87.1%` | **PROVED strict local min (Zero-MC, Track 1A)** |

*(CS85 LB denotes the Conway–Sloane 1985 conjectured simplex lower bound tabulated in Agrell & Allen 2023, Table I; Zador's unconditional sphere lower bound runs from `0.0662743` at $`n = 17`$ to `0.0649244` at $`n = 23`$.)*

### `v1.2.0` Precision, Curvature, & Non-Leech Audits (`../data/`)

- **268.4M-Sample $`n = 17`$ Certification & Independent Confirmation (`data/n17_268m_and_frontier_audit.json`):** Eight independent `33.55M` Babai-CV chunks ($`\chi^2/\mathrm{dof} = 0.593`$) give $`\hat{G} = 0.06811969 \pm 5.10 \times 10^{-7}`$ ($`2\sigma = 1.02 \times 10^{-6}`$), agreeing closely with Erik Agrell's independent CPU-cluster evaluations of the same $`1 + 16`$ $`BW_{16}`$-projected family (`s = 1.080`: `0.068120137 ± 2.4e-8`, `s = 1.085`: `0.068120078 ± 2.4e-8`, `s = 1.090`: `0.068120134 ± 2.4e-8`, private communication, Dec. 2026). Subsequent zero-tree-search exact-$`G(BW_{16})`$ Rao-Blackwell GPU verification (`6.44B` total samples across two independent seeds) yields `G(1.085) = 0.068120060 ± 1.70e-8` (`z = -0.61` vs. Agrell), `s*_17 = 1.085051 ± 0.000007`, and `G(Lambda_18*(s*_18)) = 0.067858020 ± 8.17e-8` at `s*_18 = 1.034310 ± 0.000026` (`4.29B` stratified 18D evals).
- **Re-Centered Paired-CRN $`s^{\ast}`$ Precision Brackets (`data/s_star_precision_bracket_n17_19.json`):** Weighted-least-squares quadratic fits across symmetric step brackets (VRF up to `196,824x`, $`\chi^2/\mathrm{dof} \in [0.32, 0.95]`$) pin the continuous bowl minima to $`s^{\ast}_{17} = 1.08512 \pm 0.00042\ (2\sigma)`$, $`s^{\ast}_{18} = 1.03393 \pm 0.00040\ (2\sigma)`$, and $`s^{\ast}_{19} = 1.01798 \pm 0.00068\ (2\sigma)`$, confirming that the canonical archived matrices sit within $`\lvert\Delta G\rvert \le 7.4 \times 10^{-9}`$ of the exact curve bottoms (two orders of magnitude below $`\sigma`$). Direct `33.55M` Paired-CRN at $`n = 17`$ resolves $`G(1.09) - G(1.08691) = +5.02 \times 10^{-8} \pm 4.74 \times 10^{-9}`$ (`10.6σ`).
- **Non-Leech Runner-Up Audit (`n = 18..20`):** Screened non-Leech $`BW_{16}`$-glued products and Nebe–Sloane duals remain strictly worse: `BW16xZ2_n2=0_n3=3*` in $`n = 18`$ (`0.06790754`, `+22.3σ`), `NS_dim19kis9480min4det160*` in $`n = 19`$ (`0.06766863`, `+37.4σ`), and `BW16xD4_idx16_n2=3_n3=12*` in $`n = 20`$ (`0.06727446`, `+8.4σ`).
- **$`\mathrm{Aut}(\Lambda_{n}^{\ast})`$-Irrep Riemannian Hessian Curvature Audit (`data/aut_irrep_curvature_n20_23.json`):** Exact shell fourth-moment decomposition partitions $`\mathrm{Sym}_0^2(\mathbb{R}^n)`$ into `160 + 45 + 4` ($`n = 20`$, commutant 4), `210 + 20` ($`n = 21`$, commutant 3), `252` ($`n = 22`$, commutant 2), and `275` ($`n = 23`$, commutant 2). Paired-CRN probes ($`\varepsilon \in \{0.03, 0.05\}`$) certify strictly positive curvature on **every** irrep block (`0` alerts; $`H \in [0.000943, 0.001676]`$, $`\min z \in [5.65\sigma, 7.75\sigma]`$).
- **Steiner $`S(5,8,24)`$ / Schur's Lemma Dichotomy:** Exact enumeration of all `196,560` minimal vectors of $`\Lambda_{24}`$ (reproduced in `< 0.5 s` by `verify_quantizers.py`) proves the exact $`(n - 16) \oplus 16`$ eigenvalue split in $`n = 17, 18, 19`$ (`1032 vs 1272`, `1548 vs 1656`, `2192 vs 2256`) versus exact scalar 2-design isotropy in $`n = 20, 21, 22, 23`$ (`3480`, `5280`, `9072`, `16200`).

---

## Pillar 3 (Track 1B): Multi-Coset Periodic Non-Lattice Quantizers (`n = 7, 9..20`, FP64 Monte Carlo)

Using an exact FP64 GPU/CPU $`K`$-coset Schnorr–Euchner CVP engine (`cuda/periodic_cvp_kernels.cu`, `python/periodic_quantizer_core.py`, `python/periodic_zoo.py`), we evaluate periodic unions $`\mathcal{P} = \bigcup_{k=0}^{K-1}(\Lambda + t_k)`$ normalized to exact unit average covolume $`\det(L)/K = 1`$ (error $`\le 2.5 \times 10^{-15}`$) with algebraic non-lattice certification ($`\delta_{\mathrm{lat}} > 0.9999`$, $`d_{\min} > 1.279`$).

| $`n`$ | Single-Lattice SOTA ($`G_{\mathrm{SOTA}}`$) | Track 1B Non-Lattice Champion (`data/periodic/candidates/`) | $`K`$ | $`\hat{G} \pm 1\sigma`$ (`134M` / `33.6M` / `8.4M`) | $`\Delta G`$ vs. SOTA ($`z`$) | Status |
|---:|---|---|---:|---:|---:|---|
| 7 | $`E_7^{\ast}`$ (`0.0731160`) | `D7_plus_canonical` | 2 | `0.0727342 ± 1.54e-6` | `-0.0003818` (`-207.6σ`) | Beats (AE98) |
| 9 | $`\mathrm{AE}_9`$ (`0.0716226`) | `D9_plus_canonical` | 2 | `0.0711044 ± 1.24e-6` | `-0.0005182` (`-418.6σ`) | Beats (AE98) |
| 10 | $`D_{10}^{+}`$ (`0.0708138`) | **`D5xD5_P4s_opt`** *(Swapped-Glue; `P10c` fails `+91.8σ`)* | 4 | **`0.0705697 ± 2.27e-6`** | **`-0.0002441` (`-107.3σ`)** | **NEW** |
| 11 | $`A_{11}^{3}`$ (`0.0704263`) | **`D6xD5_P4s_opt`** *(Swapped-Glue; `P11a` fails `+116.5σ`)* | 4 | **`0.0703038 ± 2.13e-6`** | **`-0.0001225` (`-57.4σ`)** | **NEW** |
| 12 | Glued $`D_6 \times D_6`$ (`0.0700312`) | **`D3x4_mds423_sw1`** *($`\mathbb{F}_4`$-MDS; `P12a` fails `+100.2σ`)* | 16 | **`0.0698292 ± 1.98e-6`** | **`-0.0002020` (`-101.9σ`)** | **NEW** |
| 13 | Glued $`A_7 \times D_5 \times \mathbb{Z}`$ (`0.0696976`) | **`D4_D3x3_mds423_sw4`** *($`\mathbb{F}_4`$-MDS; `P13a` fails `+65.2σ`)* | 16 | **`0.0695099 ± 1.87e-6`** | **`-0.0001877` (`-100.5σ`)** | **NEW** |
| 14 | Glued $`K'_{10} \times D_4`$ (`0.0692618`) | **`NR14_ps128_d5_opt`** *(Punctured/Shortened NR)* | 8 | **`0.0690479 ± 1.75e-6`** | **`-0.0002139` (`-122.3σ`)** | **NEW** |
| 15 | $`\Lambda_{15}^{\ast}`$ (`0.0688717`) | **`NR15_short128_d6`** *(Shortened NR)* | 8 | **`0.0685678 ± 1.63e-6`** | **`-0.0003039` (`-186.4σ`)** | **NEW** |
| 16 | $`BW_{16}`$ (`0.068297622`, exact, IEEE JSAIT 2023) | **`NR16_256_d6`** *(Exact $`(2\mathbb{Z}^{16} + N_{16})/\sqrt{2}`$; `4.29B` FWHT: `0.06807980 ± 1.48e-7`)* | 8 | **`0.0680779 ± 1.52e-6`** | **`-0.0002197` (`-144.7σ`)** | **NEW** |
| 17 | $`\Lambda_{17}^{\ast}(s^{\ast})`$ (`0.0681197`) | **`NR17_2L_h110`** *(2-layer NR; `3L`: `0.0680911 ± 4.9e-7`, `4L_affine`: `0.0680903 ± 4.2e-7`, `8L`: `0.0680909 ± 2.9e-7`)* | 16 | **`0.0680924 ± 1.49e-6`** | **`-0.0000273` (`-17.4σ`)** | **NEW** |
| 18 | $`\Lambda_{18}^{\ast}(s^{\ast})`$ (`0.0678588`) | `D3x6_hex6_swAll` | 64 | `0.0679211 ± 2.84e-6` | `+0.0000623` (`+20.7σ`) | Lattice SOTA holds |
| 19 | $`\Lambda_{19}^{\ast}(s^{\ast})`$ (`0.0675900`) | `L18star_ABC_h072` | 3 | `0.0677579 ± 2.74e-6` | `+0.0001678` (`+58.0σ`) | Lattice SOTA holds |
| 20 | Rigid $`\Lambda_{20}^{\ast}`$ (`0.0672507`) | `L19star_ABC_h072` | 3 | `0.0674824 ± 2.61e-6` | `+0.0002317` (`+79.8σ`) | Lattice SOTA holds |

### Empirical Track 1B Cross-Checks & Stability Probes

- **Zero-CUDA, Zero-CVP Independent Verification of `NR16` vs. $`BW_{16}`$:** Because the Nordstrom–Robinson $`(16, 256, 6)`$ code $`N_{16}`$ has translation stabilizer $`\mathrm{RM}(1,4)`$ of order 32, $`(2\mathbb{Z}^{16} + N_{16})/\sqrt{2}`$ compresses **identically** from $`K = 256`$ over $`2\mathbb{Z}^{16}`$ to $`K = 8`$ over $`L_{\mathrm{RM}(1,4)}`$ (verified point-by-point to `< 1e-12` in `verify_quantizers.py` and `pytest`). A brute-force pure-NumPy torus Monte Carlo over all 256 codewords (`120,000` samples, zero CUDA, zero CVP) gives `0.0680712 ± 2.54e-5` (`-0.26σ` vs. GPU, `-8.9σ` below $`BW_{16}`$).
- **Local Periodic Stability Fails to Imply Global Lattice Optimality:** Probing 32 random sublattice coset-buckling directions at $`K \in \{2, 3\}`$ across $`n = 16..20`$ via Paired-CRN (`median VRF = 99x–200x`) finds **`0/32`** unstable directions ($`z < -2`$) everywhere. Thus $`BW_{16}`$ is formally locally optimal among lattices (Deeb / Graham 2026) and empirically locally stable against continuous periodic buckling, yet is rigorously beaten globally by the disconnected nonlinear codebook `NR16`.
- **Global Periodic Landscape (`n = 5..17`):** Combined with Ahrend & Dutour Sikirić's (`arXiv:2609.30513v2`, Nov. 2026) stretched $`D_d^+(g;\alpha)`$ periodic non-lattices beating $`D_5^{\ast}`$ in 5D (`0.0756111285 < 0.07562544`) and $`E_6^{\ast}`$ in 6D (`0.0742370363 < 0.07424372`), plus Agrell–Eriksson in 7D/9D and our Track 1B champions in 10D–17D, periodic non-lattices now beat the best-known lattices in **12 of the 13 dimensions $`n = 5..17`$** (every dimension except $`E_8`$ in 8D).
