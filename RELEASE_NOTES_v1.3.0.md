# Release Notes — `v1.3.0` (December 23, 2026)

Unified feature and certification release superseding the untagged `v1.2.2` erratum commit (`3325054`), while keeping all `n = 17..23` archived generator matrices (`data/matrices/*`) and all zero-MC Lean 4.36.0 / Palomar proof modules (`multishell_deeb/lean/`, `lean/`, `comparator.json`) bit-identical.

## Highlights

1. **32D Construction-C Dual-Track Discovery (`SE <= 1.44e-6`, `50.33M` pooled $`BW_{32}`$ samples):**
   - Built register-resident warp-shuffle 64-state $`\mathrm{RM}(3,5)`$ exact Viterbi DP CUDA kernels (`constC_32d_viterbi_fp64`, `constC_32d_eval_points_fp64`, max GPU/CPU error `1.776e-15`, zero-drift self-CRN `0.0`).
   - Verified $`BW_{32} = \frac{1}{2}(4\mathbb{Z}^{32} + 2\mathrm{RM}(3,5) + \mathrm{RM}(1,5))`$ is even unimodular (`det = 1`, exact kissing `146,880`) with $`G(BW_{32}) = 0.0655519 \pm 1.01 \times 10^{-6}`$ (`50.33M` pts, above Torquato's 2010 generic 32D upper bound `0.065452387`).
   - Proved the **32D Schur $`d_H = 12`$ Ceiling Theorem** exhaustively over all `1,023` quadratic cosets in $`\mathrm{RM}(2,5)/\mathrm{RM}(1,5)`$: no $`K \ge 4`$ Schur-closed linear lattice keeps $`d_H = 12`$, making the index-2 overlattice `BW32_idx2_d12` (`0.0655205 ± 1.44e-6`, **`+25.81σ`** below $`BW_{32}`$) unique up to isometry.
   - Dropping lattice closure unlocks strict periodic non-lattices smashing BOTH $`BW_{32}`$ and Torquato's 2010 generic 32D upper bound (`0.065452387`):
     - **`BCH32_K32`** (`BCH(32,11,12)`, `K = 32`, `0/465` Schur pairs): **`0.0653361 ± 1.40e-6`** (`+111.4σ` below $`BW_{32}`$, **`+82.9σ` below Torquato UB**).
     - **`NR32_C_K8`** (Plotkin-doubled $`N_{16}`$, `K = 8`): **`0.0653426 ± 1.40e-6`** (`+118.1σ` below $`BW_{32}`$, `+78.2σ` below Torquato UB, and **`+42σ` below identical-weight-enumerator `BCH32_K8`** at `0.0654266`, exposing the geometric role of two-level carry syndromes $`(c \odot c') \bmod \mathrm{RM}(3,5)`$).
     - **`Z4_K5_K16`** ($`\mathrm{GR}(4,4)`$ $`\mathbb{Z}_4`$-linear Gray image, `K = 16`): `0.0653827 ± 1.41e-6`.
2. **64D Construction-C Suite (`sm_89` 128-State Warp-Shuffle $`\mathrm{RM}(4,6)`$ Viterbi DP, `<= 7.11e-15` Parity):**
   - Kerdock $`K(6)`$ non-lattice `C64_K6_K32` achieves `0.0629421 ± 4.12e-6`, while Schur-closed linear $`\mathrm{RM}(2,6)`$ lattices `L64_Tr3_Tr5_K256` (`0.0627590 ± 4.05e-6`, `786k` pts) and `L64_Tr3_Tr5_K1024` (`0.0627132 ± 1.39e-5`) land within `+1.87e-4` of Zador's 64D generic UB (`0.0625260`).
3. **10.87B-Eval 19D Benchmark, 67.1M-Pair `NR17` Showdown & Exact-Geometry Audits:**
   - Added orthogonal BCC zero-tree-search `sm_89` kernel (`lambda19_rb_bw16_fp64`) certifying $`G(\Lambda_{19}^{\ast}(s^{\ast}_{19})) = 0.067588466 \pm 6.84 \times 10^{-8}`$ at $`s^{\ast}_{19} = 1.017814 \pm 0.000015`$ (`10.87B` stratified evals, `z_verif = +0.80`).
   - Added `67.1M`-pair $`\mathbb{F}_2^3`$-symmetrized Paired-CRN `NR17` showdown (`VRF = 153x–617x`, confirming `NR17_3L` at `h = 1.095`: `0.068090644`) and `16.78M`-sample negative-result audit across 14 new periodic constructions in `n = 18..20`.
   - Documented exact-geometry findings for $`\mathrm{Vor}(\mathrm{NR}_{16})`$ (`129,568` facets, `>= 236.6B` vertices vs. $`BW_{16}`$'s `201.3M`, `37.57%` thinner covering thickness $`\Theta = 2\pi^8/315`$) and $`\Lambda_{17}^{\ast}(s)`$ (`96,738` constant facets on $`(0,\sqrt{2})`$, exact $`R_{\mathrm{cov}}^2 = 6 + s^2/4`$, nearest rational vertex-flip bracket $`\sqrt{7/6} < s^{\ast}_{17} < \sqrt{6/5}`$).
4. **Standalone Pure-NumPy Verification & Preprint Upgrade:**
   - Extended `verify_quantizers.py`, `tests/test_v13_constC_and_precision.py`, `paper/main.tex`, and `SHA256SUMS.txt`.
