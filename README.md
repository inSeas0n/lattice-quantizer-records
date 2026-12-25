<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="Lattice and Periodic Quantizer Records (v1.3.0: Single-Lattice n = 17..23, 32, 64, Track 1A Zero-MC Multi-Shell Deeb Proofs, Track 1B Multi-Coset Periodic Quantizers n = 7, 9..20, 32, 64, and Zero-MC Proofs G(NR_16) < G(BW_16) and G(D_7^+) < G(E_7^*))" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<p align="center">
  <a href="https://github.com/inSeas0n/lattice-quantizer-records/releases/tag/v1.3.0"><img src="https://img.shields.io/github/v/release/inSeas0n/lattice-quantizer-records?style=flat-square&color=e5a000&label=Release" alt="Release v1.3.0"></a>
  <a href="https://doi.org/10.5281/zenodo.25025975"><img src="https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25025975-e5a000?style=flat-square" alt="Concept DOI"></a>
  <a href="https://github.com/inSeas0n/lattice-quantizer-records/actions/workflows/verify.yml"><img src="https://img.shields.io/github/actions/workflow/status/inSeas0n/lattice-quantizer-records/verify.yml?branch=main&style=flat-square&label=CI" alt="CI Status"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-MIT_%2F_CC0_%2F_Apache--2.0_%2F_CC--BY-3085ff?style=flat-square" alt="Hybrid License"></a>
  <a href="https://jordanendres.com/records#lattice-quantizers"><img src="https://img.shields.io/badge/Showcase-jordanendres.com-7472fe?style=flat-square" alt="Interactive Showcase"></a>
  <a href="https://jordanendres.com/papers/lattice-quantizer-records.pdf"><img src="https://img.shields.io/badge/Preprint-13_pp_PDF-8b5cf6?style=flat-square" alt="Preprint PDF"></a>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar I · Geometry](https://jordanendres.com/records) · Related: [`lattice-simd`](https://github.com/inSeas0n/lattice-simd) · [`spherical-codes-records`](https://github.com/inSeas0n/spherical-codes-records) · [`lattice-covering-records`](https://github.com/inSeas0n/lattice-covering-records) · [Agent Index](llms.txt) · [All 16 Repos](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

# Lattice & Periodic Vector Quantizer Records (`v1.3.0`)

This repository advances high-dimensional Euclidean vector quantization across two **strictly separated epistemic tiers**: (A) **Zero-Monte-Carlo mathematical proofs** certifying $`G(D_7^+) < G(E_7^{\ast})`$ in pure Lean 4 + Mathlib, $`G(\mathrm{NR}_{16}) < G(BW_{16})`$ via Arb/`__int128`/Lean 4, and Multi-Shell Deeb local optimality for $`\Lambda_{22}, \Lambda_{23}^{\ast}, \Lambda_{22}^{\ast}`$; and (B) **unbiased FP64 Monte Carlo empirical frontier records** for single lattices (`n = 17..23`, `10.87B` 19D benchmark, plus `32D`/`64D` Construction-C lattices) and multi-coset periodic non-lattice quantizers beating single-lattice SOTA in `11` dimensions (`n = 7, 9..17, 32`), including `BCH32_K32` (`0.0653361`) and `NR32_C_K8` (`0.0653426`) beating both $`BW_{32}`$ (`>111σ`) and Torquato's 32D generic upper bound (`>78σ`).

> **Strict Epistemic Separation:** Zero-MC formal proofs (`docs/PROOFS.md`) and unbiased FP64 Monte Carlo estimates (`docs/RECORDS.md`) are never merged into combined certified totals; global *lattice* optimality remains open in $`n \ge 5`$.

| Track / Result | Epistemic Tier | Verification Stack | Key Verified Bound / Estimate |
| :--- | :---: | :--- | :--- |
| **7D Separation $`G(D_7^+) < G(E_7^{\ast})`$** | `ZERO-MC PROOF` | 100% Pure Lean 4.36.0 + Mathlib (`0` Arb/C++) | $`G(D_7^+) = 178{,}751/2{,}457{,}600 < 72{,}747{,}945{,}969/10^{12} < G(E_7^{\ast})`$ (`19` Mathlib + `22` Init thms) |
| **16D Separation $`G(\mathrm{NR}_{16}) < G(BW_{16})`$** | `ZERO-MC PROOF` | 400-bit Arb + `__int128` (`17.18B` boxes) + Lean 4 | $`G(\mathrm{NR}_{16}) \le 0.068106535 < 0.068124209 \le G(BW_{16})`$; exact $`\Theta(\mathrm{NR}_{16}) = 2\pi^8/315`$ (`37.57%` thinner) |
| **Track 1A Multi-Shell Deeb** | `ZERO-MC PROOF` | Lean 4.36.0 (`18,303` jobs) + 400/160-bit Arb | Strict local min: $`\Lambda_{22}`$ (`>=+3.14%`), $`\Lambda_{23}^{\ast}`$ (`>=+1.54%`), $`\Lambda_{22}^{\ast}`$ (`>=+0.73%`) |
| **CRN, Steiner & 32D/64D Schur Certs** | `ZERO-MC PROOF` | Pure `Init`-only Lean 4.36.0 (`<= {propext}`) | `5` standalone certs (`CRN`, `NR16`, `D7+`, `196,560`-vec Steiner `n=16..23`, 32D Schur `d_H=12` ceiling + `BW_32` kissing `146,880` + 64D closure) + `5` failing `_Neg` gates |
| **Single-Lattice Frontier (`n = 17..23`)** | `FP64 MONTE CARLO` | Exact CVP + zero-tree-search RB (`10.87B` 19D) | 7 dims (`6.44B` $`n=17`$, `4.29B` $`n=18`$, `10.87B` $`n=19`$ = `0.067588466 ± 6.84e-8`); `11.6%`–`87.1%` CS85 gap closed |
| **Track 1B Periodic (`n = 7, 9..20`)** | `FP64 MONTE CARLO` | $`K`$-coset CVP + `67.1M` `NR17` FWHT showdown | Beats single-lattice SOTA in `10` dims `n = 7, 9..17` (`NR16` `-144.7σ`, `NR17_3L` `0.0680906`); `18D–20D` SOTA holds |
| **32D/64D Construction-C (`n = 32, 64`)** | `FP64 MONTE CARLO` | Exact warp-shuffle `RM(3,5)`/`RM(4,6)` DP (`<=7.1e-15`) | 32D: `BW32_idx2_d12` (`0.0655205`, `+25.8σ` < $`BW_{32}`$), non-lattice `BCH32_K32` (`0.0653361`, `+82.9σ` < Torquato UB) & `NR32_C_K8` (`0.0653426`); 64D: `L64_Tr3_Tr5_K1024` (`0.0627132`) |

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/nsm-frontier-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/nsm-frontier-light.svg">
    <img alt="Normalized second moment frontier across n = 17..23 and parametric Lambda_17*(s) Paired-CRN sweep" src="assets/nsm-frontier-light.svg" width="100%">
  </picture>
</p>

## Quickstart & Independent Verification (CPU-Only)

```bash
# 1. Standalone CPU verifier: n=17..23 lattices, 196,560-vector Steiner dichotomy, Track 1A/1B receipts & SHA-256
python3 verify_quantizers.py --samples 32 --periodic-samples 4 --check-sha256

# 2. Full lint + pytest suite (incl. Lean lexical hygiene across lean/ and multishell_deeb/lean/)
uv sync --dev && uv run pytest tests/ -v

# 3. Pure Init-only Lean 4.36.0 positive + failing negative certificates (zero Mathlib, zero Classical.choice)
lean -DwarningAsError=true -Dwarn.sorry=true lean/LatticeQuantizerCRN.lean && ! lean lean/LatticeQuantizerCRN_Neg.lean
lean -DwarningAsError=true -Dwarn.sorry=true lean/NR16SeparationCert.lean && ! lean lean/NR16SeparationCert_Neg.lean
lean -DwarningAsError=true -Dwarn.sorry=true lean/D7PlusSeparationCert.lean && ! lean lean/D7PlusSeparationCert_Neg.lean
lean -DwarningAsError=true -Dwarn.sorry=true lean/Schur32CeilingCert.lean && ! lean lean/Schur32CeilingCert_Neg.lean
lean -DwarningAsError=true -Dwarn.sorry=true lean/SteinerDichotomyCert.lean && ! lean lean/SteinerDichotomyCert_Neg.lean
```

## Deep-Dive Documentation

- **[`docs/PROOFS.md`](docs/PROOFS.md)** — Complete Zero-MC proof inventory (Track 1A Multi-Shell Deeb, $`G(\mathrm{NR}_{16}) < G(BW_{16})`$, exact $`\Theta(\mathrm{NR}_{16})`$, pure-Lean $`G(D_7^+) < G(E_7^{\ast})`$), matrix/codebook conventions, layout, and all 13 literature references.
- **[`docs/RECORDS.md`](docs/RECORDS.md)** — Complete FP64 Monte Carlo numerical frontier tables (`n = 17..23` single-lattice, `268.4M` Agrell audit, Paired-CRN $`s^{\ast}`$ brackets, $`\mathrm{Aut}`$-irrep curvature, and all 13 Track 1B periodic quantizers).
- **[`paper/main.tex`](paper/main.tex) ([13 pp PDF](https://jordanendres.com/papers/lattice-quantizer-records.pdf))** — arXiv-ready technical monograph (`CC-BY-4.0`).
- **Sub-Package Proof Guides:** [`multishell_deeb/README.md`](multishell_deeb/README.md) · [`nr16_bw16_proof/README.md`](nr16_bw16_proof/README.md) · [`llms.txt`](llms.txt) · [`AGENTS.md`](AGENTS.md).

## Citation

**Author:** Jordan D. Endres (Independent Researcher · [jordanendres.com](https://jordanendres.com) · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · `jdendres93@gmail.com`)<br>
**DOIs:** `v1.3.0` [`10.5281/zenodo.25552938`](https://doi.org/10.5281/zenodo.25552938) · Concept [`10.5281/zenodo.25025975`](https://doi.org/10.5281/zenodo.25025975) *(prior: `v1.2.1` [`25100226`](https://doi.org/10.5281/zenodo.25100226), `v1.2.0` [`25079969`](https://doi.org/10.5281/zenodo.25079969), `v1.1.0` [`25057862`](https://doi.org/10.5281/zenodo.25057862), `v1.0.1` [`25025976`](https://doi.org/10.5281/zenodo.25025976))* · Metadata: [`CITATION.cff`](CITATION.cff) · [`codemeta.json`](codemeta.json)

<details>
<summary><strong>BibTeX (v1.3.0)</strong></summary>

```bibtex
@dataset{endres2026latticequantizers,
  author       = {Jordan D. Endres},
  title        = {High-Dimensional Lattice and Periodic Vector Quantizers: Leech-Section Anisotropy (n = 17..23), Formal Multi-Shell Deeb Proofs, Zero-MC Proofs G(NR_16) < G(BW_16) and G(D_7^+) < G(E_7^*), and 32D/64D Construction-C Records},
  year         = {2026},
  month        = dec,
  version      = {1.3.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25552938},
  url          = {https://doi.org/10.5281/zenodo.25552938}
}
```

</details>

## Licensing & Disclosures

- **Data, Matrices, Codebooks & Witnesses (`data/`, `lean/`, `*/results/`, `SHA256SUMS.txt`):** Public domain under [`CC0-1.0`](LICENSE-DATA-CC0).
- **Original Code, CUDA/C++ Kernels & Tests (`verify_quantizers.py`, `python/`, `cuda/`, `tests/`, `nr16_bw16_proof/*`):** [`MIT`](LICENSE).
- **Vendored `6/clank-lab` Track 1A Upstream (`multishell_deeb/`):** [`Apache-2.0`](multishell_deeb/LICENSE_CLANK_LAB) · **Preprint (`paper/`):** [`CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0).

*AI Assistance Disclosure: Research tooling, CUDA/C++/Python scripts, Lean 4 proof scaffolding, Arb verification scripts, and manuscript drafts are developed with AI assistance (**Gemini 4 Neon xHigh**); all Lean 4.36.0 proofs, Zero-MC Arb/`__int128` certificates, and FP64 Monte Carlo cross-checks are independently machine-verified and human-reviewed.*

*Affiliation Disclaimer: This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, or Alphabet Inc. Any references to Gemini or Google products denote third-party tools used or evaluated; all trademarks belong to their respective owners.*
