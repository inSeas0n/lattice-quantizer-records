# Preprint Manuscript (`paper/`)

This directory contains the arXiv-ready LaTeX preprint source for **v1.2.0** of `lattice-quantizer-records`, licensed under **CC-BY-4.0** (see [`../LICENSE-DOCS-CC-BY-4.0`](../LICENSE-DOCS-CC-BY-4.0)).

## Files

- `main.tex` — Self-contained two-column LaTeX preprint covering:
  1. The Steiner $S(5,8,24)$ / Schur's Lemma anisotropy dichotomy and certified single-lattice quantizer records in dimensions $n = 17\text{--}23$ (including 268.4M-sample $n=17$ certification, Unimodular-Torus Paired-CRN $s^{\ast}$ brackets, $\mathrm{Aut}$-irrep Hessian curvature in $n=20\text{--}23$, and pure `Init`-only Lean 4.36.0 estimator certificates).
  2. **Track 1A:** Formal Multi-Shell Deeb Theorem in Lean 4.36.0 (`0 sorry`, standard axioms only) and zero-Monte-Carlo, zero-covering-radius-theorem Arb Reverse Facet Stratification local-optimality proofs for primal $\Lambda_{22}$ (`+3.1356%`) and world-record duals $\Lambda_{23}^{\ast}$ (`+1.5370%`) and $\Lambda_{22}^{\ast}$ (`+0.7339%`), plus documentation of the $\mathrm{Stab}(z)$-anisotropy obstruction on multi-irrep $\Lambda_{21}^{\ast}$ and $\Lambda_{20}^{\ast}$.
  3. **Track 1B & Zero-MC Proof $G(\mathrm{NR}_{16}) < G(BW_{16})$:** Exact FP64 GPU/CPU multi-coset periodic non-lattice quantizers across $n = 7, 9\text{--}20$, beating single-lattice SOTA in 10 dimensions ($n = 7, 9\text{--}17$, including 8 new dimensions $n = 10\text{--}17$), with stabilizer-compressed Nordstrom--Robinson `NR16` beating $BW_{16}$ by `-144.7σ` and `NR17` beating `Parametric Lambda_17*(s*)` by `-17.4σ` (`-18.9σ` for 3-layer `NR17_3L`), a local coset-buckling stability audit (`0/32` unstable directions in $n = 16\text{--}20$), and a complete zero-Monte-Carlo, zero-quadrature computer-assisted proof (400-bit Arb + exhaustive `__int128` over `17.18B` boxes + Lean 4.36.0) certifying $G(\mathrm{NR}_{16}) \le 0.068106535 < 0.068124209 \le G(BW_{16})$ (margin $> 1.767 \times 10^{-5}$).
- `references.bib` — Complete BibTeX bibliography.

## Compiling Locally

```bash
cd paper
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
```
