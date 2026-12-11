# The Lean proof

A Lake project for Lean 4 (`leanprover/lean4:v4.34.0`, pinned in `lean-toolchain`) with Mathlib
at commit `5ed2965256430c3649e86755f9576b54eca72435` (pinned in `lake-manifest.json`). With
[elan](https://github.com/leanprover/elan) installed, from this folder:

```sh
lake exe cache get
lake build
```

`lake build` builds the library `LatticeQuantizer` and the file `Challenge.lean`. With Mathlib's
cache it takes three to seven minutes of processor time and about 7.5 GB of memory. The proofs use
no `sorry`, no `native_decide` and no added axioms.

## What `Challenge.lean` checks

`Challenge.lean` restates, with their full types, the three theorems of the paper that are proved
in Lean, and shows by `rfl` how each definition they use unfolds into Mathlib's own notions:
`EuclideanSpace`, `Submodule.span ℤ`, `ZSpan.fundamentalDomain`, the Lebesgue integral,
`Metric.infDist`, `Module.finrank` and `ZMod p`. Its `#guard_msgs` checks make the build fail
unless each of the three theorems depends on exactly the axioms `propext`, `Classical.choice` and
`Quot.sound`. `lake env lean Axioms.lean` prints the axioms of 28 theorems of the development.

| The paper | Lean | File |
| --- | --- | --- |
| Theorem 1, the criterion | `theoremB_spec` | `LatticeQuantizer/TheoremB.lean` |
| Theorem 3, the second-order lower bound | `thmA` | `LatticeQuantizer/ThmAProof.lean` |
| Lemma 4, the pyramid decomposition | `radialFormula` | `LatticeQuantizer/ConeDecomp.lean` |
| Equation (2), `G(TL)` through `m_L` | `formula1` | `LatticeQuantizer/Formula1.lean` |
| Lemma 6(a), from `F_p` to the reals | `finrank_comZ_le` | `LatticeQuantizer/Certificate.lean` |
| Lemma 6(b), the cyclic-vector bound | `finrank_commutantOf_le_cyclic` | `LatticeQuantizer/Certificate.lean` |
| Section 4, from the matrices `U_k` to `Γ` | `exists_isometries` | `LatticeQuantizer/Certificate.lean` |
| Section 4, the claim of a certificate | `certificate_endpoint_int` | `LatticeQuantizer/Certificate.lean` |

## How the statements match the paper

- A lattice is given by a basis `b : Module.Basis (Fin n) ℝ (E n)`, where `E n` is
  `EuclideanSpace ℝ (Fin n)`, and `lattice b` is the `ℤ`-span of `b`.
- `G b` integrates `Metric.infDist x L ^ 2` over the half-open parallelepiped of `b` and divides by
  `n · covol b ^ (1 + 2/n)`. The parallelepiped and the Voronoi cell are both fundamental domains
  of `L` and the integrand is periodic, so this is the paper's `G(L)`.
- `IsStrictLocalMinNSM b` is the paper's strict local minimum: some `ε > 0` such that every
  invertible `T` with `‖T - 1‖ < ε` (operator norm) has `G(TL) ≥ G(L)`, with equality only if
  `⟪T x, T y⟫ = c ⟪x, y⟫` for some `c > 0`, that is, `TᵀT = cI`.
- `commutant Γ` is the space of linear maps of the symmetric operators (`symSub n`) commuting with
  `K ↦ g K g⁻¹` for every `g ∈ Γ`; `minNorm b` is the infimum of `‖z‖²` over the nonzero `z ∈ L`.
- `thmA` asserts that some `δ₀ > 0` and `C ≥ 0` exist; the paper's Theorem 3 also names values
  for them, and the Lean proof obtains its own constants. `Phi b K` integrates over each facet
  through the parametrization `p = z/2 + y`, `y ∈ (ℝ z)ᗮ`, with the volume of the inner product
  space `(ℝ z)ᗮ`, which is the Lebesgue measure `σ` of the paper.
- In `certificate_endpoint_int` the hypothesis `hcom` bounds the commutant of the maps
  `S ↦ U_k S U_kᵀ` over `ZMod p`, and `h7` is inequality (1) of the paper with `g` in place of
  `G(L)`, `lam` in place of `λ(L)` and `vol² = det A`.

## What is not in Lean

The facts about the ten lattices that `certificate_endpoint_int` takes as hypotheses are checked
by the programs in [`../checks`](../checks): `U_k A U_kᵀ = A`, the commutant bound modulo `p`,
`h7`, the minimal norm and the bound `G(L) < g`. The pair bound behind `G(L) < g` (the paper's
Proposition 7) has a written proof (Appendix C) and is not formalized, and neither is the
identification of the Gram matrices with the named lattices (Appendix D).

## Files

`LatticeQuantizer/Defs.lean` holds the definitions. `TheoremB.lean`, `ThmAProof.lean` and
`Certificate.lean` end in the theorems above, and the other files in `LatticeQuantizer/` hold the
lemmas they use. Comments in these files number things as the written proof the formalization followed:
Theorem A is the paper's Theorem 3, Theorem B its Theorem 1, Lemma C its Lemma 6, formula (2) its
Lemma 4, formula (1) its equation (2), inequality (5) its inequality (1), and (7) the hypothesis
`h7`.
