import LatticeQuantizer.Criterion
import LatticeQuantizer.Formula1
import LatticeQuantizer.Whiteness
import LatticeQuantizer.CdIdentity

/-!
# Intermediate assembly: the endpoint from fields (b), (d), (e)

With field (a) (formula (1)) proved and field (c) (whiteness) derived from the hypothesis of
Theorem B, the strict local minimum follows from Theorem A (field (b)), isotropy of `Φ_L` on
`Sym₀` (field (d)) and `c < E/n` (field (e)). (All of these are discharged later: see
`TheoremB.lean`, `inputs_of_symmetry`, `theoremB_spec`.)
-/

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace LatticeQuantizer

variable {n : ℕ}

theorem main_of_remaining {b : Module.Basis (Fin n) ℝ (E n)} {Γ : Set (E n ≃ₗᵢ[ℝ] E n)} {c : ℝ}
    (hn : 2 ≤ n) (hΓ : SymmetryHyp b Γ)
    (thmA : ∃ δ₀ > 0, ∃ C ≥ 0, ∀ K : E n →L[ℝ] E n, IsSym K → ‖K‖ ≤ δ₀ →
      (∫ x in voronoi b, ⟪x, (1 + K) x⟫) - Phi b K / (2 * (1 - ‖K‖)) - C * ‖K‖ ^ 3 ≤
        covol b * mL b (1 + K))
    (phi_iso : ∀ K : E n →L[ℝ] E n, IsSym K → tr K = 0 → Phi b K = c * tr (K ∘L K))
    (c_lt : c < secondMoment b / n) :
    IsStrictLocalMinNSM b :=
  main_of_inputs (by omega)
    { formula1 := formula1 b
      thmA := thmA
      white := white_of_symmetry b hn hΓ
      phi_iso := phi_iso
      c_lt := c_lt }

end LatticeQuantizer

namespace LatticeQuantizer

variable {n : ℕ}

/-- **Theorem B, reduced to Theorem A and identities (3).** Fields (a), (c), (d), (e) of `Inputs`
are discharged: (a) unconditionally, (c), (d) from the symmetry hypothesis, (e) from it together
with the two identities (3) and the certificate inequality (5). -/
theorem main_of_symmetry {b : Module.Basis (Fin n) ℝ (E n)} {Γ : Set (E n ≃ₗᵢ[ℝ] E n)}
    (hn : 2 ≤ n) (hΓ : SymmetryHyp b Γ)
    (thmA : ∃ δ₀ > 0, ∃ C ≥ 0, ∀ K : E n →L[ℝ] E n, IsSym K → ‖K‖ ≤ δ₀ →
      (∫ x in voronoi b, ⟪x, (1 + K) x⟫) - Phi b K / (2 * (1 - ‖K‖)) - C * ‖K‖ ^ 3 ≤
        covol b * mL b (1 + K))
    (h3vol : covol b = (1 / n) * ∑ᶠ z ∈ Z0 b, ‖z‖ / 2 * faceArea b z)
    (h3E : secondMoment b =
      (1 / (n + 2)) * ∑ᶠ z ∈ Z0 b, ‖z‖ / 2 * ((‖z‖ / 2) ^ 2 * faceArea b z + faceJ b z))
    (h5 : G b < n * minNorm b / (2 * (n + 1) * (n + 2) * covol b ^ (2 / (n : ℝ)))) :
    IsStrictLocalMinNSM b := by
  obtain ⟨a, ha⟩ := phi_iso_of_symmetry b hΓ
  exact main_of_remaining hn hΓ thmA ha (c_lt_of_eq3 b hn hΓ ha h3vol h3E h5)

end LatticeQuantizer
