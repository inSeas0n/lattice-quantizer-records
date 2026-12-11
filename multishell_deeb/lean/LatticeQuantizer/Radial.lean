import LatticeQuantizer.Main
import LatticeQuantizer.ThmA

/-!
# Formula (2) and identities (3)

`RadialFormula b` is formula (2) of the written proof (step 3 of the proof of Theorem A), stated for
continuous integrands; it is proved in `ConeDecomp.lean` (`radialFormula`). Here it is a `Prop`
so that the consequences can be stated before the proof. From it we derive the two identities (3) (`eq3_of_radial`), and hence the
endpoint from Theorem A, the symmetry hypothesis and (5) (`main_of_radial`).
-/

open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace LatticeQuantizer
variable {n : ℕ} (b : Module.Basis (Fin n) ℝ (E n))

/-- **Formula (2) (radial decomposition of the Voronoi cell)**, for continuous `f`:
`∫_V f = ∑_{v ∈ Z₀} h_v ∫_{F_v} (∫₀¹ s^(n-1) f(s p) ds) dσ(p)`, `h_v = ‖v‖/2`. -/
def RadialFormula : Prop :=
  ∀ f : E n → ℝ, Continuous f →
    ∫ x in voronoi b, f x =
      ∑ᶠ v ∈ Z0 b, ‖v‖ / 2 * faceIntegral b v (fun p => ∫ s in (0 : ℝ)..1, s ^ (n - 1) * f (s • p))

theorem volume_voronoi : (volume (voronoi b)).toReal = covol b := by
  haveI : VAddInvariantMeasure (Submodule.span ℤ (Set.range b)) (E n) volume :=
    ⟨fun c s _ => by
      have : (fun x : E n => c +ᵥ x) = fun x => (c : E n) + x := by
        ext x; rw [Submodule.vadd_def, vadd_eq_add]
      rw [this]; exact measure_preimage_add _ _ _⟩
  haveI : VAddInvariantMeasure (lattice b) (E n) volume :=
    ⟨fun c s _ => by
      have : (fun x : E n => c +ᵥ x) = fun x => (c : E n) + x := by
        ext x; rw [Submodule.vadd_def, vadd_eq_add]
      rw [this]; exact measure_preimage_add _ _ _⟩
  haveI : Countable (lattice b) := inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  rw [covol, (isAddFundamentalDomain_voronoi b).measure_eq (ZSpan.isAddFundamentalDomain b volume)]

theorem integral_s_pow (n : ℕ) (k : ℕ) : ∫ s in (0 : ℝ)..1, s ^ (n - 1) * s ^ k = 1 / (n - 1 + k + 1 : ℕ) := by
  simp_rw [← pow_add]
  rw [integral_pow]; push_cast; simp

/-- Identities (3) from formula (2). -/
theorem eq3_of_radial (hn : 1 ≤ n) (hR : RadialFormula b) :
    covol b = (1 / n) * ∑ᶠ z ∈ Z0 b, ‖z‖ / 2 * faceArea b z ∧
    secondMoment b =
      (1 / (n + 2)) * ∑ᶠ z ∈ Z0 b, ‖z‖ / 2 * ((‖z‖ / 2) ^ 2 * faceArea b z + faceJ b z) := by
  constructor
  · have h := hR (fun _ => 1) continuous_const
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, volume_voronoi] at h
    rw [h, mul_finsum_mem]
    refine finsum_mem_congr rfl fun z _ => ?_
    have : (fun p : E n => ∫ s in (0 : ℝ)..1, s ^ (n - 1) * 1) = fun _ => 1 / (n : ℝ) := by
      ext p
      have := integral_s_pow n 0
      simp only [pow_zero] at this
      rw [this]
      have : n - 1 + 0 + 1 = n := by omega
      rw [this]
    have h2 : faceIntegral b z (fun _ => 1 / (n : ℝ)) = 1 / n * faceArea b z := by
      rw [faceArea, ← faceIntegral_const_mul]; simp
    rw [this, h2]
    ring
  · have h := hR (fun x => ‖x‖ ^ 2) (continuous_norm.pow 2)
    rw [secondMoment, h, mul_finsum_mem]
    refine finsum_mem_congr rfl fun z _ => ?_
    have hint : ∀ p : E n, ∫ s in (0 : ℝ)..1, s ^ (n - 1) * ‖s • p‖ ^ 2 =
        ‖p‖ ^ 2 / (n + 2) := by
      intro p
      have : (fun s : ℝ => s ^ (n - 1) * ‖s • p‖ ^ 2) = fun s => ‖p‖ ^ 2 * (s ^ (n - 1) * s ^ 2) := by
        ext s; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
      rw [this, intervalIntegral.integral_const_mul, integral_s_pow]
      have : ((n - 1 + 2 + 1 : ℕ) : ℝ) = n + 2 := by push_cast [Nat.cast_sub hn]; ring
      rw [this]; ring
    simp_rw [hint]
    have hpyth : faceIntegral b z (fun p => ‖p‖ ^ 2 / (n + 2)) =
        faceIntegral b z (fun p => (1 / (n + 2)) * ((‖z‖ / 2) ^ 2 * 1 + ‖p - (2⁻¹ : ℝ) • z‖ ^ 2)) := by
      refine faceIntegral_congr b z fun y => ?_
      have hy := Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2
      rw [add_sub_cancel_left, norm_add_sq_real, norm_smul, real_inner_smul_left, hy]
      simp only [Real.norm_eq_abs, mul_zero, add_zero]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      ring
    rw [hpyth, faceIntegral_const_mul,
      faceIntegral_add b z (f := fun _ => (‖z‖ / 2) ^ 2 * 1)
        (g := fun p => ‖p - (2⁻¹ : ℝ) • z‖ ^ 2) continuous_const
        ((continuous_id.sub continuous_const).norm.pow 2),
      faceIntegral_const_mul b z _ (fun _ => (1 : ℝ)), faceArea, faceJ]
    ring

/-- **The endpoint from formula (2), Theorem A, the symmetry hypothesis and (5).** -/
theorem main_of_radial {Γ : Set (E n ≃ₗᵢ[ℝ] E n)} (hn : 2 ≤ n) (hΓ : SymmetryHyp b Γ)
    (hR : RadialFormula b)
    (thmA : ∃ δ₀ > 0, ∃ C ≥ 0, ∀ K : E n →L[ℝ] E n, IsSym K → ‖K‖ ≤ δ₀ →
      (∫ x in voronoi b, ⟪x, (1 + K) x⟫) - Phi b K / (2 * (1 - ‖K‖)) - C * ‖K‖ ^ 3 ≤
        covol b * mL b (1 + K))
    (h5 : G b < n * minNorm b / (2 * (n + 1) * (n + 2) * covol b ^ (2 / (n : ℝ)))) :
    IsStrictLocalMinNSM b := by
  obtain ⟨h3vol, h3E⟩ := eq3_of_radial b (by omega) hR
  exact main_of_symmetry hn hΓ thmA h3vol h3E h5
end LatticeQuantizer
