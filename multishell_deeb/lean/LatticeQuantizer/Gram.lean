import LatticeQuantizer.TheoremB

/-!
# Gram matrices: `vol² = det A` and (7) ⇒ (5)

Connects a Gram matrix to the hypotheses of Theorem B: `gram b` is
`A = B Bᵀ`, `covol_sq_eq_det_gram : vol² = D`, and `five_of_seven_gram` derives (5) from
`G(L) < g` and (7).
-/
open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace LatticeQuantizer
variable {n : ℕ} (b : Module.Basis (Fin n) ℝ (E n))

/-- The Gram matrix `A = B Bᵀ`, `A i j = ⟪b i, b j⟫`. -/
def gram : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ⟪b i, b j⟫

theorem volume_fundamentalDomain_std :
    volume (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) = 1 := by
  have h : ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin n) ℝ).toBasis =
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹' (Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1) := by
    ext x
    simp [ZSpan.mem_fundamentalDomain]
  rw [h, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp

theorem covol_eq_abs_det :
    covol b = |(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b| := by
  rw [covol, ZSpan.measure_fundamentalDomain b volume (EuclideanSpace.basisFun (Fin n) ℝ).toBasis,
    volume_fundamentalDomain_std, mul_one, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- `vol² = D = det A`. -/
theorem covol_sq_eq_det_gram : covol b ^ 2 = (gram b).det := by
  set M := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix b with hM
  have hG : gram b = M.transpose * M := by
    ext i j
    simp only [gram, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, hM,
      Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
    rw [PiLp.inner_apply]
    simp [mul_comm]
  rw [covol_eq_abs_det, sq_abs, hG, Matrix.det_mul, Matrix.det_transpose, Module.Basis.det_apply, sq]

/-- (7), with `D = det A`. -/
theorem five_of_seven_gram (hn : 1 ≤ n) {g : ℝ} (hg : 0 < g) (hG : G b < g)
    (h7 : (2 * (n + 1) * (n + 2) * g) ^ n * (gram b).det ≤ (n * minNorm b) ^ n) :
    G b < n * minNorm b / (2 * (n + 1) * (n + 2) * covol b ^ (2 / (n : ℝ))) :=
  five_of_seven b hn hg hG (by rwa [covol_sq_eq_det_gram])

/-- **What a certificate needs, in one statement.** If `Γ` maps `L` onto `L`, the commutant of
its action on `Sym` has dimension 2, `G(L) < g` with `g > 0`, and (7) holds with `D = det A`,
then `L` is a strict local minimum of `G`. (The commutant bound is what Lemma C certifies, and
`G(L) < g` is what the pair-bound certificate provides.) -/
theorem certificate_endpoint {Γ : Set (E n ≃ₗᵢ[ℝ] E n)} (hn : 2 ≤ n)
    (hL : ∀ g ∈ Γ, (g : E n → E n) '' (lattice b) = lattice b)
    (hcom : Module.finrank ℝ (commutant Γ) = 2) {g : ℝ} (hg : 0 < g) (hG : G b < g)
    (h7 : (2 * (n + 1) * (n + 2) * g) ^ n * (gram b).det ≤ (n * minNorm b) ^ n) :
    IsStrictLocalMinNSM b :=
  theoremB_spec b hn hL hcom (five_of_seven_gram b (by omega) hg hG h7)
end LatticeQuantizer
