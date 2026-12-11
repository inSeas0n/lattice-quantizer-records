import LatticeQuantizer.Spectral
import LatticeQuantizer.Voronoi

/-!
# Linear-algebra helpers for the "Conclusion" of Theorem B

* `perturb`: if `‖T - 1‖ ≤ 1/6` then `TᵀT = s (1 + K)` with `s > 0`, `K ∈ Sym₀`, `‖K‖ ≤ 12‖T - 1‖`
  (the passage from `T` near `1` to `Q = TᵀT` near `I`, and the reduction to trace zero).
* `G_eq_of_formula1`: formula (1) at `T = 1` gives `G(L) = E / (n vol^(1+2/n))` (as
  `vol⁻¹ E / (n vol^(2/n))`).
-/

open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace LatticeQuantizer
variable {n : ℕ}

theorem norm_one_le' : ‖(1 : E n →L[ℝ] E n)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp

theorem tr_sub (A B : E n →L[ℝ] E n) : tr (A - B) = tr A - tr B := by
  simp [tr]

theorem tr_one : tr (1 : E n →L[ℝ] E n) = n := by
  simp [tr, finrank_E]

theorem tr_smul (s : ℝ) (A : E n →L[ℝ] E n) : tr (s • A) = s * tr A := by
  simp [tr]

theorem abs_tr_le (A : E n →L[ℝ] E n) (hA : IsSym A) : |tr A| ≤ n * ‖A‖ := by
  obtain ⟨k, htr, -, hk, -, -⟩ := sym_spectral A hA
  rw [htr]
  calc |∑ i, k i| ≤ ∑ i, |k i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖A‖ := Finset.sum_le_sum fun i _ => hk i
    _ = n * ‖A‖ := by simp

theorem isSelfAdjoint_gram (T : E n →L[ℝ] E n) :
    IsSelfAdjoint (ContinuousLinearMap.adjoint T ∘L T) := by
  have := IsSelfAdjoint.star_mul_self T
  rwa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] at this

/-- Passage from `T` near `1` to `Q = TᵀT = s (1 + K)` with `K ∈ Sym₀` small. -/
theorem perturb (hn : 0 < n) (T : E n →L[ℝ] E n) (hT : ‖T - 1‖ ≤ 1 / 6) :
    ∃ s : ℝ, 0 < s ∧ ∃ K : E n →L[ℝ] E n, IsSym K ∧ tr K = 0 ∧ ‖K‖ ≤ 12 * ‖T - 1‖ ∧
      ContinuousLinearMap.adjoint T ∘L T = s • (1 + K) := by
  set A := T - 1 with hA
  set η := ‖A‖ with hη
  set Q := ContinuousLinearMap.adjoint T ∘L T with hQ
  have hη0 : 0 ≤ η := norm_nonneg _
  have hTA : T = A + 1 := by simp [hA]
  have hQ1 : Q - 1 = ContinuousLinearMap.adjoint A * A + ContinuousLinearMap.adjoint A + A := by
    have : Q = (ContinuousLinearMap.adjoint A + 1) * (A + 1) := by
      rw [hQ, hTA, map_add, ContinuousLinearMap.adjoint_one, ← hTA, ContinuousLinearMap.mul_def]
    rw [this]; noncomm_ring
  have hadj : ‖ContinuousLinearMap.adjoint A‖ = η := ContinuousLinearMap.adjoint.norm_map A
  have hQn : ‖Q - 1‖ ≤ 3 * η := by
    rw [hQ1]
    calc _ ≤ ‖ContinuousLinearMap.adjoint A * A‖ + ‖ContinuousLinearMap.adjoint A‖ + ‖A‖ :=
          norm_add₃_le
      _ ≤ η * η + η + η := by
          gcongr
          · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq (by rw [hadj])
          · exact hadj.le
      _ ≤ 3 * η := by nlinarith
  have hQsa : IsSelfAdjoint Q := isSelfAdjoint_gram T
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set s := tr Q / n with hs
  have hs1 : |s - 1| ≤ ‖Q - 1‖ := by
    have h := abs_tr_le (Q - 1) (hQsa.sub (IsSelfAdjoint.one _)).isSymmetric
    rw [tr_sub, tr_one] at h
    have : s - 1 = (tr Q - n) / n := by rw [hs]; field_simp
    rw [this, abs_div, abs_of_pos hn', div_le_iff₀ hn']
    linarith
  have hs0 : 1 / 2 ≤ s := by have := (abs_le.1 (hs1.trans hQn)).1; linarith
  have hspos : 0 < s := by linarith
  refine ⟨s, hspos, s⁻¹ • Q - 1, ?_, ?_, ?_, ?_⟩
  · exact (((IsSelfAdjoint.all s⁻¹).smul hQsa).sub (IsSelfAdjoint.one _)).isSymmetric
  · have htr : tr Q ≠ 0 := by
      intro h; rw [hs, h, zero_div] at hspos; exact lt_irrefl _ hspos
    rw [tr_sub, tr_smul, tr_one, hs]; field_simp; ring
  · have hK : s⁻¹ • Q - 1 = s⁻¹ • ((Q - 1) - (s - 1) • (1 : E n →L[ℝ] E n)) := by
      rw [smul_sub, smul_sub, smul_smul, mul_sub, mul_one, inv_mul_cancel₀ hspos.ne', sub_smul,
        one_smul]
      abel
    rw [hK, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hspos]
    have h1 : ‖(Q - 1) - (s - 1) • (1 : E n →L[ℝ] E n)‖ ≤ 6 * η := by
      calc _ ≤ ‖Q - 1‖ + ‖(s - 1) • (1 : E n →L[ℝ] E n)‖ := norm_sub_le _ _
        _ ≤ 3 * η + |s - 1| * 1 := by
          gcongr
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left norm_one_le' (abs_nonneg _)
        _ ≤ 6 * η := by linarith [hs1.trans hQn]
    rw [inv_mul_le_iff₀ hspos]
    nlinarith
  · rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ hspos.ne', one_smul]

theorem det_smul' (s : ℝ) (X : E n →L[ℝ] E n) : det (s • X) = s ^ n * det X := by
  simp [det, LinearMap.det_smul, finrank_E]

theorem G_eq_of_formula1 {b : Module.Basis (Fin n) ℝ (E n)}
    (h : ∀ T : E n ≃L[ℝ] E n,
      G (b.map T.toLinearEquiv) =
        mL b (ContinuousLinearMap.adjoint (T : E n →L[ℝ] E n) ∘L (T : E n →L[ℝ] E n)) /
          (n * det (ContinuousLinearMap.adjoint (T : E n →L[ℝ] E n) ∘L (T : E n →L[ℝ] E n)) ^
              (1 / (n : ℝ)) * covol b ^ (2 / (n : ℝ)))) :
    G b = (covol b)⁻¹ * secondMoment b / (n * covol b ^ (2 / (n : ℝ))) := by
  have := h (ContinuousLinearEquiv.refl ℝ (E n))
  have e1 : b.map (ContinuousLinearEquiv.refl ℝ (E n)).toLinearEquiv = b := by
    ext i; simp
  have e2 : ContinuousLinearMap.adjoint ((ContinuousLinearEquiv.refl ℝ (E n)) : E n →L[ℝ] E n) ∘L
      ((ContinuousLinearEquiv.refl ℝ (E n)) : E n →L[ℝ] E n) = 1 := by
    simp [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.adjoint_id]; rfl
  rw [e1, e2, mL_one] at this
  rw [this]
  simp [det]

end LatticeQuantizer
