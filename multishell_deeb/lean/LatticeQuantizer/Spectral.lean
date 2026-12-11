import LatticeQuantizer.Defs

/-!
# Elementary analysis for the "Conclusion" of Theorem B

* `sym_spectral`: trace, `tr(K²)`, operator norm and `det(1+K)` of a symmetric `K` in terms of its
  eigenvalues.
* `log_one_add_le`, `prod_rpow_le`: the determinant inequality
  `det(1+K)^(1/n) ≤ exp(-tr(K²)(1/2 - 2δ)/n)` for `tr K = 0`, `‖K‖ ≤ δ ≤ 1/4`.
  (The written proof has `1/2 - δ/3`; we use the weaker, easier `1/2 - 2δ`, which suffices.)
* `core_ineq`: the product estimate.
-/
open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace LatticeQuantizer
variable {n : ℕ}

theorem finrank_E : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin

theorem sym_spectral (K : E n →L[ℝ] E n) (hK : IsSym K) : ∃ k : Fin n → ℝ,
    tr K = ∑ i, k i ∧ tr (K ∘L K) = ∑ i, k i ^ 2 ∧ (∀ i, |k i| ≤ ‖K‖) ∧
    ‖K‖ ^ 2 ≤ ∑ i, k i ^ 2 ∧ det (1 + K) = ∏ i, (1 + k i) := by
  set B := hK.eigenvectorBasis finrank_E with hB
  set k := hK.eigenvalues finrank_E with hk
  have hKB : ∀ i, K (B i) = k i • B i := fun i => by
    have := hK.apply_eigenvectorBasis finrank_E i
    simpa using this
  refine ⟨k, ?_, ?_, ?_, ?_, ?_⟩
  · have := hK.trace_eq_sum_eigenvalues finrank_E
    simpa [tr] using this
  · rw [tr, LinearMap.trace_eq_sum_inner _ B]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [hKB, map_smul, hKB, smul_smul, real_inner_smul_right, real_inner_self_eq_norm_sq,
      B.orthonormal.1 i]
    ring
  · intro i
    have h1 : ‖K (B i)‖ = |k i| := by
      rw [hKB, norm_smul, B.orthonormal.1 i, Real.norm_eq_abs, mul_one]
    have h2 := K.le_opNorm (B i)
    rw [h1, B.orthonormal.1 i, mul_one] at h2
    exact h2
  · have hτ : 0 ≤ ∑ i, k i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have : ‖K‖ ≤ Real.sqrt (∑ i, k i ^ 2) := by
      refine K.opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
      have hrepr : ∀ v : E n, ‖v‖ ^ 2 = ∑ i, (B.repr v i) ^ 2 := fun v => by
        rw [← B.repr.norm_map, EuclideanSpace.norm_sq_eq]
        simp
      rw [← Real.sqrt_sq (norm_nonneg (K x)), ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul hτ]
      apply Real.sqrt_le_sqrt
      rw [hrepr, hrepr, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := hK.eigenvectorBasis_apply_self_apply finrank_E x i
      simp only [ContinuousLinearMap.coe_coe, RCLike.ofReal_real_eq_id, id] at this
      rw [this, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun j => k j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
        (sq_nonneg _)
    calc ‖K‖ ^ 2 ≤ Real.sqrt (∑ i, k i ^ 2) ^ 2 := by gcongr
      _ = _ := Real.sq_sqrt hτ
  · classical
    rw [det, ← LinearMap.det_toMatrix B.toBasis]
    have h := hK.toMatrix_eigenvectorBasis finrank_E
    have : LinearMap.toMatrix B.toBasis B.toBasis ((1 + K : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n) =
        Matrix.diagonal (fun i => 1 + k i) := by
      rw [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_one, map_add, LinearMap.toMatrix_one, h,
        ← Matrix.diagonal_one, Matrix.diagonal_add]
      rfl
    rw [this, Matrix.det_diagonal]

theorem log_one_add_le {k δ : ℝ} (hk : |k| ≤ δ) (hδ : δ ≤ 1 / 2) :
    Real.log (1 + k) ≤ k - k ^ 2 / 2 + 2 * δ * k ^ 2 := by
  have hk1 : |(-k)| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hk1 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h
  have hk0 : 0 ≤ |k| := abs_nonneg k
  have h2 : |k| ^ 4 / (1 - |k|) ≤ 2 * |k| ^ 4 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg hk0 4]
  have h3 := (abs_le.1 h).2
  have hk2 : k ^ 2 = |k| ^ 2 := (sq_abs k).symm
  have hk3 : -k ^ 3 ≤ |k| ^ 3 := by
    have : -k ^ 3 ≤ |(-k ^ 3)| := le_abs_self _
    rwa [abs_neg, abs_pow] at this
  have h4 : |k| ^ 3 ≤ δ * k ^ 2 := by rw [hk2, pow_succ]; exact mul_le_mul_of_nonneg_left hk (by positivity) |>.trans_eq (by ring)
  have h5 : |k| ^ 4 ≤ |k| ^ 3 / 2 := by
    rw [pow_succ]; nlinarith [pow_nonneg hk0 3]
  have h3' : Real.log (1 + k) ≤ k - k ^ 2 / 2 + k ^ 3 / 3 + |k| ^ 4 / (1 - |k|) := by
    norm_num at h3
    have e : (-k) ^ 3 = -k ^ 3 := by ring
    rw [e] at h3
    linarith
  have hk3' : k ^ 3 ≤ |k| ^ 3 := by
    have := le_abs_self (k ^ 3); rwa [abs_pow] at this
  have hδk : 0 ≤ δ * k ^ 2 := mul_nonneg (hk0.trans hk) (sq_nonneg k)
  linarith

theorem prod_rpow_le {n : ℕ} (hn : 0 < n) (k : Fin n → ℝ) {δ : ℝ} (hδ : δ ≤ 1 / 4)
    (hk : ∀ i, |k i| ≤ δ) (hsum : ∑ i, k i = 0) :
    0 < ∏ i, (1 + k i) ∧
    (∏ i, (1 + k i)) ^ (1 / (n : ℝ)) ≤
      Real.exp (-(∑ i, k i ^ 2) * (1 / 2 - 2 * δ) / n) := by
  have hpos : ∀ i, 0 < 1 + k i := fun i => by
    have := (abs_le.1 (hk i)).1; linarith
  have hP : 0 < ∏ i, (1 + k i) := Finset.prod_pos fun i _ => hpos i
  refine ⟨hP, ?_⟩
  rw [Real.rpow_def_of_pos hP, Real.log_prod (fun i _ => (hpos i).ne')]
  apply Real.exp_le_exp.2
  have hs : ∑ i, Real.log (1 + k i) ≤ ∑ i, (k i - k i ^ 2 / 2 + 2 * δ * k i ^ 2) :=
    Finset.sum_le_sum fun i _ => log_one_add_le (hk i) (by linarith)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum, ← Finset.sum_div,
    ← Finset.mul_sum] at hs
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [mul_one_div, div_le_div_iff_of_pos_right hn']
  linarith

/-- The scalar core of the "Conclusion" of Theorem B. -/
theorem core_ineq {N Em c C δ τ D m : ℝ} (hN : 1 ≤ N) (hE : 0 ≤ Em) (hC : 0 ≤ C)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hsmall : δ * (|c| + C + 3 * Em / N) < Em / (2 * N) - c / 2)
    (hτl : δ ^ 2 ≤ τ) (hτu : τ ≤ N * δ ^ 2)
    (hD : D ≤ Real.exp (-τ * (1 / 2 - 2 * δ) / N))
    (hA : Em - c * τ / (2 * (1 - δ)) - C * δ ^ 3 ≤ m) :
    Em * D ≤ m ∧ (0 < τ → Em * D < m) := by
  have hN0 : 0 < N := by linarith
  set a := τ * (1 / 2 - 2 * δ) / N with ha
  have hτ0 : 0 ≤ τ := le_trans (sq_nonneg δ) hτl
  have ha0 : 0 ≤ a := by rw [ha]; exact div_nonneg (mul_nonneg hτ0 (by linarith)) hN0.le
  have hexp : Real.exp (-a) ≤ 1 - a + a ^ 2 := by
    have h1 : a + 1 ≤ Real.exp a := Real.add_one_le_exp a
    rw [Real.exp_neg]
    calc (Real.exp a)⁻¹ ≤ (1 + a)⁻¹ := inv_anti₀ (by linarith) (by linarith)
      _ ≤ 1 - a + a ^ 2 := by
        rw [inv_le_iff_one_le_mul₀' (by linarith)]
        nlinarith [pow_nonneg ha0 3]
  have hD' : Em * D ≤ Em * (1 - a + a ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hE
    refine hD.trans (le_trans (le_of_eq ?_) hexp)
    rw [ha]; ring_nf
  -- a ≤ τ/(2N) and a ≤ δ
  have ha1 : a ≤ τ / (2 * N) := by
    calc a ≤ (τ / 2) / N := div_le_div_of_nonneg_right (by nlinarith) hN0.le
      _ = τ / (2 * N) := by ring
  have ha2 : τ / (2 * N) ≤ δ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg hN0.le hδ0) (by linarith : (0:ℝ) ≤ 2 - δ)]
  have ha3 : Em * a ^ 2 ≤ Em * δ * (τ / (2 * N)) := by
    have : a ^ 2 ≤ δ * (τ / (2 * N)) := by
      rw [sq]; exact mul_le_mul (ha1.trans ha2) ha1 ha0 hδ0
    nlinarith
  have hP1 : c * τ / (2 * (1 - δ)) ≤ c * τ / 2 + |c| * δ * τ := by
    rw [div_le_iff₀ (by linarith)]
    have h0 : 0 ≤ δ * τ * (2 * |c| * (1 - δ) - c) :=
      mul_nonneg (mul_nonneg hδ0 hτ0) (by nlinarith [abs_nonneg c, le_abs_self c])
    nlinarith [h0]
  have hP2 : C * δ ^ 3 ≤ C * δ * τ := by
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hτl (mul_nonneg hC hδ0) |>.trans_eq (by ring)
  have hEa : Em * a = Em * τ / (2 * N) - 2 * (Em / N) * δ * τ := by rw [ha]; field_simp
  have hEN : Em * δ * (τ / (2 * N)) = (Em / N) * δ * τ / 2 := by field_simp
  have hEN0 : 0 ≤ Em / N * δ * τ := by positivity
  have hsum : c * τ / (2 * (1 - δ)) + C * δ ^ 3 + Em * a ^ 2 ≤
      c * τ / 2 + |c| * δ * τ + C * δ * τ + (Em / N) * δ * τ / 2 := by linarith
  have hgap : ∀ τ', 0 ≤ τ' → τ' * (δ * (|c| + C + 3 * Em / N)) ≤ τ' * (Em / (2 * N) - c / 2) →
      c * τ' / 2 + |c| * δ * τ' + C * δ * τ' + (Em / N) * δ * τ' / 2 + (Em / N) * δ * τ' / 2 ≤
        Em * τ' / (2 * N) - 2 * (Em / N) * δ * τ' := by
    intro τ' _ h
    have e : τ' * (δ * (|c| + C + 3 * Em / N)) = |c| * δ * τ' + C * δ * τ' + 3 * ((Em / N) * δ * τ') := by ring
    have e2 : τ' * (Em / (2 * N) - c / 2) = Em * τ' / (2 * N) - c * τ' / 2 := by ring
    rw [e, e2] at h
    linarith
  have hgapS : c * τ / 2 + |c| * δ * τ + C * δ * τ + (Em / N) * δ * τ / 2 + (Em / N) * δ * τ / 2 ≤
        Em * τ / (2 * N) - 2 * (Em / N) * δ * τ :=
    hgap τ hτ0 (mul_le_mul_of_nonneg_left hsmall.le hτ0)
  constructor
  · nlinarith
  · intro hτ
    have hlt := mul_lt_mul_of_pos_left hsmall hτ
    have e : τ * (δ * (|c| + C + 3 * Em / N)) = |c| * δ * τ + C * δ * τ + 3 * ((Em / N) * δ * τ) := by ring
    have e2 : τ * (Em / (2 * N) - c / 2) = Em * τ / (2 * N) - c * τ / 2 := by ring
    rw [e, e2] at hlt
    nlinarith

end LatticeQuantizer
