import LatticeQuantizer.Radial

/-!
# Theorem A: integral steps (step 4's one-dimensional integral, step 5's halving, step 6's slab)

* `integral_ramp_le`, `integral_step4`: `∫₀¹ s^(n-1) f(s) ds ≤ A²/(2c)` when
  `0 ≤ f(s) ≤ max(A - (1-s)c, 0)` (step 4).
* `faceIntegral_reflect`, `faceIntegral_half`: `F_v` is symmetric about `v/2`, so
  `∫_{F_v} max(t,0)² = ½ ∫_{F_v} t²` for `t = ⟪p - v/2, K v⟫` (step 5).
* `measure_slab_le`: a measurable subset of a ball of radius `r` inside a slab of width `ε`
  has measure `≤ 4 ε μ(B(0,2r)) / r` (step 6; proved by packing disjoint translates, no
  coordinates; the constant differs from the written proof's `ω_{n-2} R^(n-2)`, which is harmless since
  Theorem A is used only with *some* constant `C`).
* `minNorm_pos`: `λ > 0`.
-/

open MeasureTheory
open scoped RealInnerProductSpace Pointwise

noncomputable section

namespace LatticeQuantizer


/-- `∫₀¹ max(A - (1-s)c, 0) ds ≤ A²/(2c)` for `A ≥ 0`, `c > 0`. -/
theorem integral_ramp_le {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    ∫ s in (0 : ℝ)..1, max (A - (1 - s) * c) 0 ≤ A ^ 2 / (2 * c) := by
  have hcont : Continuous fun s : ℝ => max (A - (1 - s) * c) 0 := by fun_prop
  have hlin : ∀ a b : ℝ, ∫ s in a..b, (A - (1 - s) * c) = (A - c) * (b - a) + c * (b ^ 2 - a ^ 2) / 2 := by
    intro a b
    have : (fun s : ℝ => A - (1 - s) * c) = fun s => (A - c) + c * s := by ext s; ring
    rw [this, intervalIntegral.integral_add (f := fun _ => A - c) (g := fun s => c * s)
      (continuous_const.intervalIntegrable _ _)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
    ring
  by_cases hAc : A ≤ c
  · set s0 := 1 - A / c with hs0
    have hs00 : 0 ≤ s0 := by rw [hs0, sub_nonneg, div_le_one hc]; exact hAc
    have hs01 : s0 ≤ 1 := by rw [hs0]; have := div_nonneg hA hc.le; linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := s0)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have h1 : ∫ s in (0 : ℝ)..s0, max (A - (1 - s) * c) 0 = ∫ s in (0 : ℝ)..s0, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hs00] at hs
      have : s * c ≤ s0 * c := mul_le_mul_of_nonneg_right hs.2 hc.le
      have e : s0 * c = c - A := by rw [hs0]; field_simp
      rw [max_eq_right]; nlinarith
    have h2 : ∫ s in s0..1, max (A - (1 - s) * c) 0 = ∫ s in s0..1, (A - (1 - s) * c) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hs01] at hs
      have : s0 * c ≤ s * c := mul_le_mul_of_nonneg_right hs.1 hc.le
      have e : s0 * c = c - A := by rw [hs0]; field_simp
      rw [max_eq_left]; nlinarith
    rw [h1, h2, intervalIntegral.integral_zero, zero_add, hlin]
    rw [hs0]; field_simp; ring_nf; nlinarith [sq_nonneg A]
  · push Not at hAc
    have h2 : ∫ s in (0 : ℝ)..1, max (A - (1 - s) * c) 0 = ∫ s in (0 : ℝ)..1, (A - (1 - s) * c) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      rw [max_eq_left]; nlinarith [hs.1, hs.2]
    rw [h2, hlin, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (A - c)]

/-- Step 4's one-dimensional integral. -/
theorem integral_step4 (n : ℕ) {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (f : ℝ → ℝ) (hf : Continuous f)
    (hf0 : ∀ s, 0 ≤ f s) (hfle : ∀ s ∈ Set.Icc (0 : ℝ) 1, f s ≤ max (A - (1 - s) * c) 0) :
    ∫ s in (0 : ℝ)..1, s ^ (n - 1) * f s ≤ A ^ 2 / (2 * c) := by
  refine le_trans ?_ (integral_ramp_le hA hc)
  refine intervalIntegral.integral_mono_on zero_le_one
    (((continuous_pow _).mul hf).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun s : ℝ => max (A - (1 - s) * c) 0).intervalIntegrable _ _) fun s hs => ?_
  calc s ^ (n - 1) * f s ≤ 1 * f s :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hs.1 hs.2) (hf0 s)
    _ = f s := one_mul _
    _ ≤ _ := hfle s hs


/-- **Slab bound.** In a finite-dimensional inner product space with an additive Haar measure,
a measurable subset of the ball of radius `r` lying in a slab `{α ≤ ⟪y, u⟫ ≤ α + ε}` (`‖u‖ = 1`)
has measure at most `4 ε μ(B(0, 2r)) / r`. Proof by packing translates of the set along `u`. -/
theorem measure_slab_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (μ : Measure F)
    [μ.IsAddHaarMeasure] {u : F} (hu : ‖u‖ = 1) {r α ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    {A : Set F} (hA : MeasurableSet A) (hAr : A ⊆ Metric.closedBall 0 r)
    (hAs : ∀ y ∈ A, α ≤ ⟪y, u⟫ ∧ ⟪y, u⟫ ≤ α + ε) :
    μ.real A ≤ 4 * ε * μ.real (Metric.closedBall (0 : F) (2 * r)) / r := by
  have hB : μ (Metric.closedBall (0 : F) (2 * r)) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hAB : μ.real A ≤ μ.real (Metric.closedBall (0 : F) (2 * r)) :=
    measureReal_mono (hAr.trans (Metric.closedBall_subset_closedBall (by linarith))) hB
  have hB0 : 0 ≤ μ.real (Metric.closedBall (0 : F) (2 * r)) := measureReal_nonneg
  by_cases hsmall : r < 4 * ε
  · calc μ.real A ≤ μ.real (Metric.closedBall (0 : F) (2 * r)) := hAB
      _ ≤ 4 * ε * μ.real (Metric.closedBall (0 : F) (2 * r)) / r := by
        rw [le_div_iff₀ hr]; nlinarith
  push Not at hsmall
  set N := ⌊r / (2 * ε)⌋₊ with hN
  have hN1 : r / (2 * ε) < N + 1 := Nat.lt_floor_add_one _
  have hNle : (N : ℝ) ≤ r / (2 * ε) := Nat.floor_le (by positivity)
  have hNr : (N : ℝ) * (2 * ε) ≤ r := by rwa [le_div_iff₀ (by positivity)] at hNle
  have hNlow : r / (4 * ε) ≤ N := by
    have : r / (2 * ε) - 1 ≥ r / (4 * ε) := by
      rw [ge_iff_le, div_le_iff₀ (by positivity)]
      have e : (r / (2 * ε) - 1) * (4 * ε) = 2 * r - 4 * ε := by field_simp; ring
      rw [e]; linarith
    linarith
  set T : ℕ → Set F := fun k => ((k : ℝ) * (2 * ε)) • u +ᵥ A
  have hT : ∀ k, μ (T k) = μ A := fun k => measure_vadd _ _ _
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range N)) T := by
    intro k _ l _ hkl
    rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨a, ha, rfl⟩ ⟨a', ha', hy⟩
    simp only [vadd_eq_add] at hy
    have h1 := hAs a ha
    have h2 := hAs a' ha'
    have e : ⟪((l : ℝ) * (2 * ε)) • u + a', u⟫ = ⟪((k : ℝ) * (2 * ε)) • u + a, u⟫ := by rw [hy]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu] at e
    rcases lt_or_gt_of_ne hkl with h | h
    · have : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
      nlinarith
    · have : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
      nlinarith
  have hsub : (⋃ k ∈ Finset.range N, T k) ⊆ Metric.closedBall (0 : F) (2 * r) := by
    simp only [Set.iUnion_subset_iff]
    rintro k hk _ ⟨a, ha, rfl⟩
    have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.1 hk
    have ha' := hAr ha
    rw [Metric.mem_closedBall, dist_zero_right] at ha' ⊢
    simp only [vadd_eq_add]
    calc ‖((k : ℝ) * (2 * ε)) • u + a‖ ≤ ‖((k : ℝ) * (2 * ε)) • u‖ + ‖a‖ := norm_add_le _ _
      _ = (k : ℝ) * (2 * ε) + ‖a‖ := by
          rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)]
      _ ≤ 2 * r := by nlinarith
  have hmeas : μ (⋃ k ∈ Finset.range N, T k) = N * μ A := by
    rw [measure_biUnion_finset hdisj fun k _ => hA.const_vadd _]
    simp [hT]
  have hle : (N : ℝ) * μ.real A ≤ μ.real (Metric.closedBall (0 : F) (2 * r)) := by
    have := measureReal_mono hsub hB
    rw [measureReal_def, hmeas, ENNReal.toReal_mul] at this
    simpa [measureReal_def] using this
  have hA0 : 0 ≤ μ.real A := measureReal_nonneg
  rw [le_div_iff₀ hr]
  have : r / (4 * ε) * μ.real A ≤ N * μ.real A := mul_le_mul_of_nonneg_right hNlow hA0
  have e : r / (4 * ε) * μ.real A * (4 * ε) = r * μ.real A := by field_simp
  nlinarith

variable {n : ℕ} (b : Module.Basis (Fin n) ℝ (E n))

theorem mem_faceSet_neg {v : E n} (hv : v ∈ lattice b) {y : (ℝ ∙ v)ᗮ} (hy : y ∈ faceSet b v) :
    -y ∈ faceSet b v := by
  have hyv := Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2
  have hp : (2⁻¹ : ℝ) • v + (y : E n) ∈ face b v := by
    refine ⟨hy, ?_⟩
    show 2 * ⟪(2⁻¹ : ℝ) • v + (y : E n), v⟫ = ‖v‖ ^ 2
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm v (y : E n), hyv]
    ring
  have := (face_symm b hv hp).1
  show (2⁻¹ : ℝ) • v + ((-y : (ℝ ∙ v)ᗮ) : E n) ∈ voronoi b
  convert this using 1
  simp only [Submodule.coe_neg]
  module

/-- `F_v` is symmetric about `v/2`: `∫_{F_v} f = ∫_{F_v} f(v - ·)`. -/
theorem faceIntegral_reflect {v : E n} (hv : v ∈ lattice b) (f : E n → ℝ) :
    faceIntegral b v f = faceIntegral b v (fun p => f (v - p)) := by
  have hpre : (fun y : (ℝ ∙ v)ᗮ => -y) ⁻¹' faceSet b v = faceSet b v := by
    ext y
    simp only [Set.mem_preimage]
    exact ⟨fun h => by simpa using mem_faceSet_neg b hv h, fun h => mem_faceSet_neg b hv h⟩
  have h := (Measure.measurePreserving_neg (volume : Measure (ℝ ∙ v)ᗮ)).setIntegral_preimage_emb
    (Homeomorph.neg (ℝ ∙ v)ᗮ).measurableEmbedding
    (fun y : (ℝ ∙ v)ᗮ => f ((2⁻¹ : ℝ) • v + (y : E n))) (faceSet b v)
  rw [hpre] at h
  show ∫ y in faceSet b v, _ = ∫ y in faceSet b v, _
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [Submodule.coe_neg]
  congr 1
  module

/-- **Step 5, halving.** `2 ∫_{F_v} max(⟪p - v/2, K v⟫, 0)² = ∫_{F_v} ⟪p - v/2, K v⟫²`. -/
theorem faceIntegral_half {v : E n} (hv : v ∈ lattice b) (K : E n →L[ℝ] E n) :
    2 * faceIntegral b v (fun p => max ⟪p - (2⁻¹ : ℝ) • v, K v⟫ 0 ^ 2) =
      faceIntegral b v (fun p => ⟪p - (2⁻¹ : ℝ) • v, K v⟫ ^ 2) := by
  have hc : Continuous fun p : E n => max ⟪p - (2⁻¹ : ℝ) • v, K v⟫ 0 ^ 2 := by fun_prop
  have hc' : Continuous fun p : E n => max (-⟪p - (2⁻¹ : ℝ) • v, K v⟫) 0 ^ 2 := by fun_prop
  have hr := faceIntegral_reflect b hv (fun p => max ⟪p - (2⁻¹ : ℝ) • v, K v⟫ 0 ^ 2)
  have e : (fun p : E n => max ⟪v - p - (2⁻¹ : ℝ) • v, K v⟫ 0 ^ 2) =
      fun p => max (-⟪p - (2⁻¹ : ℝ) • v, K v⟫) 0 ^ 2 := by
    ext p
    congr 2
    rw [← inner_neg_left]; congr 1; module
  rw [e] at hr
  rw [two_mul]
  nth_rewrite 2 [hr]
  rw [← faceIntegral_add b v hc hc']
  congr 1; ext p
  rcases le_total 0 ⟪p - (2⁻¹ : ℝ) • v, K v⟫ with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- A nonzero lattice vector has norm at least `1/‖(b.equivFunL : E n →L[ℝ] (Fin n → ℝ))‖`. -/
theorem norm_ge_of_mem_lattice {z : E n} (hz : z ∈ lattice b) (hz0 : z ≠ 0) :
    1 ≤ ‖(b.equivFunL : E n →L[ℝ] (Fin n → ℝ))‖ * ‖z‖ := by
  have hint : ∀ i, ∃ k : ℤ, b.repr z i = k := fun i => by
    have := (b.mem_span_iff_repr_mem ℤ z).1 hz i
    obtain ⟨k, hk⟩ := this
    exact ⟨k, hk.symm⟩
  have hne : ∃ i, b.repr z i ≠ 0 := by
    by_contra h
    push Not at h
    apply hz0
    exact b.repr.injective (by ext i; simp [h i])
  obtain ⟨i, hi⟩ := hne
  obtain ⟨k, hk⟩ := hint i
  have hk1 : 1 ≤ |b.repr z i| := by
    rw [hk]
    have : k ≠ 0 := by rintro rfl; simp at hk; exact hi hk
    exact_mod_cast Int.one_le_abs this
  calc (1 : ℝ) ≤ |b.repr z i| := hk1
    _ = ‖(b.equivFunL : E n →L[ℝ] (Fin n → ℝ)) z i‖ := by simp [Real.norm_eq_abs]
    _ ≤ ‖(b.equivFunL : E n →L[ℝ] (Fin n → ℝ)) z‖ := norm_le_pi_norm _ i
    _ ≤ ‖(b.equivFunL : E n →L[ℝ] (Fin n → ℝ))‖ * ‖z‖ :=
        (b.equivFunL : E n →L[ℝ] (Fin n → ℝ)).le_opNorm z

theorem minNorm_pos (hn : 1 ≤ n) : 0 < minNorm b := by
  have hc : 0 < ‖(b.equivFunL : E n →L[ℝ] (Fin n → ℝ))‖ := by
    by_contra h
    push Not at h
    have hz : b ⟨0, by omega⟩ ∈ lattice b := Submodule.subset_span ⟨_, rfl⟩
    have := norm_ge_of_mem_lattice b hz (b.ne_zero _)
    nlinarith [norm_nonneg (b ⟨0, by omega⟩), norm_nonneg (b.equivFunL : E n →L[ℝ] (Fin n → ℝ))]
  have hne : {r : ℝ | ∃ z ∈ lattice b, z ≠ 0 ∧ r = ‖z‖ ^ 2}.Nonempty :=
    ⟨_, b ⟨0, by omega⟩, Submodule.subset_span ⟨_, rfl⟩, b.ne_zero _, rfl⟩
  have hlow : ∀ r ∈ {r : ℝ | ∃ z ∈ lattice b, z ≠ 0 ∧ r = ‖z‖ ^ 2}, (1 / ‖(b.equivFunL : E n →L[ℝ] (Fin n → ℝ))‖) ^ 2 ≤ r := by
    rintro r ⟨z, hz, hz0, rfl⟩
    have h1 := norm_ge_of_mem_lattice b hz hz0
    have : 1 / ‖(b.equivFunL : E n →L[ℝ] (Fin n → ℝ))‖ ≤ ‖z‖ := by rw [div_le_iff₀ hc]; linarith
    exact pow_le_pow_left₀ (by positivity) this 2
  exact lt_of_lt_of_le (by positivity) (le_csInf hne hlow)

end LatticeQuantizer
