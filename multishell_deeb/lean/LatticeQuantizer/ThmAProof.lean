import LatticeQuantizer.ThmAParts

/-!
# Theorem A, assuming formula (2) (`RadialFormula`)

Steps 3–6 of the written proof of Theorem A: the diagonal terms (`diag_bound`), the off-diagonal
terms (`offdiag_bound`, parallel case and slab case), and the final summation `thmA_of_radial`.
Consequently `main_of_radial'`: strict local minimality from the symmetry hypothesis, formula (2)
and inequality (5).
-/
open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace LatticeQuantizer
variable {n : ℕ} (b : Module.Basis (Fin n) ℝ (E n))

theorem continuous_gz (Q : E n →L[ℝ] E n) (z : E n) : Continuous (gz Q z) := by
  unfold gz qf; fun_prop

/-- The radial integral `∫₀¹ s^(n-1) max(g_z(s p), 0) ds` of step 4. -/
def radInt (K : E n →L[ℝ] E n) (z p : E n) : ℝ :=
  ∫ s in (0 : ℝ)..1, s ^ (n - 1) * max (gz (1 + K) z (s • p)) 0

theorem radInt_nonneg (K : E n →L[ℝ] E n) (z p : E n) : 0 ≤ radInt K z p :=
  intervalIntegral.integral_nonneg zero_le_one fun s hs =>
    mul_nonneg (pow_nonneg hs.1 _) (le_max_right _ _)

theorem radInt_le {K : E n →L[ℝ] E n} (hK : IsSym K) {z : E n} (hqz : 0 < qf (1 + K) z) (p : E n) :
    radInt K z p ≤ max (gz (1 + K) z p) 0 ^ 2 / (2 * qf (1 + K) z) :=
  integral_step4 n (le_max_right _ _) hqz _
    ((continuous_gz _ z).comp (continuous_id.smul continuous_const) |>.max continuous_const)
    (fun s => le_max_right _ _)
    (fun s hs => step4_pointwise (isSym_one_add hK) z p hs.1 hs.2 hqz.le)

theorem faceIntegral_mono (z : E n) {f g : E n → ℝ} (hf : ∀ p, 0 ≤ f p) (hg : Continuous g)
    (hfg : ∀ p, f p ≤ g p) : faceIntegral b z f ≤ faceIntegral b z g :=
  integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => hf _)
    (integrableOn_faceSet b z hg) (Filter.Eventually.of_forall fun y => hfg _)

theorem faceIntegral_nonneg (z : E n) {f : E n → ℝ} (hf : ∀ p, 0 ≤ f p) :
    0 ≤ faceIntegral b z f :=
  integral_nonneg fun y => hf _

theorem faceIntegral_radInt_le {K : E n →L[ℝ] E n} (hK : IsSym K) {z : E n}
    (hqz : 0 < qf (1 + K) z) (v : E n) :
    faceIntegral b v (radInt K z) ≤
      faceIntegral b v (fun p => max (gz (1 + K) z p) 0 ^ 2) / (2 * qf (1 + K) z) := by
  rw [div_eq_inv_mul, ← faceIntegral_const_mul]
  refine faceIntegral_mono b v (radInt_nonneg K z) (by
    exact continuous_const.mul (((continuous_gz _ z).max continuous_const).pow 2)) fun p => ?_
  rw [← div_eq_inv_mul]; exact radInt_le hK hqz p

/-- **Step 5**: the diagonal term `z = v`. -/
theorem diag_bound {v : E n} (hv : v ∈ lattice b) (hv0 : v ≠ 0) {K : E n →L[ℝ] E n} (hK : IsSym K)
    (hKn : ‖K‖ ≤ 1 / 2) :
    ‖v‖ / 2 * faceIntegral b v (radInt K v) ≤
      ‖v‖⁻¹ * faceIntegral b v (fun p => ⟪p - (2⁻¹ : ℝ) • v, K v⟫ ^ 2) / (2 * (1 - ‖K‖)) := by
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hq := qf_one_add_ge K v
  have hqpos : 0 < qf (1 + K) v := lt_of_lt_of_le (by nlinarith) hq
  have h1 := faceIntegral_radInt_le b hK hqpos v
  have h2 : faceIntegral b v (fun p => max (gz (1 + K) v p) 0 ^ 2) =
      4 * faceIntegral b v (fun p => max ⟪p - (2⁻¹ : ℝ) • v, K v⟫ 0 ^ 2) := by
    rw [← faceIntegral_const_mul]
    refine faceIntegral_congr b v fun y => ?_
    have hy := Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2
    have hbis : (2⁻¹ : ℝ) • v + (y : E n) ∈ bisector v := by
      show 2 * ⟪(2⁻¹ : ℝ) • v + (y : E n), v⟫ = ‖v‖ ^ 2
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        real_inner_comm v (y : E n), hy]
      ring
    rw [gz_on_bisector hK hbis]
    rcases le_total 0 ⟪(2⁻¹ : ℝ) • v + (y : E n) - (2⁻¹ : ℝ) • v, K v⟫ with h | h
    · rw [max_eq_left (by linarith), max_eq_left h]; ring
    · rw [max_eq_right (by linarith), max_eq_right h]; ring
  rw [h2] at h1
  have h3 := faceIntegral_half b hv K
  have hT0 : 0 ≤ faceIntegral b v (fun p => ⟪p - (2⁻¹ : ℝ) • v, K v⟫ ^ 2) :=
    faceIntegral_nonneg b v fun p => sq_nonneg _
  set T := faceIntegral b v (fun p => ⟪p - (2⁻¹ : ℝ) • v, K v⟫ ^ 2)
  set M := faceIntegral b v (fun p => max ⟪p - (2⁻¹ : ℝ) • v, K v⟫ 0 ^ 2)
  -- `‖v‖/2 · FI ≤ ‖v‖/2 · 2T/(2Q) = ‖v‖ T / (2Q) ≤ T / (2 (1-δ) ‖v‖)`
  have hδ : 0 < 1 - ‖K‖ := by linarith
  calc ‖v‖ / 2 * faceIntegral b v (radInt K v) ≤ ‖v‖ / 2 * (4 * M / (2 * qf (1 + K) v)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ‖v‖ * T / (2 * qf (1 + K) v) := by rw [← h3]; field_simp; ring
    _ ≤ ‖v‖ * T / (2 * ((1 - ‖K‖) * ‖v‖ ^ 2)) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        linarith
    _ = ‖v‖⁻¹ * T / (2 * (1 - ‖K‖)) := by field_simp

theorem isClosed_faceSet (z : E n) : IsClosed (faceSet b z) := (isCompact_faceSet b z).isClosed

theorem faceIntegral_mono_on (z : E n) {f g : E n → ℝ} (hf : ∀ p, 0 ≤ f p) (hg : Continuous g)
    (hfg : ∀ y ∈ faceSet b z, f ((2⁻¹ : ℝ) • z + (y : E n)) ≤ g ((2⁻¹ : ℝ) • z + (y : E n))) :
    faceIntegral b z f ≤ faceIntegral b z g :=
  integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => hf _)
    (integrableOn_faceSet b z hg)
    ((ae_restrict_iff' (isClosed_faceSet b z).measurableSet).2 (Filter.Eventually.of_forall hfg))

theorem norm_le_of_faceSet {R : ℝ} (hRV : ∀ x ∈ voronoi b, ‖x‖ ≤ R) {v : E n} {y : (ℝ ∙ v)ᗮ}
    (hy : y ∈ faceSet b v) : ‖(y : E n)‖ ≤ R := by
  have hyv := Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2
  have h1 := hRV _ hy
  have h2 : ‖(y : E n)‖ ^ 2 ≤ ‖(2⁻¹ : ℝ) • v + (y : E n)‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, hyv]; nlinarith [sq_nonneg ‖(2⁻¹ : ℝ) • v‖]
  exact le_trans (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 h2) h1

/-- Pointwise facts of step 6 on `F_v`: `g_z(p) ≤ -t + 8Rδ‖z‖` with `t ≥ 0`. -/
theorem step6_pointwise {R : ℝ} (hRV : ∀ x ∈ voronoi b, ‖x‖ ≤ R) {K : E n →L[ℝ] E n}
    (hK : IsSym K) {z p : E n} (hz : z ∈ lattice b) (hz6 : ‖z‖ < 6 * R) (hp : p ∈ voronoi b) :
    gz (1 + K) z p ≤ -(‖z‖ ^ 2 - 2 * ⟪p, z⟫) + 8 * R * ‖K‖ * ‖z‖ ∧ 0 ≤ ‖z‖ ^ 2 - 2 * ⟪p, z⟫ := by
  refine ⟨?_, t_nonneg b hp hz⟩
  rw [gz_decomp hK]
  have h1 := (abs_le.1 (step6_bound K (hRV p hp) z)).2
  have h2 : ‖K‖ * (2 * R + ‖z‖) * ‖z‖ ≤ 8 * R * ‖K‖ * ‖z‖ := by
    have : 2 * R + ‖z‖ ≤ 8 * R := by linarith
    have := mul_le_mul_of_nonneg_left this (norm_nonneg K)
    nlinarith [norm_nonneg z]
  linarith

theorem offdiag_bound (hn : 1 ≤ n) {R : ℝ} (hR0 : 0 < R) (hRV : ∀ x ∈ voronoi b, ‖x‖ ≤ R)
    (z v : E n) : ∃ D ≥ 0, z ∈ lattice b → z ≠ 0 → ‖z‖ < 6 * R → v ∈ lattice b → v ≠ 0 → z ≠ v →
      ∀ K : E n →L[ℝ] E n, IsSym K → ‖K‖ ≤ 1 / 2 → ‖K‖ ≤ minNorm b / (49 * R ^ 2) →
        ‖v‖ / 2 * faceIntegral b v (radInt K z) ≤ D * ‖K‖ ^ 3 := by
  by_cases hpar : ∃ c : ℝ, z = c • v
  · refine ⟨0, le_rfl, fun hz hz0 hz6 hv hv0 hzv K hK hK1 hKl => ?_⟩
    obtain ⟨c, rfl⟩ := hpar
    have hc0 : c ≠ 0 := by rintro rfl; simp at hz0
    have hc1 : c ≠ 1 := by rintro rfl; simp at hzv
    have hq := qf_one_add_ge K (c • v)
    have hzpos : 0 < ‖c • v‖ := norm_pos_iff.2 hz0
    have hqpos : 0 < qf (1 + K) (c • v) := lt_of_lt_of_le (by nlinarith) hq
    have hl := minNorm_pos b hn
    have h0 : faceIntegral b v (radInt K (c • v)) ≤ faceIntegral b v (fun _ => 0) := by
      refine faceIntegral_mono_on b v (radInt_nonneg K _) continuous_const fun y hy => ?_
      refine (radInt_le hK hqpos _).trans (le_of_eq ?_)
      have hyv := Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2
      have hp : (2⁻¹ : ℝ) • v + (y : E n) ∈ face b v := by
        refine ⟨hy, ?_⟩
        show 2 * ⟪(2⁻¹ : ℝ) • v + (y : E n), v⟫ = ‖v‖ ^ 2
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          real_inner_comm v (y : E n), hyv]
        ring
      have ht := step6_parallel b hv hv0 hp hc0 hc1 hz
      have hg := (step6_pointwise b hRV hK hz hz6 hp.1).1
      have h48 : 8 * R * ‖K‖ * ‖c • v‖ ≤ minNorm b := by
        have e1 : 8 * R * ‖K‖ * ‖c • v‖ ≤ 48 * R ^ 2 * ‖K‖ := by
          have := mul_le_mul_of_nonneg_left hz6.le (by positivity : (0 : ℝ) ≤ 8 * R * ‖K‖)
          calc 8 * R * ‖K‖ * ‖c • v‖ ≤ 8 * R * ‖K‖ * (6 * R) := this
            _ = 48 * R ^ 2 * ‖K‖ := by ring
        have e2 : 48 * R ^ 2 * ‖K‖ ≤ 48 * R ^ 2 * (minNorm b / (49 * R ^ 2)) :=
          mul_le_mul_of_nonneg_left hKl (by positivity)
        have e3 : 48 * R ^ 2 * (minNorm b / (49 * R ^ 2)) ≤ minNorm b := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
        linarith
      rw [max_eq_right (by linarith)]; simp
    have : faceIntegral b v (fun _ => (0 : ℝ)) = 0 := by simp [faceIntegral]
    rw [this] at h0
    have := faceIntegral_nonneg b v (radInt_nonneg K (c • v))
    have : faceIntegral b v (radInt K (c • v)) = 0 := le_antisymm h0 this
    rw [this]; simp
  · push Not at hpar
    set w : E n := z - (⟪v, z⟫ / ‖v‖ ^ 2) • v with hw
    have hw0 : w ≠ 0 := fun h => hpar (⟪v, z⟫ / ‖v‖ ^ 2) (by rw [← sub_eq_zero]; exact h)
    have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    set Bvol := (volume : Measure (ℝ ∙ v)ᗮ).real (Metric.closedBall 0 (2 * R)) with hBvol
    have hB0 : 0 ≤ Bvol := measureReal_nonneg
    refine ⟨‖v‖ / 2 * (64 * R ^ 2) * (16 * ‖z‖ * Bvol / ‖w‖), by positivity,
      fun hz hz0 hz6 hv hv0 hzv K hK hK1 hKl => ?_⟩
    have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hwv : ⟪v, w⟫ = 0 := by
      rw [hw, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp; ring
    have hwmem : w ∈ (ℝ ∙ v)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.2 hwv
    set δ := ‖K‖ with hδ
    have hδ0 : 0 ≤ δ := norm_nonneg K
    have hq := qf_one_add_ge K z
    have hq2 : ‖z‖ ^ 2 ≤ 2 * qf (1 + K) z := by nlinarith
    have hqpos : 0 < qf (1 + K) z := by nlinarith
    have h1 := faceIntegral_radInt_le b hK hqpos v
    set c8 := 8 * R * δ * ‖z‖ with hc8
    have hc80 : 0 ≤ c8 := by positivity
    -- pointwise: on `F_v`, `max(g_z, 0) ≤ c8`, and `g_z ≤ 0` unless `t ≤ c8`
    have hpt : ∀ y ∈ faceSet b v,
        gz (1 + K) z ((2⁻¹ : ℝ) • v + (y : E n)) ≤
          -(‖z‖ ^ 2 - 2 * ⟪(2⁻¹ : ℝ) • v + (y : E n), z⟫) + c8 ∧
        0 ≤ ‖z‖ ^ 2 - 2 * ⟪(2⁻¹ : ℝ) • v + (y : E n), z⟫ := fun y hy => by
      have := step6_pointwise b hRV hK hz hz6 hy
      rw [hc8]; exact this
    have hM : faceIntegral b v (fun p => max (gz (1 + K) z p) 0 ^ 2) ≤
        c8 ^ 2 * (4 * (4 * R * δ * ‖z‖ / ‖w‖) * Bvol / R) := by
      rcases hδ0.eq_or_lt with hδz | hδpos
      · have h0 : faceIntegral b v (fun p => max (gz (1 + K) z p) 0 ^ 2) ≤
            faceIntegral b v (fun _ => 0) := by
          refine faceIntegral_mono_on b v (fun p => sq_nonneg _) continuous_const fun y hy => ?_
          have := hpt y hy
          rw [hc8, ← hδz] at this
          rw [max_eq_right (by linarith)]; simp
        have e : faceIntegral b v (fun _ => (0 : ℝ)) = 0 := by simp [faceIntegral]
        rw [e] at h0
        rw [hc8, ← hδz]; simpa using h0
      · set ε := 4 * R * δ * ‖z‖ / ‖w‖ with hε
        have hεpos : 0 < ε := by positivity
        set u : (ℝ ∙ v)ᗮ := ⟨‖w‖⁻¹ • w, Submodule.smul_mem _ _ hwmem⟩ with hu
        have hu1 : ‖u‖ = 1 := by
          rw [Submodule.coe_norm]
          show ‖‖w‖⁻¹ • w‖ = 1
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwpos.ne']
        set κ := ‖z‖ ^ 2 - ⟪v, z⟫ with hκ
        have ht_eq : ∀ y : (ℝ ∙ v)ᗮ, ‖z‖ ^ 2 - 2 * ⟪(2⁻¹ : ℝ) • v + (y : E n), z⟫ =
            κ - 2 * ‖w‖ * ⟪y, u⟫ := fun y => by
          have hyv := Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2
          have e1 : ⟪(y : E n), z⟫ = ⟪(y : E n), w⟫ := by
            rw [hw, inner_sub_right, real_inner_smul_right, real_inner_comm v (y : E n), hyv]
            ring
          have e2 : ⟪y, u⟫ = ‖w‖⁻¹ * ⟪(y : E n), w⟫ := by
            rw [Submodule.coe_inner]; show ⟪(y : E n), ‖w‖⁻¹ • w⟫ = _
            rw [real_inner_smul_right]
          rw [inner_add_left, real_inner_smul_left, e1, e2, hκ]
          field_simp; ring
        set A : Set (ℝ ∙ v)ᗮ := faceSet b v ∩
          {y | ‖z‖ ^ 2 - 2 * ⟪(2⁻¹ : ℝ) • v + (y : E n), z⟫ ≤ c8} with hA
        have hAc : IsClosed A := (isClosed_faceSet b v).inter
          (isClosed_le (by fun_prop) continuous_const)
        have hAr : A ⊆ Metric.closedBall 0 R := fun y hy => by
          rw [Metric.mem_closedBall, dist_zero_right, Submodule.coe_norm]
          exact norm_le_of_faceSet b hRV hy.1
        have hAs : ∀ y ∈ A, (κ - c8) / (2 * ‖w‖) ≤ ⟪y, u⟫ ∧
            ⟪y, u⟫ ≤ (κ - c8) / (2 * ‖w‖) + ε := fun y hy => by
          have h0 := (hpt y hy.1).2
          have h8 := hy.2
          simp only [Set.mem_setOf_eq] at h8
          rw [ht_eq] at h0 h8
          constructor
          · rw [div_le_iff₀ (by positivity)]; linarith
          · have e : (κ - c8) / (2 * ‖w‖) + ε = κ / (2 * ‖w‖) := by
              rw [hε, hc8]; field_simp; ring
            rw [e, le_div_iff₀ (by positivity)]; linarith
        have hslab := measure_slab_le (volume : Measure (ℝ ∙ v)ᗮ) hu1 hR0 hεpos
          hAc.measurableSet hAr hAs
        -- integral bound by `c8² · 1_A`
        have hint : faceIntegral b v (fun p => max (gz (1 + K) z p) 0 ^ 2) ≤
            ∫ y in faceSet b v, A.indicator (fun _ => c8 ^ 2) y := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => sq_nonneg _) ?_ ?_
          · exact (integrableOn_const (isCompact_faceSet b v).measure_lt_top.ne).indicator
              hAc.measurableSet
          · refine (ae_restrict_iff' (isClosed_faceSet b v).measurableSet).2
              (Filter.Eventually.of_forall fun y hy => ?_)
            obtain ⟨hg, ht⟩ := hpt y hy
            by_cases hyA : y ∈ A
            · rw [Set.indicator_of_mem hyA]
              have hm : max (gz (1 + K) z ((2⁻¹ : ℝ) • v + (y : E n))) 0 ≤ c8 :=
                max_le (by linarith) hc80
              exact pow_le_pow_left₀ (le_max_right _ _) hm 2
            · rw [Set.indicator_of_notMem hyA]
              have : c8 < ‖z‖ ^ 2 - 2 * ⟪(2⁻¹ : ℝ) • v + (y : E n), z⟫ := by
                by_contra hcon; push Not at hcon; exact hyA ⟨hy, hcon⟩
              show max (gz (1 + K) z ((2⁻¹ : ℝ) • v + (y : E n))) 0 ^ 2 ≤ 0
              rw [max_eq_right (by linarith)]; simp
        rw [setIntegral_indicator hAc.measurableSet, setIntegral_const, smul_eq_mul,
          Set.inter_eq_right.2 Set.inter_subset_left] at hint
        calc _ ≤ _ := hint
          _ = c8 ^ 2 * (volume : Measure (ℝ ∙ v)ᗮ).real A := by ring
          _ ≤ c8 ^ 2 * (4 * ε * Bvol / R) := mul_le_mul_of_nonneg_left hslab (sq_nonneg _)
    -- combine
    have hFI0 : 0 ≤ faceIntegral b v (fun p => max (gz (1 + K) z p) 0 ^ 2) :=
      faceIntegral_nonneg b v fun p => sq_nonneg _
    calc ‖v‖ / 2 * faceIntegral b v (radInt K z)
        ≤ ‖v‖ / 2 * (faceIntegral b v (fun p => max (gz (1 + K) z p) 0 ^ 2) /
            (2 * qf (1 + K) z)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ‖v‖ / 2 * (faceIntegral b v (fun p => max (gz (1 + K) z p) 0 ^ 2) / ‖z‖ ^ 2) := by
          gcongr
      _ ≤ ‖v‖ / 2 * (c8 ^ 2 * (4 * (4 * R * δ * ‖z‖ / ‖w‖) * Bvol / R) / ‖z‖ ^ 2) := by
          gcongr
      _ = ‖v‖ / 2 * (64 * R ^ 2) * (16 * ‖z‖ * Bvol / ‖w‖) * δ ^ 3 := by
          rw [hc8]; field_simp; ring

theorem coveringRadius_le {R : ℝ} (hRV : ∀ x ∈ voronoi b, ‖x‖ ≤ R) : coveringRadius b ≤ R :=
  csSup_le ⟨_, 0, zero_mem_voronoi b, rfl⟩ fun _ ⟨x, hx, h⟩ => h ▸ hRV x hx

/-- **Theorem A from formula (2).** -/
theorem thmA_of_radial (hn : 1 ≤ n) (hR : RadialFormula b) :
    ∃ δ₀ > 0, ∃ C ≥ 0, ∀ K : E n →L[ℝ] E n, IsSym K → ‖K‖ ≤ δ₀ →
      (∫ x in voronoi b, ⟪x, (1 + K) x⟫) - Phi b K / (2 * (1 - ‖K‖)) - C * ‖K‖ ^ 3 ≤
        covol b * mL b (1 + K) := by
  set R := ∑ i, ‖b i‖ + 1 with hRdef
  have hR0 : 0 < R := by positivity
  have hRV : ∀ x ∈ voronoi b, ‖x‖ ≤ R := fun x hx =>
    (norm_le_of_mem_voronoi b hx).trans (by linarith)
  have hl := minNorm_pos b hn
  set δ₀ := min (1 / 2 : ℝ) (minNorm b / (49 * R ^ 2)) with hδ₀def
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hSfin : {z : E n | z ∈ lattice b ∧ z ≠ 0 ∧ ‖z‖ < 6 * R}.Finite := by
    have h := ZSpan.setFinite_inter b (Metric.isBounded_ball (x := (0 : E n)) (r := 6 * R))
    refine h.subset fun z hz => ⟨?_, hz.1⟩
    simpa using hz.2.2
  set Sf := hSfin.toFinset with hSf
  have hZ := Z0_finite b
  set Zf := hZ.toFinset with hZf
  have hZS : ∀ v ∈ Zf, v ∈ Sf := fun v hv => by
    have hv' := hZ.mem_toFinset.1 hv
    have := coveringRadius_le b hRV
    exact hSfin.mem_toFinset.2 ⟨hv'.1, hv'.2.1, by linarith [hv'.2.2]⟩
  choose D hD0 hD using fun z v => offdiag_bound b hn hR0 hRV z v
  set C := ∑ z ∈ Sf, ∑ v ∈ Zf, D z v with hC
  refine ⟨δ₀, hδ₀, C, Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun v _ => hD0 z v,
    fun K hK hKδ => ?_⟩
  set δ := ‖K‖ with hδ
  have hK1 : δ ≤ 1 / 2 := hKδ.trans (min_le_left _ _)
  have hKl : δ ≤ minNorm b / (49 * R ^ 2) := hKδ.trans (min_le_right _ _)
  have hδ0 : 0 ≤ δ := norm_nonneg K
  -- `vol · m_L(1+K) = ∫_V min_z Q[x - z]`
  have hmL : covol b * mL b (1 + K) =
      ∫ x in voronoi b, ⨅ z : lattice b, ⟪x - z, (1 + K) (x - z)⟫ := by
    rw [mL, ← mul_assoc, mul_inv_cancel₀ (covol_pos b).ne', one_mul]
  set fz : E n → E n → ℝ := fun z x => max (gz (1 + K) z x) 0 with hfz
  have hfz_cont : ∀ z, Continuous (fz z) := fun z => (continuous_gz _ z).max continuous_const
  -- steps 1, 2 (pointwise) and integration
  have hpt : ∀ x ∈ voronoi b, qf (1 + K) x - ∑ z ∈ Sf, fz z x ≤
      ⨅ z : lattice b, ⟪x - z, (1 + K) (x - z)⟫ := fun x hx =>
    step12 b hK hK1 (hRV x hx) Sf fun z hzL hz0 hz6 => hSfin.mem_toFinset.2 ⟨hzL, hz0, hz6⟩
  haveI : Countable (lattice b) := inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  have hinfint : IntegrableOn (fun x : E n => ⨅ z : lattice b, ⟪x - z, (1 + K) (x - z)⟫)
      (voronoi b) := by
    have hmeas : Measurable (fun x : E n => ⨅ z : lattice b, ⟪x - (z : E n), (1 + K) (x - (z : E n))⟫) :=
      Measurable.iInf fun (z : lattice b) =>
        (show Continuous (fun x : E n => ⟪x - (z : E n), (1 + K) (x - (z : E n))⟫) by fun_prop).measurable
    refine IntegrableOn.of_bound (isCompact_voronoi b).measure_lt_top
      hmeas.aestronglyMeasurable (2 * R ^ 2) ?_
    refine (ae_restrict_iff' (measurableSet_voronoi b)).2 (Filter.Eventually.of_forall fun x hx => ?_)
    have hbdd : BddBelow (Set.range fun z : lattice b => ⟪x - z, (1 + K) (x - z)⟫) :=
      ⟨0, by
        rintro _ ⟨z, rfl⟩
        have := qf_one_add_ge K (x - z)
        exact le_trans (by nlinarith [sq_nonneg ‖x - z‖]) this⟩
    have h0 : 0 ≤ ⨅ z : lattice b, ⟪x - z, (1 + K) (x - z)⟫ := le_ciInf fun z => by
      have := qf_one_add_ge K (x - z)
      exact le_trans (by nlinarith [sq_nonneg ‖x - z‖]) this
    have h1 : ⨅ z : lattice b, ⟪x - z, (1 + K) (x - z)⟫ ≤ ⟪x, (1 + K) x⟫ := by
      simpa using ciInf_le hbdd (0 : lattice b)
    have h2 : ⟪x, (1 + K) x⟫ ≤ 2 * R ^ 2 := by
      have hx' := hRV x hx
      calc ⟪x, (1 + K) x⟫ ≤ ‖x‖ * ((1 + ‖K‖) * ‖x‖) :=
            (real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (norm_one_add_apply_le K x) (norm_nonneg _))
        _ ≤ R * (2 * R) := by
            apply mul_le_mul hx' _ (by positivity) hR0.le
            nlinarith [norm_nonneg x]
        _ = 2 * R ^ 2 := by ring
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    linarith
  have hqint : IntegrableOn (fun x => qf (1 + K) x) (voronoi b) :=
    integrableOn_voronoi b (by unfold qf; fun_prop)
  have hfint : ∀ z, IntegrableOn (fz z) (voronoi b) := fun z => integrableOn_voronoi b (hfz_cont z)
  have hlow := setIntegral_mono_on (hqint.sub (integrable_finsetSum Sf fun z _ => hfint z))
    hinfint (measurableSet_voronoi b) hpt
  simp only [Pi.sub_apply] at hlow
  rw [integral_sub hqint (integrable_finsetSum Sf fun z _ => hfint z),
    integral_finsetSum Sf fun z _ => hfint z] at hlow
  -- step 3 (formula (2)) for each `z`
  have hrad : ∀ z, ∫ x in voronoi b, fz z x =
      ∑ v ∈ Zf, ‖v‖ / 2 * faceIntegral b v (radInt K z) := fun z => by
    rw [hR (fz z) (hfz_cont z), finsum_mem_eq_finite_toFinset_sum _ hZ]; rfl
  simp_rw [hrad] at hlow
  -- steps 4-6: per-term bounds
  set X : E n → ℝ := fun v =>
    ‖v‖⁻¹ * faceIntegral b v (fun p => ⟪p - (2⁻¹ : ℝ) • v, K v⟫ ^ 2) / (2 * (1 - δ)) with hX
  have hterm : ∀ z ∈ Sf, ∀ v ∈ Zf, ‖v‖ / 2 * faceIntegral b v (radInt K z) ≤
      (if z = v then X v else 0) + D z v * δ ^ 3 := by
    intro z hz v hv
    have hz' := hSfin.mem_toFinset.1 hz
    have hv' := hZ.mem_toFinset.1 hv
    have hD3 : 0 ≤ D z v * δ ^ 3 := mul_nonneg (hD0 z v) (pow_nonneg hδ0 3)
    by_cases hzv : z = v
    · subst hzv
      rw [if_pos rfl]
      have := diag_bound b hv'.1 hv'.2.1 hK hK1
      exact le_add_of_le_of_nonneg this hD3
    · rw [if_neg hzv, zero_add]
      exact hD z v hz'.1 hz'.2.1 hz'.2.2 hv'.1 hv'.2.1 hzv K hK hK1 hKl
  have hsum : ∑ z ∈ Sf, ∑ v ∈ Zf, ‖v‖ / 2 * faceIntegral b v (radInt K z) ≤
      ∑ v ∈ Zf, X v + C * δ ^ 3 := by
    calc _ ≤ ∑ z ∈ Sf, ∑ v ∈ Zf, ((if z = v then X v else 0) + D z v * δ ^ 3) :=
          Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun v hv => hterm z hz v hv
      _ = ∑ v ∈ Zf, X v + C * δ ^ 3 := by
          simp only [Finset.sum_add_distrib, hC, Finset.sum_mul]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v hv => ?_
          simp [hZS v hv]
  have hPhi : Phi b K / (2 * (1 - δ)) = ∑ v ∈ Zf, X v := by
    rw [Phi, finsum_mem_eq_finite_toFinset_sum _ hZ, Finset.sum_div]
  rw [hmL, hPhi]
  have e : ∫ x in voronoi b, ⟪x, (1 + K) x⟫ = ∫ x in voronoi b, qf (1 + K) x := rfl
  rw [e]
  linarith

/-- **Theorem B from formula (2), the symmetry hypothesis and (5).** -/
theorem main_of_radial' {Γ : Set (E n ≃ₗᵢ[ℝ] E n)} (hn : 2 ≤ n) (hΓ : SymmetryHyp b Γ)
    (hR : RadialFormula b)
    (h5 : G b < n * minNorm b / (2 * (n + 1) * (n + 2) * covol b ^ (2 / (n : ℝ)))) :
    IsStrictLocalMinNSM b :=
  main_of_radial b hn hΓ hR (thmA_of_radial b (by omega) hR) h5
end LatticeQuantizer
