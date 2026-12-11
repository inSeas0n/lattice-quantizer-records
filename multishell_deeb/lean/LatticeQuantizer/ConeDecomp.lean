import LatticeQuantizer.ThmAProof

/-!
# Formula (2): the cone decomposition of the Voronoi cell

* `splitL`, `measurePreserving_split`: `E n ≅ ℝ × (ℝ v)ᗮ`, `(t, w) ↦ t v/‖v‖ + w`, a
  measure-preserving linear isometry.
* `cone b v = P_v`, `integral_cone`: `∫_{P_v} f = h_v ∫_{F_v} ∫₀¹ s^(n-1) f(s p) ds dσ(p)`
  (Fubini, Haar scaling of the slices, substitution `t = h_v s`, swap of the integrals).
* `exists_cone`, `cone_inter_subset`: `V \ {0} ⊆ ⋃_{v ∈ Z₀} P_v ⊆ V`, overlaps inside hyperplanes.
* `radialFormula`: formula (2). Hence `thmA` (Theorem A) and `theoremB` (Theorem B).
-/
open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace LatticeQuantizer
variable {n : ℕ}

/-- `(t, w) ↦ t • (v/‖v‖) + w`, `ℝ × (ℝ v)ᗮ → E n`, as a linear map. -/
def splitLin (v : E n) : WithLp 2 (ℝ × (ℝ ∙ v)ᗮ) →ₗ[ℝ] E n :=
  (LinearMap.coprod ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (‖v‖⁻¹ • v)) (ℝ ∙ v)ᗮ.subtype) ∘ₗ
    (WithLp.linearEquiv 2 ℝ (ℝ × (ℝ ∙ v)ᗮ) : WithLp 2 (ℝ × (ℝ ∙ v)ᗮ) →ₗ[ℝ] ℝ × (ℝ ∙ v)ᗮ)

theorem splitLin_apply (v : E n) (p : WithLp 2 (ℝ × (ℝ ∙ v)ᗮ)) :
    splitLin v p = p.fst • (‖v‖⁻¹ • v) + (p.snd : E n) := by
  simp [splitLin]

theorem norm_splitLin {v : E n} (hv : v ≠ 0) (p : WithLp 2 (ℝ × (ℝ ∙ v)ᗮ)) :
    ‖splitLin v p‖ = ‖p‖ := by
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2, splitLin_apply]
  have h0 : ⟪v, (p.snd : E n)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 p.snd.2
  rw [@norm_add_sq_real, smul_smul, inner_smul_left, h0, norm_smul, Real.norm_eq_abs]
  simp only [mul_zero, abs_mul, abs_inv, abs_norm, Submodule.coe_norm, Real.norm_eq_abs]
  field_simp
  ring

/-- The isometry `ℝ × (ℝ v)ᗮ ≃ E n`. -/
def splitL {v : E n} (hv : v ≠ 0) : WithLp 2 (ℝ × (ℝ ∙ v)ᗮ) ≃ₗᵢ[ℝ] E n :=
  LinearIsometryEquiv.ofSurjective ⟨splitLin v, norm_splitLin hv⟩ (by
    intro x
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    set u := ‖v‖⁻¹ • v
    have hw : x - ⟪x, u⟫ • u ∈ (ℝ ∙ v)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right]
      simp only [u, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm v x]
      field_simp; ring
    refine ⟨WithLp.toLp 2 (⟪x, u⟫, ⟨_, hw⟩), ?_⟩
    show splitLin v _ = x
    rw [splitLin_apply]; simp [u])

theorem splitL_apply {v : E n} (hv : v ≠ 0) (p : WithLp 2 (ℝ × (ℝ ∙ v)ᗮ)) :
    splitL hv p = p.fst • (‖v‖⁻¹ • v) + (p.snd : E n) := splitLin_apply v p

/-- `(t, w) ↦ t • (v/‖v‖) + w` is measure preserving from `ℝ × (ℝ v)ᗮ` (product of volumes). -/
theorem measurePreserving_split {v : E n} (hv : v ≠ 0) :
    MeasurePreserving (fun p : ℝ × (ℝ ∙ v)ᗮ => p.1 • (‖v‖⁻¹ • v) + (p.2 : E n)) := by
  have h := (splitL hv).measurePreserving.comp (WithLp.volume_preserving_toLp ℝ (ℝ ∙ v)ᗮ)
  convert h using 1
  ext1 p; simp [splitL_apply]

variable (b : Module.Basis (Fin n) ℝ (E n))

/-- The cone `P_v = {s p | p ∈ F_v, 0 < s ≤ 1}`, written by membership: `0 < ⟪x,v⟫ ≤ ‖v‖²/2` and
the point of `H_v` on the ray through `x` lies in `V`. -/
def cone (v : E n) : Set (E n) :=
  {x | 0 < ⟪x, v⟫ ∧ ⟪x, v⟫ ≤ ‖v‖ ^ 2 / 2 ∧ (‖v‖ ^ 2 / (2 * ⟪x, v⟫)) • x ∈ voronoi b}

theorem measurableSet_cone (v : E n) : MeasurableSet (cone b v) := by
  have hi : Measurable fun x : E n => ⟪x, v⟫ := (continuous_id.inner continuous_const).measurable
  have hEq : cone b v = {x | 0 < ⟪x, v⟫} ∩ ({x | ⟪x, v⟫ ≤ ‖v‖ ^ 2 / 2} ∩
      (fun x : E n => (‖v‖ ^ 2 / (2 * ⟪x, v⟫)) • x) ⁻¹' voronoi b) := by
    ext x; simp [cone]
  rw [hEq]
  exact (measurableSet_lt measurable_const hi).inter
    ((measurableSet_le hi measurable_const).inter
      ((measurableSet_voronoi b).preimage
        ((measurable_const.div (measurable_const.mul hi)).smul measurable_id)))

theorem measurableEmbedding_split {v : E n} (hv : v ≠ 0) :
    MeasurableEmbedding (fun p : ℝ × (ℝ ∙ v)ᗮ => p.1 • (‖v‖⁻¹ • v) + (p.2 : E n)) := by
  have h := (splitL hv).toHomeomorph.measurableEmbedding.comp
    (MeasurableEquiv.toLp 2 (ℝ × (ℝ ∙ v)ᗮ)).measurableEmbedding
  convert h using 1
  ext1 p; simp [splitL_apply]

theorem inner_split {v : E n} (hv : v ≠ 0) (t : ℝ) (w : (ℝ ∙ v)ᗮ) :
    ⟪t • (‖v‖⁻¹ • v) + (w : E n), v⟫ = t * ‖v‖ := by
  have h0 : ⟪(w : E n), v⟫ = 0 := by
    rw [real_inner_comm]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [inner_add_left, h0, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq]
  simp; field_simp; simp

/-- The slice of the cone at height `t ∈ (0, ‖v‖/2]`. -/
theorem split_mem_cone {v : E n} (hv : v ≠ 0) {t : ℝ} (ht : 0 < t) (ht' : t ≤ ‖v‖ / 2)
    (w : (ℝ ∙ v)ᗮ) :
    t • (‖v‖⁻¹ • v) + (w : E n) ∈ cone b v ↔ ((‖v‖ / 2 / t) • w) ∈ faceSet b v := by
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have e : (‖v‖ ^ 2 / (2 * (t * ‖v‖))) • (t • (‖v‖⁻¹ • v) + (w : E n)) =
      (2⁻¹ : ℝ) • v + (((‖v‖ / 2 / t) • w : (ℝ ∙ v)ᗮ) : E n) := by
    rw [smul_add, smul_smul, smul_smul, Submodule.coe_smul]
    congr 2 <;> field_simp
  simp only [cone, Set.mem_ofPred_eq, inner_split hv, faceSet, e]
  constructor
  · exact fun h => h.2.2
  · exact fun h => ⟨by positivity, by rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]; nlinarith, h⟩

theorem split_not_mem_cone {v : E n} (hv : v ≠ 0) {t : ℝ} (ht : ¬ (0 < t ∧ t ≤ ‖v‖ / 2))
    (w : (ℝ ∙ v)ᗮ) : t • (‖v‖⁻¹ • v) + (w : E n) ∉ cone b v := by
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  rintro ⟨h1, h2, -⟩
  rw [inner_split hv] at h1 h2
  apply ht
  refine ⟨pos_of_mul_pos_left h1 hv'.le, ?_⟩
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  nlinarith

theorem mem_voronoi_iff {x : E n} : x ∈ voronoi b ↔ ∀ z ∈ lattice b, 2 * ⟪x, z⟫ ≤ ‖z‖ ^ 2 := by
  refine forall₂_congr fun z _ => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real]
  constructor <;> intro h <;> linarith

theorem smul_mem_voronoi {x : E n} (hx : x ∈ voronoi b) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s • x ∈ voronoi b := by
  rw [mem_voronoi_iff] at hx ⊢
  intro z hz
  have := hx z hz
  rw [inner_smul_left]; simp only [conj_trivial]
  rcases le_or_gt 0 ⟪x, z⟫ with h | h
  · nlinarith [sq_nonneg ‖z‖]
  · nlinarith [sq_nonneg ‖z‖]

theorem cone_subset_voronoi (v : E n) : cone b v ⊆ voronoi b := by
  rintro x ⟨h1, h2, h3⟩
  have hv : 0 < ‖v‖ ^ 2 := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp at h1
    · exact pow_pos (norm_pos_iff.2 hv) 2
  set c := ‖v‖ ^ 2 / (2 * ⟪x, v⟫)
  have hc1 : 1 ≤ c := by rw [le_div_iff₀ (by positivity)]; linarith
  have := smul_mem_voronoi b h3 (s := c⁻¹) (by positivity) (inv_le_one_of_one_le₀ hc1)
  rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at this

theorem finrank_orth {v : E n} (hv : v ≠ 0) : Module.finrank ℝ (ℝ ∙ v)ᗮ = n - 1 := by
  have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
  rw [finrank_span_singleton hv, finrank_E] at h
  omega

/-- Swap `∫₀¹ ds` and `∫_S dy` for a continuous integrand and compact `S`. -/
theorem integral_swap_face {v : E n} {S : Set (ℝ ∙ v)ᗮ} (hS : IsCompact S) (c : E n)
    {f : E n → ℝ} (hf : Continuous f) :
    ∫ s in (0 : ℝ)..1, s ^ (n - 1) * ∫ y in S, f (s • (c + (y : E n))) =
      ∫ y in S, ∫ s in (0 : ℝ)..1, s ^ (n - 1) * f (s • (c + (y : E n))) := by
  simp only [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  have hF : Continuous fun q : ℝ × (ℝ ∙ v)ᗮ => q.1 ^ (n - 1) * f (q.1 • (c + (q.2 : E n))) := by
    fun_prop
  have hint : IntegrableOn (fun q : ℝ × (ℝ ∙ v)ᗮ => q.1 ^ (n - 1) * f (q.1 • (c + (q.2 : E n))))
      (Set.Icc 0 1 ×ˢ S) (volume.prod volume) :=
    hF.continuousOn.integrableOn_compact (isCompact_Icc.prod hS)
  have hint' := hint.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self le_rfl)
  rw [IntegrableOn, ← Measure.prod_restrict] at hint'
  exact integral_integral_swap (f := fun s (y : (ℝ ∙ v)ᗮ) => s ^ (n - 1) * f (s • (c + (y : E n))))
    hint'

/-- **Formula (2) on one cone**: `∫_{P_v} f = h_v ∫_{F_v} ∫₀¹ s^(n-1) f(s p) ds dσ(p)`. -/
theorem integral_cone {v : E n} (hv : v ≠ 0) {f : E n → ℝ} (hf : Continuous f) :
    ∫ x in cone b v, f x =
      ‖v‖ / 2 * faceIntegral b v (fun p => ∫ s in (0 : ℝ)..1, s ^ (n - 1) * f (s • p)) := by
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  set h := ‖v‖ / 2 with hh
  have hh0 : 0 < h := by positivity
  set u := ‖v‖⁻¹ • v with hu
  set S := faceSet b v with hS
  set g := (cone b v).indicator f with hg
  set Ψ : ℝ → ℝ := fun s => ∫ y in S, f (s • ((2⁻¹ : ℝ) • v + (y : E n))) with hΨ
  have hmp := measurePreserving_split hv
  have hemb := measurableEmbedding_split hv
  have hgint : Integrable g := by
    rw [hg, integrable_indicator_iff (measurableSet_cone b v)]
    exact (integrableOn_voronoi b hf).mono_set (cone_subset_voronoi b v)
  have hgΛ := (hmp.integrable_comp_emb hemb).2 hgint
  have step1 : ∫ x in cone b v, f x = ∫ t : ℝ, ∫ w : (ℝ ∙ v)ᗮ, g (t • u + (w : E n)) := by
    rw [← integral_indicator (measurableSet_cone b v), ← hmp.integral_comp hemb g]
    exact integral_prod (fun p : ℝ × (ℝ ∙ v)ᗮ => g (p.1 • u + (p.2 : E n))) hgΛ
  have hS_meas : MeasurableSet S := (isClosed_faceSet b v).measurableSet
  have slice : ∀ t : ℝ, ∫ w : (ℝ ∙ v)ᗮ, g (t • u + (w : E n)) =
      (Set.Ioc 0 h).indicator (fun t => (t / h) ^ (n - 1) * Ψ (t / h)) t := by
    intro t
    by_cases ht : 0 < t ∧ t ≤ h
    · rw [Set.indicator_of_mem (Set.mem_Ioc.2 ht)]
      set Gt : (ℝ ∙ v)ᗮ → ℝ := S.indicator fun y => f ((t / h) • ((2⁻¹ : ℝ) • v + (y : E n))) with hGt
      have hpt : ∀ w : (ℝ ∙ v)ᗮ, g (t • u + (w : E n)) = Gt ((h / t) • w) := by
        intro w
        by_cases hw : t • u + (w : E n) ∈ cone b v
        · have hw' : (h / t) • w ∈ S := (split_mem_cone b hv ht.1 ht.2 w).1 hw
          rw [hg, hGt, Set.indicator_of_mem hw, Set.indicator_of_mem hw']
          congr 1
          rw [Submodule.coe_smul, smul_add, smul_smul, smul_smul, smul_smul]
          congr 1
          · congr 1; rw [hh]; field_simp
          · rw [div_mul_div_comm, mul_comm t h, div_self (mul_pos hh0 ht.1).ne', one_smul]
        · have hw' : (h / t) • w ∉ S := fun h' => hw ((split_mem_cone b hv ht.1 ht.2 w).2 h')
          rw [hg, hGt, Set.indicator_of_notMem hw, Set.indicator_of_notMem hw']
      simp_rw [hpt]
      rw [Measure.integral_comp_smul, finrank_orth hv, integral_indicator hS_meas, smul_eq_mul]
      congr 1
      rw [← inv_pow, inv_div, abs_of_nonneg (by have := ht.1; positivity)]
    · rw [Set.indicator_of_notMem (fun h' => ht (Set.mem_Ioc.1 h'))]
      have : ∀ w : (ℝ ∙ v)ᗮ, g (t • u + (w : E n)) = 0 := fun w =>
        Set.indicator_of_notMem (split_not_mem_cone b hv ht w) _
      simp [this]
  rw [step1]
  simp_rw [slice]
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hh0.le,
    intervalIntegral.integral_comp_div (fun s => s ^ (n - 1) * Ψ s) hh0.ne', zero_div,
    div_self hh0.ne', smul_eq_mul]
  congr 1
  exact integral_swap_face (isCompact_faceSet b v) _ hf

/-- Every nonzero point of `V` lies in some cone `P_v`, `v ∈ Z₀`. -/
theorem exists_cone {x : E n} (hx : x ∈ voronoi b) (hx0 : x ≠ 0) :
    ∃ v ∈ Z0 b, x ∈ cone b v := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  obtain ⟨R, hRV⟩ : ∃ R : ℝ, ∀ y ∈ voronoi b, ‖y‖ ≤ R :=
    ⟨_, fun y hy => norm_le_of_mem_voronoi b hy⟩
  -- some lattice vector with `⟪x, z⟫ > 0`
  obtain ⟨z0, hz0L, hz0⟩ : ∃ z ∈ lattice b, 0 < ⟪x, z⟫ := by
    obtain ⟨c, hc, hcx⟩ : ∃ c : ℝ, 0 < c ∧ R < c * ‖x‖ :=
      ⟨(|R| + 1) / ‖x‖, by positivity, by
        rw [div_mul_cancel₀ _ hxn.ne']; linarith [le_abs_self R]⟩
    have hy : c • x ∉ voronoi b := fun hy => by
      have := hRV _ hy
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc] at this
      linarith
    rw [mem_voronoi_iff] at hy
    push Not at hy
    obtain ⟨z, hz, hlt⟩ := hy
    refine ⟨z, hz, ?_⟩
    rw [inner_smul_left] at hlt; simp only [conj_trivial] at hlt
    by_contra h; push Not at h
    nlinarith [sq_nonneg ‖z‖, mul_nonpos_of_nonneg_of_nonpos hc.le h]
  set r : E n → ℝ := fun z => ‖z‖ ^ 2 / (2 * ⟪x, z⟫) with hr
  set r0 := r z0
  have hAfin : {z : E n | z ∈ lattice b ∧ 0 < ⟪x, z⟫ ∧ r z ≤ r0}.Finite := by
    refine (ZSpan.setFinite_inter b (Metric.isBounded_closedBall (x := (0 : E n))
      (r := 2 * r0 * ‖x‖))).subset fun z hz => ⟨?_, hz.1⟩
    obtain ⟨-, hpos, hle⟩ := hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖z‖ ^ 2 ≤ r0 * (2 * ⟪x, z⟫) := by
      rwa [hr, div_le_iff₀ (by positivity)] at hle
    have h2 := real_inner_le_norm x z
    have hr0 : 0 ≤ r0 := by positivity
    rcases (norm_nonneg z).lt_or_eq with hz | hz
    · nlinarith [mul_le_mul_of_nonneg_left h2 hr0]
    · rw [← hz]; positivity
  obtain ⟨v, hvA, hvmin⟩ := hAfin.toFinset.exists_min_image r
    ⟨z0, hAfin.mem_toFinset.2 ⟨hz0L, hz0, le_rfl⟩⟩
  obtain ⟨hvL, hvpos, -⟩ := hAfin.mem_toFinset.1 hvA
  have hmin : ∀ z ∈ lattice b, 0 < ⟪x, z⟫ → r v ≤ r z := fun z hz hpos => by
    by_cases hzA : r z ≤ r0
    · exact hvmin z (hAfin.mem_toFinset.2 ⟨hz, hpos, hzA⟩)
    · exact (hAfin.mem_toFinset.1 hvA).2.2.trans (le_of_not_ge hzA)
  have hv0 : v ≠ 0 := by rintro rfl; simp at hvpos
  have hrv : 0 < r v := by
    have : 0 < ‖v‖ := norm_pos_iff.2 hv0
    positivity
  have hp : r v • x ∈ voronoi b := by
    rw [mem_voronoi_iff]
    intro z hz
    rw [inner_smul_left]; simp only [conj_trivial]
    rcases le_or_gt ⟪x, z⟫ 0 with h | h
    · nlinarith [sq_nonneg ‖z‖]
    · have := hmin z hz h
      rw [hr] at this; simp only at this
      rwa [le_div_iff₀ (by positivity), mul_left_comm] at this
  have hcov : ‖r v • x‖ ≤ coveringRadius b :=
    le_csSup ⟨R, by rintro _ ⟨y, hy, rfl⟩; exact hRV y hy⟩ ⟨_, hp, rfl⟩
  have hpv : ⟪r v • x, v⟫ = ‖v‖ ^ 2 / 2 := by
    rw [inner_smul_left]; simp only [conj_trivial, hr]; field_simp
  have hvZ : v ∈ Z0 b := by
    refine ⟨hvL, hv0, ?_⟩
    have h1 := real_inner_le_norm (r v • x) v
    rw [hpv] at h1
    have : 0 < ‖v‖ := norm_pos_iff.2 hv0
    nlinarith
  refine ⟨v, hvZ, hvpos, ?_, hp⟩
  have := (mem_voronoi_iff b).1 hx v hvL
  linarith

/-- Two different cones meet inside a hyperplane through `0`. -/
theorem cone_inter_subset {v v' : E n} (hv : v ∈ lattice b) (hv' : v' ∈ lattice b) :
    cone b v ∩ cone b v' ⊆ {x | ⟪x, ‖v‖ ^ 2 • v' - ‖v'‖ ^ 2 • v⟫ = 0} := by
  rintro x ⟨⟨h1, -, h3⟩, ⟨h1', -, h3'⟩⟩
  have a := (mem_voronoi_iff b).1 h3 v' hv'
  have a' := (mem_voronoi_iff b).1 h3' v hv
  rw [real_inner_smul_left] at a a'
  have e : 2 * (‖v‖ ^ 2 / (2 * ⟪x, v⟫) * ⟪x, v'⟫) = ‖v‖ ^ 2 * ⟪x, v'⟫ / ⟪x, v⟫ := by
    field_simp
  have e' : 2 * (‖v'‖ ^ 2 / (2 * ⟪x, v'⟫) * ⟪x, v⟫) = ‖v'‖ ^ 2 * ⟪x, v⟫ / ⟪x, v'⟫ := by
    field_simp
  rw [e, div_le_iff₀ h1] at a
  rw [e', div_le_iff₀ h1'] at a'
  simp only [Set.mem_ofPred_eq, inner_sub_right, inner_smul_right]
  nlinarith [mul_pos h1 h1']

theorem ne_of_cone {v v' : E n} (hv : v ≠ 0) (hv' : v' ≠ 0) (hne : v ≠ v') :
    ‖v‖ ^ 2 • v' - ‖v'‖ ^ 2 • v ≠ 0 := by
  intro h
  have e : ‖v‖ ^ 2 • v' = ‖v'‖ ^ 2 • v := sub_eq_zero.1 h
  have hn := congrArg norm e
  simp only [norm_smul, Real.norm_eq_abs, abs_pow, abs_norm] at hn
  have h0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h0' : 0 < ‖v'‖ := norm_pos_iff.2 hv'
  have heq : ‖v‖ = ‖v'‖ := by
    have : ‖v‖ * ‖v'‖ * (‖v‖ - ‖v'‖) = 0 := by linear_combination hn
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_pos h0 h0').ne'
    · linarith
  rw [heq] at e
  exact hne (smul_right_injective _ (by positivity) e).symm

/-- **Formula (2)** of the written proof (the paper's Lemma 4). -/
theorem radialFormula (hn : 1 ≤ n) : RadialFormula b := by
  intro f hf
  have hZ := Z0_finite b
  set Zf := hZ.toFinset with hZf
  set s : Zf → Set (E n) := fun i => cone b (i : E n) with hs
  have hd : Pairwise (Function.onFun (AEDisjoint volume) s) := by
    intro i j hij
    have hi := hZ.mem_toFinset.1 i.2
    have hj := hZ.mem_toFinset.1 j.2
    have hne : (i : E n) ≠ j := fun h => hij (Subtype.ext h)
    exact measure_mono_null (cone_inter_subset b hi.1 hj.1)
      (volume_hyperplane (ne_of_cone hi.2.1 hj.2.1 hne) 0)
  have hsub : (⋃ i, s i) ⊆ voronoi b := Set.iUnion_subset fun i => cone_subset_voronoi b _
  have hU : voronoi b =ᵐ[volume] ⋃ i, s i := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (t := {x | ⟪x, b ⟨0, hn⟩⟫ = 0}) ?_
        (volume_hyperplane (b.ne_zero _) 0)
      rintro x ⟨hxV, hxU⟩
      by_cases hx0 : x = 0
      · simp [hx0]
      · obtain ⟨v, hvZ, hxv⟩ := exists_cone b hxV hx0
        exact absurd (Set.mem_iUnion.2 ⟨⟨v, hZ.mem_toFinset.2 hvZ⟩, hxv⟩) hxU
    · rw [Set.diff_eq_empty.2 hsub]; exact measure_empty
  rw [setIntegral_congr_set hU,
    integral_iUnion_ae (fun i => (measurableSet_cone b _).nullMeasurableSet) hd
      ((integrableOn_voronoi b hf).mono_set hsub),
    tsum_fintype, finsum_mem_eq_finite_toFinset_sum _ hZ, ← hZf, ← Finset.sum_coe_sort Zf]
  exact Finset.sum_congr rfl fun i _ => integral_cone b (hZ.mem_toFinset.1 i.2).2.1 hf

/-- **Theorem A**, unconditionally (for `n ≥ 1`). -/
theorem thmA (hn : 1 ≤ n) :
    ∃ δ₀ > 0, ∃ C ≥ 0, ∀ K : E n →L[ℝ] E n, IsSym K → ‖K‖ ≤ δ₀ →
      (∫ x in voronoi b, ⟪x, (1 + K) x⟫) - Phi b K / (2 * (1 - ‖K‖)) - C * ‖K‖ ^ 3 ≤
        covol b * mL b (1 + K) :=
  thmA_of_radial b hn (radialFormula b hn)

/-- **Theorem B**, kernel-checked: under the symmetry hypothesis (commutant of dimension 2) and
inequality (5), `L` is a strict local minimum of the normalized second moment. -/
theorem theoremB {Γ : Set (E n ≃ₗᵢ[ℝ] E n)} (hn : 2 ≤ n) (hΓ : SymmetryHyp b Γ)
    (h5 : G b < n * minNorm b / (2 * (n + 1) * (n + 2) * covol b ^ (2 / (n : ℝ)))) :
    IsStrictLocalMinNSM b :=
  main_of_radial' b hn hΓ (radialFormula b (by omega)) h5
end LatticeQuantizer
