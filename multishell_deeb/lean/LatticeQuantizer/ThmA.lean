import LatticeQuantizer.Voronoi

/-!
# Theorem A: the elementary (pointwise) steps

Notation: `Q = 1 + K`, `Q[x] = ⟪x, Q x⟫` (`qf`), `g_z(x) = Q[x] - Q[x - z]` (`gz`).

* Steps 1+2 (`step12`): for `‖x‖ ≤ R`, `‖K‖ ≤ 1/2` and a finite set `S` containing every lattice
  vector `z` with `0 < ‖z‖ < 6R`,
  `Q[x] - ∑_{z ∈ S} max(g_z(x), 0) ≤ min_{z ∈ L} Q[x - z]`.
* Step 4: `g_z(s p) = s g_z(p) - (1 - s) Q[z]` (`gz_smul`) and the pointwise bound `step4_pointwise`.
* Step 5: `F_v` is symmetric about `v/2` (`face_symm`) and `g_v(p) = 2⟪p - v/2, K v⟫` on `H_v`
  (`gz_on_bisector`).
* Step 6 (pointwise part): `g_z(p) = -t + ⟪2p - z, K z⟫` with `t = ‖z‖² - 2⟪p, z⟫ ≥ 0` on `V`
  (`gz_decomp`, `t_nonneg`), `|⟪2p - z, K z⟫| ≤ ‖K‖ (2R + ‖z‖) ‖z‖` (`step6_bound`), and the
  parallel case `t ≥ λ` (`step6_parallel`).
-/

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace LatticeQuantizer

variable {n : ℕ}

/-- `Q[x] = ⟪x, Q x⟫`. -/
def qf (Q : E n →L[ℝ] E n) (x : E n) : ℝ := ⟪x, Q x⟫

/-- `g_z(x) = Q[x] - Q[x - z]`. -/
def gz (Q : E n →L[ℝ] E n) (z x : E n) : ℝ := qf Q x - qf Q (x - z)

theorem isSym_one_add {K : E n →L[ℝ] E n} (hK : IsSym K) : IsSym (1 + K) :=
  ((IsSelfAdjoint.one _).add (LinearMap.IsSymmetric.isSelfAdjoint hK)).isSymmetric

theorem gz_eq {Q : E n →L[ℝ] E n} (hQ : IsSym Q) (z x : E n) :
    gz Q z x = 2 * ⟪x, Q z⟫ - qf Q z := by
  have h := hQ z x
  simp only [ContinuousLinearMap.coe_coe] at h
  simp only [gz, qf, map_sub, inner_sub_left, inner_sub_right]
  rw [← h, real_inner_comm x (Q z)]
  ring

theorem qf_one_add_ge (K : E n →L[ℝ] E n) (z : E n) :
    (1 - ‖K‖) * ‖z‖ ^ 2 ≤ qf (1 + K) z := by
  simp only [qf, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply, inner_add_right,
    real_inner_self_eq_norm_sq]
  have h1 := neg_abs_le ⟪z, K z⟫
  have h2 := abs_real_inner_le_norm z (K z)
  have h3 := K.le_opNorm z
  have : ‖z‖ * ‖K z‖ ≤ ‖K‖ * ‖z‖ ^ 2 := by
    calc ‖z‖ * ‖K z‖ ≤ ‖z‖ * (‖K‖ * ‖z‖) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = ‖K‖ * ‖z‖ ^ 2 := by ring
  nlinarith

theorem norm_one_add_apply_le (K : E n →L[ℝ] E n) (z : E n) :
    ‖(1 + K) z‖ ≤ (1 + ‖K‖) * ‖z‖ := by
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply]
  calc ‖z + K z‖ ≤ ‖z‖ + ‖K z‖ := norm_add_le _ _
    _ ≤ ‖z‖ + ‖K‖ * ‖z‖ := by gcongr; exact K.le_opNorm z
    _ = (1 + ‖K‖) * ‖z‖ := by ring

/-- **Step 2.** For `‖x‖ ≤ R`, `‖K‖ ≤ 1/2` and `‖z‖ ≥ 6R`, `g_z(x) ≤ 0`. -/
theorem step2 {K : E n →L[ℝ] E n} (hK : IsSym K) (hKn : ‖K‖ ≤ 1 / 2) {R : ℝ} {x z : E n}
    (hx : ‖x‖ ≤ R) (hz : 6 * R ≤ ‖z‖) : gz (1 + K) z x ≤ 0 := by
  rw [gz_eq (isSym_one_add hK)]
  have h1 : ⟪x, (1 + K) z⟫ ≤ ‖x‖ * ((1 + ‖K‖) * ‖z‖) :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_one_add_apply_le K z) (norm_nonneg _))
  have h2 := qf_one_add_ge K z
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  have hK0 := norm_nonneg K
  have hz0 := norm_nonneg z
  have h3 : ‖x‖ * ((1 + ‖K‖) * ‖z‖) ≤ R * ((1 + ‖K‖) * ‖z‖) :=
    mul_le_mul_of_nonneg_right hx (by positivity)
  -- `2R(1+δ)‖z‖ ≤ (1-δ)‖z‖²` since `‖z‖ ≥ 6R` and `δ ≤ 1/2`
  have h4 : 2 * (R * ((1 + ‖K‖) * ‖z‖)) ≤ (1 - ‖K‖) * ‖z‖ ^ 2 := by
    have h5 : 2 * (1 + ‖K‖) * R ≤ (1 - ‖K‖) * ‖z‖ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h5 hz0]
  linarith

/-- **Steps 1 and 2.** `min_{z ∈ L} Q[x - z] ≥ Q[x] - ∑_{z ∈ S} max(g_z(x), 0)` for any finite `S`
containing the lattice vectors with `0 < ‖z‖ < 6R`. -/
theorem step12 (b : Module.Basis (Fin n) ℝ (E n)) {K : E n →L[ℝ] E n} (hK : IsSym K)
    (hKn : ‖K‖ ≤ 1 / 2) {R : ℝ} {x : E n} (hx : ‖x‖ ≤ R) (S : Finset (E n))
    (hS : ∀ z ∈ lattice b, z ≠ 0 → ‖z‖ < 6 * R → z ∈ S) :
    qf (1 + K) x - ∑ z ∈ S, max (gz (1 + K) z x) 0 ≤
      ⨅ z : lattice b, ⟪x - z, (1 + K) (x - z)⟫ := by
  have hsum : 0 ≤ ∑ z ∈ S, max (gz (1 + K) z x) 0 :=
    Finset.sum_nonneg fun _ _ => le_max_right _ _
  refine le_ciInf fun ⟨z, hzL⟩ => ?_
  show _ ≤ qf (1 + K) (x - z)
  have hq : qf (1 + K) (x - z) = qf (1 + K) x - gz (1 + K) z x := by simp [gz]
  rw [hq]
  by_cases hz0 : z = 0
  · subst hz0
    have : gz (1 + K) 0 x = 0 := by simp [gz]
    rw [this]; linarith
  by_cases hzR : ‖z‖ < 6 * R
  · have hmem := hS z hzL hz0 hzR
    have := Finset.single_le_sum (f := fun z => max (gz (1 + K) z x) 0)
      (fun _ _ => le_max_right _ _) hmem
    have := le_max_left (gz (1 + K) z x) 0
    linarith
  · have := step2 hK hKn hx (not_lt.1 hzR)
    linarith

/-- **Step 4, identity.** `g_z(s p) = s g_z(p) - (1 - s) Q[z]`. -/
theorem gz_smul {Q : E n →L[ℝ] E n} (hQ : IsSym Q) (z p : E n) (s : ℝ) :
    gz Q z (s • p) = s * gz Q z p - (1 - s) * qf Q z := by
  rw [gz_eq hQ, gz_eq hQ, real_inner_smul_left]
  ring

/-- **Step 4, pointwise bound.** For `0 ≤ s ≤ 1` and `Q[z] ≥ 0`,
`max(g_z(s p), 0) ≤ max(max(g_z(p), 0) - (1 - s) Q[z], 0)`. -/
theorem step4_pointwise {Q : E n →L[ℝ] E n} (hQ : IsSym Q) (z p : E n) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hqz : 0 ≤ qf Q z) :
    max (gz Q z (s • p)) 0 ≤ max (max (gz Q z p) 0 - (1 - s) * qf Q z) 0 := by
  rw [gz_smul hQ]
  apply max_le_max_right
  have h1 : s * gz Q z p ≤ max (gz Q z p) 0 := by
    rcases le_total 0 (gz Q z p) with h | h
    · rw [max_eq_left h]; nlinarith
    · rw [max_eq_right h]; nlinarith
  linarith

/-- **Step 5, symmetry of facets.** If `v ∈ L` and `p ∈ F_v` then `v - p ∈ F_v`. -/
theorem face_symm (b : Module.Basis (Fin n) ℝ (E n)) {v p : E n} (hv : v ∈ lattice b)
    (hp : p ∈ face b v) : v - p ∈ face b v := by
  obtain ⟨hpV, hpH⟩ := hp
  simp only [bisector, Set.mem_setOf_eq] at hpH
  have hnorm : ‖v - p‖ = ‖p‖ := by
    have h1 : ‖v - p‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]; linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  refine ⟨fun z hz => ?_, ?_⟩
  · have h := hpV (v - z) ((lattice b).sub_mem hv hz)
    rw [hnorm]
    calc ‖p‖ ≤ ‖p - (v - z)‖ := h
      _ = ‖v - p - z‖ := by rw [← norm_neg]; congr 1; abel
  · simp only [bisector, Set.mem_setOf_eq, inner_sub_left, real_inner_self_eq_norm_sq]
    linarith

/-- **Step 5, `g_v` on `H_v`.** If `2⟪p, v⟫ = ‖v‖²` then `g_v(p) = 2⟪p - v/2, K v⟫`. -/
theorem gz_on_bisector {K : E n →L[ℝ] E n} (hK : IsSym K) {v p : E n} (hp : p ∈ bisector v) :
    gz (1 + K) v p = 2 * ⟪p - (2⁻¹ : ℝ) • v, K v⟫ := by
  simp only [bisector, Set.mem_setOf_eq] at hp
  rw [gz_eq (isSym_one_add hK)]
  simp only [qf, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply, inner_add_right,
    inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith

/-- **Step 6, decomposition.** `g_z(p) = -(‖z‖² - 2⟪p, z⟫) + ⟪2p - z, K z⟫`. -/
theorem gz_decomp {K : E n →L[ℝ] E n} (hK : IsSym K) (z p : E n) :
    gz (1 + K) z p = -(‖z‖ ^ 2 - 2 * ⟪p, z⟫) + ⟪(2 : ℝ) • p - z, K z⟫ := by
  rw [gz_eq (isSym_one_add hK)]
  simp only [qf, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply, inner_add_right,
    inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

/-- On `V`, `t = ‖z‖² - 2⟪p, z⟫ ≥ 0` for `z ∈ L`. -/
theorem t_nonneg (b : Module.Basis (Fin n) ℝ (E n)) {p z : E n} (hp : p ∈ voronoi b)
    (hz : z ∈ lattice b) : 0 ≤ ‖z‖ ^ 2 - 2 * ⟪p, z⟫ := by
  have h := hp z hz
  have h2 : ‖p‖ ^ 2 ≤ ‖p - z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sub_sq_real] at h2
  linarith

/-- **Step 6, size of the perturbation.** `|⟪2p - z, K z⟫| ≤ ‖K‖ (2R + ‖z‖) ‖z‖` for `‖p‖ ≤ R`. -/
theorem step6_bound (K : E n →L[ℝ] E n) {R : ℝ} {p : E n} (hp : ‖p‖ ≤ R) (z : E n) :
    |⟪(2 : ℝ) • p - z, K z⟫| ≤ ‖K‖ * (2 * R + ‖z‖) * ‖z‖ := by
  calc |⟪(2 : ℝ) • p - z, K z⟫| ≤ ‖(2 : ℝ) • p - z‖ * ‖K z‖ := abs_real_inner_le_norm _ _
    _ ≤ (2 * R + ‖z‖) * (‖K‖ * ‖z‖) := by
        have h1 : ‖(2 : ℝ) • p - z‖ ≤ 2 * R + ‖z‖ := by
          calc ‖(2 : ℝ) • p - z‖ ≤ ‖(2 : ℝ) • p‖ + ‖z‖ := norm_sub_le _ _
            _ ≤ 2 * R + ‖z‖ := by rw [norm_smul]; norm_num; linarith
        exact mul_le_mul h1 (K.le_opNorm z) (norm_nonneg _)
          ((norm_nonneg _).trans h1)
    _ = ‖K‖ * (2 * R + ‖z‖) * ‖z‖ := by ring

theorem minNorm_le (b : Module.Basis (Fin n) ℝ (E n)) {w : E n} (hw : w ∈ lattice b)
    (hw0 : w ≠ 0) : minNorm b ≤ ‖w‖ ^ 2 :=
  csInf_le ⟨0, fun _ ⟨_, _, _, h⟩ => h ▸ sq_nonneg _⟩ ⟨w, hw, hw0, rfl⟩

theorem minNorm_nonneg (b : Module.Basis (Fin n) ℝ (E n)) : 0 ≤ minNorm b :=
  Real.sInf_nonneg fun _ ⟨_, _, _, h⟩ => h ▸ sq_nonneg _

/-- **Step 6, parallel case.** If `z = c v` with `z, v ∈ L`, `c ≠ 0, 1`, `p ∈ F_v`, then
`t = ‖z‖² - 2⟪p, z⟫ ≥ λ`. -/
theorem step6_parallel (b : Module.Basis (Fin n) ℝ (E n)) {v p : E n} (hv : v ∈ lattice b)
    (hv0 : v ≠ 0) (hp : p ∈ face b v) {c : ℝ} (hc0 : c ≠ 0) (hc1 : c ≠ 1)
    (hz : c • v ∈ lattice b) : minNorm b ≤ ‖c • v‖ ^ 2 - 2 * ⟪p, c • v⟫ := by
  obtain ⟨hpV, hpH⟩ := hp
  simp only [bisector, Set.mem_setOf_eq] at hpH
  have ht0 := t_nonneg b hpV hz
  have ht : ‖c • v‖ ^ 2 - 2 * ⟪p, c • v⟫ = c * (c - 1) * ‖v‖ ^ 2 := by
    rw [norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
    linear_combination (-c) * hpH
  have hzv : c • v - v ∈ lattice b := (lattice b).sub_mem hz hv
  have hzv0 : c • v - v ≠ 0 := by
    intro h
    have : (c - 1) • v = 0 := by rw [sub_smul, one_smul]; exact h
    rcases smul_eq_zero.1 this with h1 | h1
    · exact hc1 (by linarith)
    · exact hv0 h1
  have hz0 : c • v ≠ 0 := smul_ne_zero hc0 hv0
  have l1 := minNorm_le b hz hz0
  have l2 := minNorm_le b hzv hzv0
  have e1 : ‖c • v‖ ^ 2 = c ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have e2 : ‖c • v - v‖ ^ 2 = (c - 1) ^ 2 * ‖v‖ ^ 2 := by
    have : c • v - v = (c - 1) • v := by rw [sub_smul, one_smul]
    rw [this, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [e1] at l1; rw [e2] at l2
  rw [ht] at ht0 ⊢
  have hl := minNorm_nonneg b
  -- `λ² ≤ c²(c-1)²‖v‖⁴ = t²`, with `λ, t ≥ 0`
  have hsq : minNorm b ^ 2 ≤ (c * (c - 1) * ‖v‖ ^ 2) ^ 2 := by
    have := mul_le_mul l1 l2 hl (by positivity)
    nlinarith [this]
  exact (pow_le_pow_iff_left₀ hl ht0 (by norm_num)).1 hsq

end LatticeQuantizer
