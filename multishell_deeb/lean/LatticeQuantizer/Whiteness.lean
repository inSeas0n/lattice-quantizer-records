import LatticeQuantizer.Perturb

/-!
# Field (c), whiteness, from the symmetry hypothesis of Theorem B

`white_of_symmetry`: if `Γ` preserves `L` and its commutant on `Sym` is spanned by `id` and `π`,
then `∫_V ⟪x, K x⟫ = (E/n) tr K` for every symmetric `K` (i.e. `∫_V x xᵀ = (E/n) I`).

Route (shorter than the written proof's, which goes through "(i) an invariant element of `Sym₀` is 0"):
`ℓ(A) = ∫_V ⟪x, A x⟫` is `Γ`-invariant (`g V = V`, `g` preserves volume), so
`X(A) = ℓ(A) · I` commutes with the action; hence `X = a id + c π` on `Sym`. Testing on the
non-scalar projection `P = e₀ e₀ᵀ` (here `n ≥ 2` is used) gives `a = 0`, and testing on `I` gives
`c = E`.
-/

open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace LatticeQuantizer
variable {n : ℕ} (b : Module.Basis (Fin n) ℝ (E n))

theorem mem_voronoi_map {g : E n ≃ₗᵢ[ℝ] E n} (hg : ∀ z : E n, g z ∈ lattice b ↔ z ∈ lattice b)
    (x : E n) : g x ∈ voronoi b ↔ x ∈ voronoi b := by
  constructor
  · intro hx z hz
    have := hx (g z) ((hg z).2 hz)
    rwa [← map_sub, g.norm_map, g.norm_map] at this
  · intro hx w hw
    have hw' : g.symm w ∈ lattice b := (hg _).1 (by simpa using hw)
    have := hx _ hw'
    calc ‖g x‖ = ‖x‖ := g.norm_map x
      _ ≤ ‖x - g.symm w‖ := this
      _ = ‖g x - w‖ := by
        rw [← g.norm_map (x - g.symm w), map_sub, LinearIsometryEquiv.apply_symm_apply]

/-- The linear functional `ℓ(A) = ∫_V ⟪x, A x⟫` (the matrix `∫_V x xᵀ` paired with `A`). -/
def ell : (E n →L[ℝ] E n) →ₗ[ℝ] ℝ where
  toFun A := ∫ x in voronoi b, ⟪x, A x⟫
  map_add' A B := by
    simp only [ContinuousLinearMap.add_apply, inner_add_right]
    exact integral_add (integrableOn_voronoi b (continuous_id.inner A.continuous))
      (integrableOn_voronoi b (continuous_id.inner B.continuous))
  map_smul' c A := by
    simp only [ContinuousLinearMap.smul_apply, real_inner_smul_right, RingHom.id_apply,
      smul_eq_mul]
    exact integral_const_mul c _

theorem ell_conj {g : E n ≃ₗᵢ[ℝ] E n} (hg : ∀ z : E n, g z ∈ lattice b ↔ z ∈ lattice b)
    (A : E n →L[ℝ] E n) : ell b (conj g A) = ell b A := by
  simp only [ell, LinearMap.coe_mk, AddHom.coe_mk, conj]
  have h1 : ∀ x : E n, ⟪x, ((g.toContinuousLinearEquiv : E n →L[ℝ] E n) ∘L A ∘L
      (g.symm.toContinuousLinearEquiv : E n →L[ℝ] E n)) x⟫ = ⟪g.symm x, A (g.symm x)⟫ := by
    intro x
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [← g.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
  simp_rw [h1]
  have hpre : (g.symm : E n → E n) ⁻¹' voronoi b = voronoi b := by
    ext x
    simp only [Set.mem_preimage]
    rw [← mem_voronoi_map b hg, LinearIsometryEquiv.apply_symm_apply]
  have := (g.symm.measurePreserving).setIntegral_preimage_emb
    g.symm.toHomeomorph.measurableEmbedding (fun y => ⟪y, A y⟫) (voronoi b)
  rw [hpre] at this
  exact this

theorem conj_one (g : E n ≃ₗᵢ[ℝ] E n) : conj g (1 : E n →L[ℝ] E n) = 1 := by
  ext x; simp [conj]

theorem conj_smul (g : E n ≃ₗᵢ[ℝ] E n) (r : ℝ) (A : E n →L[ℝ] E n) :
    conj g (r • A) = r • conj g A := by
  ext x; simp [conj]

/-- **Field (c), whiteness, from the hypothesis of Theorem B**: `∫_V x xᵀ = (E/n) I`. -/
theorem white_of_symmetry (hn : 2 ≤ n) {Γ : Set (E n ≃ₗᵢ[ℝ] E n)} (hΓ : SymmetryHyp b Γ)
    (K : E n →L[ℝ] E n) (hK : IsSym K) :
    ∫ x in voronoi b, ⟪x, K x⟫ = secondMoment b / n * tr K := by
  set X : (E n →L[ℝ] E n) →ₗ[ℝ] (E n →L[ℝ] E n) := (ell b).smulRight (1 : E n →L[ℝ] E n)
  have hX : ∀ A, X A = ell b A • (1 : E n →L[ℝ] E n) := fun A => rfl
  obtain ⟨a, c, hac⟩ := hΓ.commutant X
    (fun A _ => by rw [hX]; exact ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _)).isSymmetric)
    (fun g hg A _ => by rw [hX, hX, conj_smul, conj_one, ell_conj b (hΓ.preserves g hg)])
  have hn' : (n : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                               linarith
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  set e0 : E n := EuclideanSpace.single i0 (1 : ℝ)
  set e1 : E n := EuclideanSpace.single i1 (1 : ℝ)
  have he00 : ⟪e0, e0⟫ = 1 := by simp [e0]
  have he11 : ⟪e1, e1⟫ = 1 := by simp [e1]
  have he01 : ⟪e0, e1⟫ = 0 := by
    rw [EuclideanSpace.inner_single_left]; simp [e1, h01]
  have he10 : ⟪e1, e0⟫ = 0 := by rw [real_inner_comm]; exact he01
  -- evaluation of an operator identity on a basis vector
  have ev : ∀ {F F' : E n →L[ℝ] E n}, F = F' → ∀ u : E n, ⟪u, F u⟫ = ⟪u, F' u⟫ :=
    fun h u => by rw [h]
  set P : E n →L[ℝ] E n := (innerSL ℝ e0).smulRight e0
  have hP : ∀ x, P x = ⟪e0, x⟫ • e0 := fun x => rfl
  have hPsym : IsSym P := by
    intro x y
    simp only [ContinuousLinearMap.coe_coe, hP, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm e0 x]; ring
  -- `a = 0`, using the non-scalar symmetric operator `P`
  have hPa := hac P hPsym
  rw [hX] at hPa
  have h0 := ev hPa e0
  have h1 := ev hPa e1
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, hP, inner_add_right, real_inner_smul_right, he00, he01,
    he11] at h0 h1
  have ha : a = 0 := by linarith
  -- `c = E`, from `K = 1`
  have h1a := hac 1 (IsSelfAdjoint.one _).isSymmetric
  rw [hX] at h1a
  have h2 := ev h1a e0
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_add_right, real_inner_smul_right, he00, tr_one] at h2
  have hell1 : ell b 1 = secondMoment b := by
    simp [ell, secondMoment, real_inner_self_eq_norm_sq]
  rw [hell1, ha, div_self hn'] at h2
  -- conclusion
  have hKa := hac K hK
  rw [hX] at hKa
  have h3 := ev hKa e0
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_add_right, real_inner_smul_right, he00, ha,
    zero_smul, zero_add, mul_one] at h3
  have : ell b K = ∫ x in voronoi b, ⟪x, K x⟫ := rfl
  rw [← this, h3]
  have hc : c = secondMoment b := by linarith
  rw [hc]; ring
end LatticeQuantizer
