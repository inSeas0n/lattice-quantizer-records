import LatticeQuantizer.Perturb

/-!
# Step (ii) of the proof of Theorem B: invariant quadratic forms on `Sym` are isotropic

`isotropic_of_invariant`: under `SymmetryHyp`, a `Γ`-invariant bilinear form `B` on operators
satisfies `B(K, K) = a tr(K²) + c (tr K)²` on `Sym`.

Route: with the frame `E_ij = (e_i e_jᵀ + e_j e_iᵀ)/2` (`frame_expand`: `A = ∑ A_ij E_ij` for
symmetric `A`), the map `X(A) = ∑_{ij} B(A, E_ij) E_ij` maps `Sym` to `Sym`, commutes with the
action of `Γ`, and `B(K, K) = tr(K X(K))`. By the commutant hypothesis `X = a id + c π` on `Sym`.
(This replaces the written proof's appeal to a self-adjoint representing operator on `Sym₀`.)
-/

open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace LatticeQuantizer
variable {n : ℕ}

/-- The standard orthonormal basis of `ℝⁿ`. -/
abbrev ob : OrthonormalBasis (Fin n) ℝ (E n) := EuclideanSpace.basisFun (Fin n) ℝ

/-- `rk u v = u vᵀ`, i.e. `x ↦ ⟪v, x⟫ u`. -/
def rk (u v : E n) : E n →L[ℝ] E n := (innerSL ℝ v).smulRight u

theorem rk_apply (u v x : E n) : rk u v x = ⟪v, x⟫ • u := rfl

/-- The frame `E_ij = (e_i e_jᵀ + e_j e_iᵀ)/2` of `Sym`. -/
def Ef (i j : Fin n) : E n →L[ℝ] E n := (2⁻¹ : ℝ) • (rk (ob i) (ob j) + rk (ob j) (ob i))

theorem Ef_apply (i j : Fin n) (x : E n) :
    Ef i j x = (2⁻¹ : ℝ) • (⟪ob j, x⟫ • ob i + ⟪ob i, x⟫ • ob j) := rfl

theorem isSym_Ef (i j : Fin n) : IsSym (Ef i j) := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, Ef_apply, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  simp only [conj_trivial]
  rw [real_inner_comm x (ob i), real_inner_comm x (ob j)]
  ring

theorem ob_inner (i j : Fin n) : ⟪(ob : OrthonormalBasis (Fin n) ℝ (E n)) i, ob j⟫ =
    if i = j then 1 else 0 := by
  have := orthonormal_iff_ite.mp (ob : OrthonormalBasis (Fin n) ℝ (E n)).orthonormal i j
  simpa using this

/-- Frame expansion: a symmetric `A` is `∑_{i,j} A_ij E_ij`. -/
theorem frame_expand (A : E n →L[ℝ] E n) (hA : IsSym A) :
    ∑ i, ∑ j, ⟪ob i, A (ob j)⟫ • Ef i j = A := by
  refine ContinuousLinearMap.coe_injective
    ((ob : OrthonormalBasis (Fin n) ℝ (E n)).toBasis.ext fun l => ?_)
  simp only [ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_sum',
    ContinuousLinearMap.coe_smul', Finset.sum_apply, Pi.smul_apply, Ef_apply, ob_inner,
    smul_add, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hsym : ∀ i, ⟪ob l, A (ob i)⟫ = ⟪ob i, A (ob l)⟫ := fun i => by
    have := hA (ob l) (ob i)
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [← this, real_inner_comm]
  have h2 : ∑ x, ∑ x_1, (if x = l then ⟪ob x, A (ob x_1)⟫ • (2⁻¹ : ℝ) • (ob x_1 : E n) else 0) =
      ∑ x_1, ⟪ob l, A (ob x_1)⟫ • (2⁻¹ : ℝ) • (ob x_1 : E n) := by
    rw [Finset.sum_eq_single l]
    · simp
    · intro c _ hc; simp [hc]
    · simp
  rw [h2]
  simp_rw [hsym, ← Finset.sum_add_distrib]
  have : ∀ i, ⟪ob i, A (ob l)⟫ • (2⁻¹ : ℝ) • (ob i : E n) + ⟪ob i, A (ob l)⟫ • (2⁻¹ : ℝ) • ob i =
      ⟪ob i, A (ob l)⟫ • ob i := fun i => by
    rw [smul_smul, ← add_smul]; congr 1; ring
  simp_rw [this]
  exact (ob : OrthonormalBasis (Fin n) ℝ (E n)).sum_repr' (A (ob l))

theorem isSym_iff (A : E n →L[ℝ] E n) : IsSym A ↔ IsSelfAdjoint A :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.symm

theorem isSym_sum {ι : Type*} (s : Finset ι) (f : ι → E n →L[ℝ] E n) (hf : ∀ i ∈ s, IsSym (f i)) :
    IsSym (∑ i ∈ s, f i) := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.sum_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := hf i hi x y
  simpa using this

theorem isSym_smul (r : ℝ) {A : E n →L[ℝ] E n} (hA : IsSym A) : IsSym (r • A) := by
  intro x y
  have := hA x y
  simp only [ContinuousLinearMap.coe_coe] at this
  simp [ContinuousLinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right, this]

theorem tr_sum {ι : Type*} (s : Finset ι) (f : ι → E n →L[ℝ] E n) :
    tr (∑ i ∈ s, f i) = ∑ i ∈ s, tr (f i) := by
  simp [tr, map_sum]

theorem tr_add (A B : E n →L[ℝ] E n) : tr (A + B) = tr A + tr B := by simp [tr]

theorem tr_comp_Ef (A : E n →L[ℝ] E n) (hA : IsSym A) (i j : Fin n) :
    tr (A ∘L Ef i j) = ⟪ob i, A (ob j)⟫ := by
  rw [tr, LinearMap.trace_eq_sum_inner _ ob]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, Ef_apply, ob_inner,
    map_smul, map_add, inner_smul_right, inner_add_right, ite_smul, one_smul, zero_smul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ k, ⟪(ob : OrthonormalBasis (Fin n) ℝ (E n)) k,
      A (if j = k then (ob i : E n) else 0)⟫ = ⟪ob j, A (ob i)⟫ := by
    rw [Finset.sum_eq_single j] <;> simp +contextual [eq_comm]
  have h2 : ∑ k, ⟪(ob : OrthonormalBasis (Fin n) ℝ (E n)) k,
      A (if i = k then (ob j : E n) else 0)⟫ = ⟪ob i, A (ob j)⟫ := by
    rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]
  rw [h1, h2]
  have := hA (ob j) (ob i)
  simp only [ContinuousLinearMap.coe_coe] at this
  have e : ⟪(ob : OrthonormalBasis (Fin n) ℝ (E n)) j, A (ob i)⟫ = ⟪ob i, A (ob j)⟫ := by
    rw [← this, real_inner_comm]
  rw [e]
  ring

theorem conj_symm_conj (g : E n ≃ₗᵢ[ℝ] E n) (A : E n →L[ℝ] E n) : conj g (conj g.symm A) = A := by
  ext x; simp [conj]

theorem conj_apply (g : E n ≃ₗᵢ[ℝ] E n) (A : E n →L[ℝ] E n) (x : E n) :
    conj g A x = g (A (g.symm x)) := rfl

theorem isSym_conj (g : E n ≃ₗᵢ[ℝ] E n) {A : E n →L[ℝ] E n} (hA : IsSym A) : IsSym (conj g A) := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, conj_apply]
  have := hA (g.symm x) (g.symm y)
  simp only [ContinuousLinearMap.coe_coe] at this
  rw [← g.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply, this,
    ← g.inner_map_map, LinearIsometryEquiv.apply_symm_apply]

theorem conj_sum (g : E n ≃ₗᵢ[ℝ] E n) {ι : Type*} (s : Finset ι) (f : ι → E n →L[ℝ] E n) :
    conj g (∑ i ∈ s, f i) = ∑ i ∈ s, conj g (f i) := by
  ext x; simp [conj_apply, map_sum]

theorem conj_smul' (g : E n ≃ₗᵢ[ℝ] E n) (r : ℝ) (A : E n →L[ℝ] E n) :
    conj g (r • A) = r • conj g A := by
  ext x; simp [conj_apply]

theorem conj_entry (g : E n ≃ₗᵢ[ℝ] E n) (i j k l : Fin n) :
    ⟪ob k, conj g.symm (Ef i j) (ob l)⟫ = ⟪ob i, conj g (Ef k l) (ob j)⟫ := by
  have hgs : ∀ u v : E n, ⟪u, g.symm v⟫ = ⟪g u, v⟫ := fun u v => by
    rw [← g.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  have hgs' : ∀ u v : E n, ⟪g.symm u, v⟫ = ⟪u, g v⟫ := fun u v => by
    rw [← g.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  have hg : ∀ u v : E n, ⟪u, g v⟫ = ⟪g.symm u, v⟫ := fun u v => (hgs' u v).symm
  simp only [conj_apply, LinearIsometryEquiv.symm_symm]
  rw [hgs, hg, Ef_apply, Ef_apply]
  simp only [map_smul, map_add, inner_smul_right, inner_add_right, real_inner_smul_right, hgs,
    hgs']
  rw [real_inner_comm (ob i) (g (ob k)), real_inner_comm (g (ob l)) (ob j)]
  ring

theorem sum4_comm {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → Fin n → Fin n → M) :
    ∑ k, ∑ l, ∑ x, ∑ j, f k l x j = ∑ x, ∑ j, ∑ k, ∑ l, f k l x j := by
  calc ∑ k, ∑ l, ∑ x, ∑ j, f k l x j = ∑ k, ∑ x, ∑ l, ∑ j, f k l x j :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ x, ∑ k, ∑ l, ∑ j, f k l x j := Finset.sum_comm
    _ = ∑ x, ∑ k, ∑ j, ∑ l, f k l x j :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ x, ∑ j, ∑ k, ∑ l, f k l x j := Finset.sum_congr rfl fun x _ => Finset.sum_comm

/-- **(ii) of the proof of Theorem B.** A `Γ`-invariant symmetric bilinear form on operators is,
on `Sym`, `a tr(K²) + c (tr K)²`; in particular it is `a tr(K²)` on `Sym₀`. -/
theorem isotropic_of_invariant (b : Module.Basis (Fin n) ℝ (E n)) {Γ : Set (E n ≃ₗᵢ[ℝ] E n)}
    (hΓ : SymmetryHyp b Γ) (Bf : LinearMap.BilinForm ℝ (E n →L[ℝ] E n))
    (hinv : ∀ g ∈ Γ, ∀ A C, Bf (conj g A) (conj g C) = Bf A C) :
    ∃ a c : ℝ, ∀ K, IsSym K → Bf K K = a * tr (K ∘L K) + c * tr K ^ 2 := by
  set X : (E n →L[ℝ] E n) →ₗ[ℝ] (E n →L[ℝ] E n) :=
    ∑ i, ∑ j, (Bf.flip (Ef i j)).smulRight (Ef i j) with hXdef
  have hX : ∀ A, X A = ∑ i, ∑ j, Bf A (Ef i j) • Ef i j := fun A => by
    simp [hXdef, LinearMap.sum_apply]
  have hXsym : ∀ A, IsSym (X A) := fun A => by
    rw [hX]
    exact isSym_sum _ _ fun i _ => isSym_sum _ _ fun j _ => isSym_smul _ (isSym_Ef i j)
  have hcomm : ∀ g ∈ Γ, ∀ K, IsSym K → X (conj g K) = conj g (X K) := by
    intro g hg K _
    have hB : ∀ i j, Bf (conj g K) (Ef i j) =
        ∑ k, ∑ l, ⟪ob k, conj g.symm (Ef i j) (ob l)⟫ * Bf K (Ef k l) := by
      intro i j
      have h1 := hinv g hg K (conj g.symm (Ef i j))
      rw [conj_symm_conj] at h1
      rw [h1]
      conv_lhs => rw [← frame_expand (conj g.symm (Ef i j)) (isSym_conj _ (isSym_Ef i j))]
      simp [map_sum, map_smul]
    rw [hX, hX, conj_sum]
    have hR : ∀ k, conj g (∑ l, Bf K (Ef k l) • Ef k l) = ∑ l, Bf K (Ef k l) • conj g (Ef k l) :=
      fun k => by rw [conj_sum]; exact Finset.sum_congr rfl fun l _ => conj_smul' _ _ _
    simp only [hR, hB, conj_entry]
    conv_rhs =>
      enter [2, k, 2, l]
      rw [← frame_expand (conj g (Ef k l)) (isSym_conj _ (isSym_Ef k l)), Finset.smul_sum]
    simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
    refine Eq.trans ?_ (sum4_comm fun k l x j =>
      (Bf K (Ef k l) * ⟪ob x, conj g (Ef k l) (ob j)⟫) • Ef x j).symm
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
    refine (Finset.sum_smul (R := ℝ) (M := E n →L[ℝ] E n)).trans (Finset.sum_congr rfl fun k _ => ?_)
    refine (Finset.sum_smul (R := ℝ) (M := E n →L[ℝ] E n)).trans (Finset.sum_congr rfl fun l _ => ?_)
    rw [mul_comm]
  obtain ⟨a, c, hac⟩ := hΓ.commutant X (fun A _ => hXsym A) hcomm
  refine ⟨a, c / n, fun K hK => ?_⟩
  have e1 : Bf K K = ∑ i, ∑ j, ⟪ob i, K (ob j)⟫ * Bf K (Ef i j) := by
    calc Bf K K = Bf K (∑ i, ∑ j, ⟪ob i, K (ob j)⟫ • Ef i j) := by rw [frame_expand K hK]
      _ = _ := by simp [map_sum, map_smul]
  have e2 : tr (K ∘L X K) = ∑ i, ∑ j, ⟪ob i, K (ob j)⟫ * Bf K (Ef i j) := by
    rw [hX]
    have hcs : ∀ {ι : Type} (s : Finset ι) (f : ι → E n →L[ℝ] E n),
        K ∘L (∑ i ∈ s, f i) = ∑ i ∈ s, K ∘L f i := fun s f => by ext x; simp
    simp only [hcs, ContinuousLinearMap.comp_smul, tr_sum, tr_smul, tr_comp_Ef K hK]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e1, ← e2, hac K hK]
  have hK1 : K ∘L (1 : E n →L[ℝ] E n) = K := by ext x; simp
  simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, tr_add, tr_smul, hK1]
  ring
end LatticeQuantizer
