import LatticeQuantizer.Gram
import LatticeQuantizer.IntMatrixRank

/-!
# The checker lemmas: from integer generators to the hypotheses of Theorem B

A certificate (the paper's Section 4) gives an integer Gram matrix `A` of `L`, integer
matrices `U_k` with `U_k A U_kᵀ = A`, and a prime `p`. The checkers verify `U_k A U_kᵀ = A`
exactly and bound the commutant of the action `S ↦ U_k S U_kᵀ` on symmetric matrices modulo `p`
by Lemma C (b). This file proves the lemmas that turn those finite checks into the hypotheses of
`theoremB_spec`:

* `finrank_commutantOf_le_cyclic` (Lemma C (b)): over any field, the commutant of a family of
  endomorphisms `R_k` has dimension at most that of the common kernel of the maps
  `R_k T_i - ∑_j a_kij T_j`, for a vector `w` whose images `T_i w` under products `T_i` of the
  `R_k` span the space and any coefficients with `R_k (T_i w) = ∑_j a_kij T_j w`.
* `finrank_comZ_le` (Lemma C (a)): for integer matrices `U_k`, the commutant over a field of
  characteristic zero (`ℝ`) has dimension at most the commutant over any field (`ZMod p`).
* `exists_isometries` (`U_k → Γ`): orthogonal maps `O_k` of `ℝⁿ` with `O_k L = L` whose commutant
  on `Sym` has the dimension of the commutant over `ℝ` of the `S ↦ U_k S U_kᵀ`.
* `certificate_endpoint_int`: the claim of a certificate, from the checked facts and the two
  inputs of the pair-bound certificate (`0 ≤ λ ≤ minNorm b` and `G b < g`).
-/

open MeasureTheory
open scoped RealInnerProductSpace Matrix
noncomputable section
namespace LatticeQuantizer

/-! ## Commutants of families of endomorphisms -/

section Commutant

variable {F W : Type*} [CommRing F] [AddCommGroup W] [Module F W] {r : ℕ}

/-- The commutant `{X | X R_k = R_k X for all k}` of a family of endomorphisms. -/
def commutantOf (R : Fin r → Module.End F W) : Submodule F (Module.End F W) where
  carrier := {X | ∀ k, X * R k = R k * X}
  add_mem' hX hY k := by rw [add_mul, mul_add, hX k, hY k]
  zero_mem' k := by rw [zero_mul, mul_zero]
  smul_mem' c X hX k := by rw [smul_mul_assoc, mul_smul_comm, hX k]

/-- The product `R_{k_1} ⋯ R_{k_m}` along a word `[k_1, …, k_m]`. -/
def wordProd (R : Fin r → Module.End F W) (word : List (Fin r)) : Module.End F W :=
  (word.map R).prod

end Commutant

theorem commute_wordProd {F W : Type*} [CommRing F] [AddCommGroup W] [Module F W] {r : ℕ}
    (R : Fin r → Module.End F W) {X : Module.End F W} (hX : X ∈ commutantOf R)
    (l : List (Fin r)) : Commute X (wordProd R l) := by
  induction l with
  | nil => simp [wordProd]
  | cons k l ih =>
    simp only [wordProd, List.map_cons, List.prod_cons] at ih ⊢
    exact (show Commute X (R k) from hX k).mul_right ih

/-- **Lemma C (b).** Let `R_1, …, R_r` be endomorphisms of a finite-dimensional space `W`, `w ∈ W`,
and `T_i = wordProd R (word i)` (`i < N`) products of the `R_k` such that the vectors `T_i w` span
`W`. If `R_k (T_i w) = ∑_j a_kij • T_j w` for all `k, i`, then for every set `P` of pairs `(k, i)`
the commutant of the `R_k` has dimension at most that of the common kernel of the maps
`R_k T_i - ∑_j a_kij • T_j`, `(k, i) ∈ P`. (Each commuting `X` is determined by `u = X w`, which
lies in that kernel.) -/
theorem finrank_commutantOf_le_cyclic {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {r N : ℕ} (R : Fin r → Module.End F W) (w : W)
    (word : Fin N → List (Fin r))
    (hspan : ⊤ ≤ Submodule.span F (Set.range fun i => wordProd R (word i) w))
    (a : Fin r → Fin N → Fin N → F)
    (ha : ∀ k i, R k (wordProd R (word i) w) = ∑ j, a k i j • wordProd R (word j) w)
    (P : Finset (Fin r × Fin N)) :
    Module.finrank F (commutantOf R) ≤
      Module.finrank F (⨅ q ∈ P, LinearMap.ker
        (R q.1 * wordProd R (word q.2) - ∑ j, a q.1 q.2 j • wordProd R (word j)) :
          Submodule F W) := by
  classical
  set S : Submodule F W := ⨅ q ∈ P, LinearMap.ker
    (R q.1 * wordProd R (word q.2) - ∑ j, a q.1 q.2 j • wordProd R (word j)) with hS
  have hmem : ∀ X : commutantOf R, (X : Module.End F W) w ∈ S := by
    intro X
    rw [hS]
    simp only [Submodule.mem_iInf, LinearMap.mem_ker]
    intro q _
    have hc : Commute (X : Module.End F W)
        (R q.1 * wordProd R (word q.2) - ∑ j, a q.1 q.2 j • wordProd R (word j)) :=
      ((show Commute (X : Module.End F W) (R q.1) from X.2 q.1).mul_right
        (commute_wordProd R X.2 _)).sub_right
        (Commute.sum_right _ _ _ fun j _ => (commute_wordProd R X.2 _).smul_right _)
    have h0 : (R q.1 * wordProd R (word q.2) - ∑ j, a q.1 q.2 j • wordProd R (word j)) w = 0 := by
      rw [LinearMap.sub_apply, Module.End.mul_apply, ha, LinearMap.sum_apply]
      simp
    rw [← Module.End.mul_apply, ← hc.eq, Module.End.mul_apply, h0, map_zero]
  let f : commutantOf R →ₗ[F] S :=
    LinearMap.codRestrict S ((LinearMap.applyₗ w).comp (commutantOf R).subtype) hmem
  refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
  rw [injective_iff_map_eq_zero]
  intro X hX
  have hXw : (X : Module.End F W) w = 0 := congrArg Subtype.val hX
  apply Subtype.ext
  refine LinearMap.ext_on_range (eq_top_iff.2 hspan) fun i => ?_
  rw [← Module.End.mul_apply, (commute_wordProd R X.2 (word i)).eq, Module.End.mul_apply, hXw]
  simp

/-! ## Symmetric matrices and the action of integer matrices -/

section SymMat

variable (K : Type*) [CommRing K] {n r : ℕ}

/-- The symmetric `n × n` matrices over `K`. -/
def symMat (n : ℕ) : Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {S | Sᵀ = S}
  add_mem' {S T} hS hT := by
    simp only [Set.mem_setOf_eq] at *
    rw [Matrix.transpose_add, hS, hT]
  zero_mem' := Matrix.transpose_zero
  smul_mem' c S hS := by
    simp only [Set.mem_setOf_eq] at *
    rw [Matrix.transpose_smul, hS]

/-- `ρ(U) : S ↦ U S Uᵀ` on symmetric matrices over `K`, for an integer matrix `U`
(with its entries mapped to `K`). -/
def rhoZ (U : Matrix (Fin n) (Fin n) ℤ) : Module.End K (symMat K n) where
  toFun S := ⟨U.map (Int.cast : ℤ → K) * (S : Matrix (Fin n) (Fin n) K) *
      (U.map (Int.cast : ℤ → K))ᵀ, by
    show (_ * _ * _)ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, S.2,
      Matrix.mul_assoc]⟩
  map_add' S T := by
    apply Subtype.ext
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c S := by
    apply Subtype.ext
    simp

/-- `Com_K(U_1, …, U_r)`: the `K`-linear maps of the symmetric matrices over `K` commuting with
every `ρ(U_k)`. -/
abbrev comZ (U : Fin r → Matrix (Fin n) (Fin n) ℤ) : Submodule K (Module.End K (symMat K n)) :=
  commutantOf fun k => rhoZ K (U k)

end SymMat

/-! ### Coordinates on symmetric matrices, uniform over every commutative ring -/

section SymCoord

variable (K : Type*) [CommRing K] {n r : ℕ}

/-- Index set `{(i, j) | i ≤ j}` of the coordinates of a symmetric matrix. -/
abbrev SymIdx (n : ℕ) := {q : Fin n × Fin n // q.1 ≤ q.2}

/-- The symmetric matrix with upper-triangular coordinates `v`. -/
def symOfCoord (v : SymIdx n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a c => v ⟨(min a c, max a c), min_le_max⟩

theorem symOfCoord_mem (v : SymIdx n → K) : symOfCoord K v ∈ symMat K n := by
  show (symOfCoord K v)ᵀ = symOfCoord K v
  ext a c
  simp [symOfCoord, min_comm, max_comm]

/-- Coordinates `S ↦ (S i j)_{i ≤ j}` of symmetric matrices. -/
def symCoord : symMat K n ≃ₗ[K] (SymIdx n → K) where
  toFun S q := (S : Matrix (Fin n) (Fin n) K) q.1.1 q.1.2
  invFun v := ⟨symOfCoord K v, symOfCoord_mem K v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv S := by
    apply Subtype.ext
    ext a c
    simp only [symOfCoord, Matrix.of_apply]
    rcases le_total a c with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp only [min_eq_right h, max_eq_left h]
      exact congrFun (congrFun S.2 a) c
  right_inv v := by
    funext q
    simp only [symOfCoord, Matrix.of_apply]
    congr 1
    exact Subtype.ext (Prod.ext (min_eq_left q.2) (max_eq_right q.2))

/-- The basis of `symMat K n` dual to the coordinates `symCoord`. -/
def symBasis : Module.Basis (SymIdx n) K (symMat K n) :=
  (Pi.basisFun K (SymIdx n)).map (symCoord K (n := n)).symm

/-- The integer symmetric matrix of the `j`-th basis vector. -/
def symBasisMat (j : SymIdx n) : Matrix (Fin n) (Fin n) ℤ :=
  symOfCoord ℤ (Pi.single j 1)

theorem symBasis_coe (j : SymIdx n) :
    ((symBasis K j : symMat K n) : Matrix (Fin n) (Fin n) K) =
      (symBasisMat j).map (Int.cast : ℤ → K) := by
  ext a c
  simp only [symBasis, Module.Basis.map_apply, Pi.basisFun_apply, symBasisMat, symOfCoord,
    Matrix.of_apply, Matrix.map_apply]
  show (Pi.single j (1 : K) : SymIdx n → K) _ = (((Pi.single j (1 : ℤ) : SymIdx n → ℤ) _ : ℤ) : K)
  simp only [Pi.single_apply]
  split_ifs <;> simp

/-- The integer matrix of `ρ(U)` in the basis `symBasis`. -/
def rhoMat (U : Matrix (Fin n) (Fin n) ℤ) : Matrix (SymIdx n) (SymIdx n) ℤ :=
  Matrix.of fun i j => (U * symBasisMat j * Uᵀ) i.1.1 i.1.2

theorem toMatrix_rhoZ (U : Matrix (Fin n) (Fin n) ℤ) :
    LinearMap.toMatrix (symBasis K) (symBasis K) (rhoZ K U) =
      (rhoMat U).map (Int.cast : ℤ → K) := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  have hrepr : ∀ S : symMat K n, (symBasis K).repr S i =
      (S : Matrix (Fin n) (Fin n) K) i.1.1 i.1.2 := fun S => rfl
  rw [hrepr]
  show (U.map (Int.cast : ℤ → K) * ((symBasis K j : symMat K n) : Matrix (Fin n) (Fin n) K) *
      (U.map (Int.cast : ℤ → K))ᵀ) i.1.1 i.1.2 = _
  rw [symBasis_coe, ← Matrix.transpose_map]
  show _ = ((U * symBasisMat j * Uᵀ).map (Int.castRingHom K)) i.1.1 i.1.2
  rw [Matrix.map_mul, Matrix.map_mul]
  rfl

theorem mem_comZ_iff_toMatrix (U : Fin r → Matrix (Fin n) (Fin n) ℤ)
    (X : Module.End K (symMat K n)) :
    X ∈ comZ K U ↔ LinearMap.toMatrix (symBasis K) (symBasis K) X ∈ matCom K (fun k => rhoMat (U k)) := by
  show (∀ k, X * rhoZ K (U k) = rhoZ K (U k) * X) ↔ ∀ k, _ = _
  refine forall_congr' fun k => ?_
  rw [← toMatrix_rhoZ, ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul]
  exact (LinearMap.toMatrix (symBasis K) (symBasis K)).injective.eq_iff.symm

theorem finrank_comZ_eq (U : Fin r → Matrix (Fin n) (Fin n) ℤ) :
    Module.finrank K (comZ K U) = Module.finrank K (matCom K (fun k => rhoMat (U k))) := by
  refine LinearEquiv.finrank_eq
    (LinearEquiv.ofSubmodules (LinearMap.toMatrix (symBasis K) (symBasis K)) _ _ ?_)
  ext Y
  rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, mem_comZ_iff_toMatrix]
  simp

end SymCoord

/-- **Lemma C (a).** For integer matrices `U_k`, the dimension of the commutant over a field of
characteristic zero (such as `ℝ`) is at most its dimension over any field (such as `ZMod p`). -/
theorem finrank_comZ_le {K F : Type*} [Field K] [CharZero K] [Field F] {n r : ℕ}
    (U : Fin r → Matrix (Fin n) (Fin n) ℤ) :
    Module.finrank K (comZ K U) ≤ Module.finrank F (comZ F U) := by
  rw [finrank_comZ_eq, finrank_comZ_eq]
  exact finrank_matCom_le _

/-! ## From integer generators to orthogonal maps (`U_k → Γ`) -/

variable {n : ℕ}

/-! ### Conjugate families have commutants of the same dimension -/

theorem finrank_commutantOf_conj {F V V' : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    [AddCommGroup V'] [Module F V'] {r : ℕ} (e : V ≃ₗ[F] V') (R : Fin r → Module.End F V)
    (R' : Fin r → Module.End F V') (h : ∀ k x, e (R k x) = R' k (e x)) :
    Module.finrank F (commutantOf R) = Module.finrank F (commutantOf R') := by
  have h' : ∀ k y, R k (e.symm y) = e.symm (R' k y) := fun k y => by
    apply e.injective
    rw [h, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  refine LinearEquiv.finrank_eq (LinearEquiv.ofSubmodules e.conj _ _ ?_)
  ext Y
  rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap]
  show (∀ k, e.conj.symm Y * R k = R k * e.conj.symm Y) ↔ ∀ k, Y * R' k = R' k * Y
  refine forall_congr' fun k => ?_
  have hc : ∀ x, e.conj.symm Y x = e.symm (Y (e x)) := fun x => by
    rfl
  rw [LinearMap.ext_iff, LinearMap.ext_iff]
  simp only [Module.End.mul_apply, hc]
  constructor
  · intro H y
    have := H (e.symm y)
    simp only [h', LinearEquiv.apply_symm_apply] at this
    exact e.symm.injective this
  · intro H x
    rw [h, H, h']

/-! ### The maps `O_U` and the coordinates `Ψ` -/

section Isometries

variable (b : Module.Basis (Fin n) ℝ (E n))

/-- The linear map `b i ↦ ∑_j U i j • b j`. -/
def basisMapZ (U : Matrix (Fin n) (Fin n) ℤ) : E n →ₗ[ℝ] E n :=
  b.constr ℝ fun i => ∑ j, ((U i j : ℤ) : ℝ) • b j

theorem basisMapZ_basis (U : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    basisMapZ b U (b i) = ∑ j, ((U i j : ℤ) : ℝ) • b j := by
  simp [basisMapZ]

theorem inner_basis_of_gram {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : gram b = A.map (Int.cast : ℤ → ℝ)) (a c : Fin n) : ⟪b a, b c⟫ = (A a c : ℝ) := by
  have := congrFun (congrFun hA a) c
  simpa [gram] using this

theorem inner_basisMapZ {A : Matrix (Fin n) (Fin n) ℤ} (hA : gram b = A.map (Int.cast : ℤ → ℝ))
    {U : Matrix (Fin n) (Fin n) ℤ} (hU : U * A * Uᵀ = A) (x y : E n) :
    ⟪basisMapZ b U x, basisMapZ b U y⟫ = ⟪x, y⟫ := by
  have key : (innerₗ (E n)).compl₁₂ (basisMapZ b U) (basisMapZ b U) = innerₗ (E n) := by
    refine LinearMap.ext_basis b b fun i j => ?_
    simp only [LinearMap.compl₁₂_apply, innerₗ_apply_apply, basisMapZ_basis, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, inner_basis_of_gram b hA]
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => ((M i j : ℤ) : ℝ)) hU
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul] at h
    rw [← h]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  exact DFunLike.congr_fun (DFunLike.congr_fun key x) y

/-- `O_U` as a linear isometry equivalence. -/
def isoZ {A : Matrix (Fin n) (Fin n) ℤ} (hA : gram b = A.map (Int.cast : ℤ → ℝ))
    {U : Matrix (Fin n) (Fin n) ℤ} (hU : U * A * Uᵀ = A) : E n ≃ₗᵢ[ℝ] E n :=
  ((basisMapZ b U).isometryOfInner (inner_basisMapZ b hA hU)).toLinearIsometryEquiv rfl

theorem isoZ_apply {A : Matrix (Fin n) (Fin n) ℤ} (hA : gram b = A.map (Int.cast : ℤ → ℝ))
    {U : Matrix (Fin n) (Fin n) ℤ} (hU : U * A * Uᵀ = A) (x : E n) :
    isoZ b hA hU x = basisMapZ b U x := rfl

theorem isUnit_det_of_gram {A : Matrix (Fin n) (Fin n) ℤ} (hA : gram b = A.map (Int.cast : ℤ → ℝ))
    {U : Matrix (Fin n) (Fin n) ℤ} (hU : U * A * Uᵀ = A) : IsUnit U.det := by
  have hA0 : A.det ≠ 0 := by
    intro h
    have h1 : (gram b).det = 0 := by rw [hA, ← Int.cast_det, h, Int.cast_zero]
    have h2 := covol_sq_eq_det_gram b
    rw [h1] at h2
    exact (pow_pos (covol_pos b) 2).ne' h2
  have h := congrArg Matrix.det hU
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
  have h3 : (U.det * U.det - 1) * A.det = 0 := by linear_combination h
  have h4 : U.det * U.det = 1 := by
    rcases mul_eq_zero.1 h3 with h' | h'
    · linear_combination h'
    · exact absurd h' hA0
  exact isUnit_iff_exists_inv.2 ⟨_, h4⟩

theorem zcomb_mem_lattice (v : Fin n → ℤ) : ∑ j, ((v j : ℤ) : ℝ) • b j ∈ lattice b :=
  Submodule.sum_mem _ fun j _ => by
    rw [Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem image_isoZ {A : Matrix (Fin n) (Fin n) ℤ} (hA : gram b = A.map (Int.cast : ℤ → ℝ))
    {U : Matrix (Fin n) (Fin n) ℤ} (hU : U * A * Uᵀ = A) :
    (isoZ b hA hU : E n → E n) '' (lattice b) = lattice b := by
  set f : E n →ₗ[ℤ] E n := (basisMapZ b U).restrictScalars ℤ with hf
  have himg : (isoZ b hA hU : E n → E n) '' (lattice b) = ((lattice b).map f : Set (E n)) := by
    rw [Submodule.map_coe]; rfl
  suffices hs : (lattice b).map f = lattice b by rw [himg, hs]
  apply le_antisymm
  · rw [lattice, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    show basisMapZ b U (b i) ∈ lattice b
    rw [basisMapZ_basis]
    exact zcomb_mem_lattice b (U i)
  · conv_lhs => rw [lattice]
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hV := Matrix.nonsing_inv_mul U (isUnit_det_of_gram b hA hU)
    refine ⟨∑ j, ((U⁻¹ i j : ℤ) : ℝ) • b j, zcomb_mem_lattice b (U⁻¹ i), ?_⟩
    show basisMapZ b U (∑ j, ((U⁻¹ i j : ℤ) : ℝ) • b j) = b i
    simp only [map_sum, map_smul, basisMapZ_basis, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hc : ∀ l, ∑ j, ((U⁻¹ i j : ℤ) : ℝ) * ((U j l : ℤ) : ℝ) =
        (((1 : Matrix (Fin n) (Fin n) ℤ) i l : ℤ) : ℝ) := by
      intro l
      rw [← hV]
      simp [Matrix.mul_apply]
    simp_rw [← Finset.sum_smul, hc, Matrix.one_apply]
    simp

theorem innerₗ_nondegenerate : (innerₗ (E n) : LinearMap.BilinForm ℝ (E n)).Nondegenerate :=
  ⟨fun x hx => by simpa using hx x, fun y hy => by simpa using hy y⟩

/-- The basis dual to `b` for the inner product. -/
def dualB : Module.Basis (Fin n) ℝ (E n) :=
  LinearMap.BilinForm.dualBasis (innerₗ (E n)) innerₗ_nondegenerate b

theorem inner_dualB (a j : Fin n) : ⟪dualB b a, b j⟫ = if j = a then 1 else 0 :=
  LinearMap.BilinForm.apply_dualBasis_left innerₗ_nondegenerate b a j

theorem inner_dualB' (i a : Fin n) : ⟪b i, dualB b a⟫ = if i = a then 1 else 0 := by
  rw [real_inner_comm, inner_dualB]

/-- The operator `x ↦ ∑_{a,c} S a c ⟪d c, x⟫ d a` (`d` the dual basis), with `⟪b i, K b j⟫ = S i j`. -/
def opOf (S : Matrix (Fin n) (Fin n) ℝ) : E n →L[ℝ] E n :=
  ∑ a, ∑ c, S a c • (innerSL ℝ (dualB b c)).smulRight (dualB b a)

theorem opOf_apply (S : Matrix (Fin n) (Fin n) ℝ) (x : E n) :
    opOf b S x = ∑ a, ∑ c, (S a c * ⟪dualB b c, x⟫) • dualB b a := by
  simp [opOf, smul_smul]

theorem isSym_opOf (S : Matrix (Fin n) (Fin n) ℝ) (hS : Sᵀ = S) : IsSym (opOf b S) := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, opOf_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  have : S c a = S a c := congrFun (congrFun hS a) c
  rw [this, real_inner_comm (dualB b a) x]
  ring

/-- `Ψ(K) i j = ⟪b i, K (b j)⟫`. -/
def psiLin : symSub n →ₗ[ℝ] symMat ℝ n where
  toFun K := ⟨Matrix.of fun i j => ⟪b i, (K : E n →L[ℝ] E n) (b j)⟫, by
    show Matrix.transpose _ = _
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    have := K.2 (b j) (b i)
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [← this, real_inner_comm]⟩
  map_add' K L := by
    apply Subtype.ext
    ext i j
    simp [inner_add_right]
  map_smul' c K := by
    apply Subtype.ext
    ext i j
    simp [inner_smul_right]

theorem psiLin_apply (K : symSub n) (i j : Fin n) :
    ((psiLin b K : symMat ℝ n) : Matrix (Fin n) (Fin n) ℝ) i j =
      ⟪b i, (K : E n →L[ℝ] E n) (b j)⟫ := rfl

theorem psiLin_injective : Function.Injective (psiLin b) := by
  intro K L hKL
  apply Subtype.ext
  apply ContinuousLinearMap.coe_injective
  refine b.ext fun j => InnerProductSpace.ext_inner_left_basis b fun i => ?_
  have := congrFun (congrFun (congrArg Subtype.val hKL) i) j
  exact this

theorem psiLin_surjective : Function.Surjective (psiLin b) := by
  intro S
  refine ⟨⟨opOf b S, isSym_opOf b S S.2⟩, ?_⟩
  apply Subtype.ext
  ext i j
  rw [psiLin_apply]
  simp only [opOf_apply, inner_sum, real_inner_smul_right, inner_dualB, inner_dualB', mul_ite,
    mul_one, mul_zero]
  simp [Finset.sum_ite_irrel]

/-- `Ψ` as a linear equivalence. -/
def psiEquiv : symSub n ≃ₗ[ℝ] symMat ℝ n :=
  LinearEquiv.ofBijective (psiLin b) ⟨psiLin_injective b, psiLin_surjective b⟩

theorem psiLin_rho {A : Matrix (Fin n) (Fin n) ℤ} (hA : gram b = A.map (Int.cast : ℤ → ℝ))
    {U : Matrix (Fin n) (Fin n) ℤ} (hU : U * A * Uᵀ = A) (K : symSub n) :
    psiLin b (rho (isoZ b hA hU).symm K) = rhoZ ℝ U (psiLin b K) := by
  apply Subtype.ext
  ext i j
  rw [psiLin_apply]
  show ⟪b i, conj (isoZ b hA hU).symm (K : E n →L[ℝ] E n) (b j)⟫ =
    (U.map (Int.cast : ℤ → ℝ) * ((psiLin b K : symMat ℝ n) : Matrix (Fin n) (Fin n) ℝ) *
      (U.map (Int.cast : ℤ → ℝ))ᵀ) i j
  rw [conj_apply, LinearIsometryEquiv.symm_symm, ← LinearIsometryEquiv.inner_map_eq_flip,
    isoZ_apply, isoZ_apply, basisMapZ_basis, basisMapZ_basis]
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, psiLin_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  ring

end Isometries

set_option synthInstance.maxHeartbeats 80000 in
/-- **`U_k → Γ`.** Let `A` be the Gram matrix of the basis `b` and let `U_k` be integer matrices with
`U_k A U_kᵀ = A`. Then there are orthogonal maps (linear isometries) `O_k` of `ℝⁿ`, each mapping
`L` onto `L`, whose commutant on `Sym` has the dimension of the commutant over `ℝ` of the maps
`S ↦ U_k S U_kᵀ`. (Concretely `O_k b_i = ∑_j (U_k)_ij b_j`, and `Γ` is the set of their inverses.) -/
theorem exists_isometries (b : Module.Basis (Fin n) ℝ (E n)) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : gram b = A.map (Int.cast : ℤ → ℝ)) {r : ℕ} (U : Fin r → Matrix (Fin n) (Fin n) ℤ)
    (hU : ∀ k, U k * A * (U k)ᵀ = A) :
    ∃ Γ : Set (E n ≃ₗᵢ[ℝ] E n), (∀ g ∈ Γ, (g : E n → E n) '' (lattice b) = lattice b) ∧
      Module.finrank ℝ (commutant Γ) = Module.finrank ℝ (comZ ℝ U) := by
  refine ⟨Set.range fun k => (isoZ b hA (hU k)).symm, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    have h := image_isoZ b hA (hU k)
    calc ((isoZ b hA (hU k)).symm : E n → E n) '' lattice b =
        ((isoZ b hA (hU k)).symm : E n → E n) '' ((isoZ b hA (hU k) : E n → E n) '' lattice b) := by
          rw [h]
      _ = lattice b := by rw [Set.image_image]; simp
  · have hc : commutant (Set.range fun k => (isoZ b hA (hU k)).symm) =
        commutantOf (F := ℝ) (W := symSub n) fun k => rho (isoZ b hA (hU k)).symm := by
      ext X
      show (∀ g ∈ Set.range fun k => (isoZ b hA (hU k)).symm, X * rho g = rho g * X) ↔
        ∀ k, X * rho (isoZ b hA (hU k)).symm = rho (isoZ b hA (hU k)).symm * X
      exact Set.forall_mem_range
    rw [hc]
    exact finrank_commutantOf_conj (F := ℝ) (V := symSub n) (V' := symMat ℝ n) (psiEquiv b) _ _ fun k K => psiLin_rho b hA (hU k) K

/-- Linear algebra, stated for a general `M` (as `mem_span_pair_of_finrank_two`). -/
theorem two_le_finrank_of_pair {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] (p : Submodule ℝ M) (C : Submodule ℝ (Module.End ℝ p))
    {a c : Module.End ℝ p} (ha : a ∈ C) (hc : c ∈ C)
    (hind : ∀ s t : ℝ, s • a + t • c = 0 → s = 0 ∧ t = 0) : 2 ≤ Module.finrank ℝ C := by
  have hli : LinearIndependent ℝ ![a, c] := LinearIndependent.pair_iff.2 hind
  have hle : Submodule.span ℝ (Set.range ![a, c]) ≤ C := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ha
    · exact hc
  have h2 := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli] at h2
  simpa using h2

/-- The commutant always contains the identity and the projection `π`, so it has dimension at
least 2 (Lemma C (c)). -/
theorem two_le_finrank_commutant (hn : 2 ≤ n) (Γ : Set (E n ≃ₗᵢ[ℝ] E n)) :
    2 ≤ Module.finrank ℝ (commutant Γ) := by
  exact two_le_finrank_of_pair (symSub n) (commutant Γ) (one_mem_commutant Γ)
    (piS_mem_commutant Γ) (indep_one_piS hn)

/-- **The claim of a certificate, from what the checkers verify.** Let `b` be a basis of `ℝⁿ`
(`n ≥ 2`) whose Gram matrix is the integer matrix `A`, let `U_k` be integer matrices with
`U_k A U_kᵀ = A`, and let `p` be a prime for which the commutant of the maps `S ↦ U_k S U_kᵀ` on
symmetric matrices over `ZMod p` has dimension at most 2 (what the checkers certify by Lemma C (b),
`finrank_commutantOf_le_cyclic`). If `0 ≤ λ ≤ minNorm b`, `0 < g`, `G(L) < g` (the two inputs of
the pair-bound certificate) and `(2(n+1)(n+2) g)^n det A ≤ (n λ)^n` (inequality (7)), then `L` is a
strict local minimum of `G`. -/
theorem certificate_endpoint_int (b : Module.Basis (Fin n) ℝ (E n)) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : gram b = A.map (Int.cast : ℤ → ℝ))
    {r : ℕ} (U : Fin r → Matrix (Fin n) (Fin n) ℤ) (hU : ∀ k, U k * A * (U k)ᵀ = A)
    (p : ℕ) [Fact p.Prime] (hcom : Module.finrank (ZMod p) (comZ (ZMod p) U) ≤ 2)
    {lam g : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam ≤ minNorm b) (hg : 0 < g) (hG : G b < g)
    (h7 : (2 * (n + 1) * (n + 2) * g) ^ n * (A.det : ℝ) ≤ (n * lam) ^ n) :
    IsStrictLocalMinNSM b := by
  obtain ⟨Γ, hL, hdim⟩ := exists_isometries b A hA U hU
  have hle : Module.finrank ℝ (commutant Γ) ≤ 2 :=
    hdim ▸ (finrank_comZ_le (K := ℝ) (F := ZMod p) U).trans hcom
  have hcom2 : Module.finrank ℝ (commutant Γ) = 2 :=
    le_antisymm hle (two_le_finrank_commutant hn Γ)
  refine certificate_endpoint b hn hL hcom2 hg hG ?_
  have hdet : (gram b).det = (A.det : ℝ) := by
    rw [hA, ← Int.cast_det]
  rw [hdet]
  refine h7.trans ?_
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact pow_le_pow_left₀ (mul_nonneg hn0 hlam0) (mul_le_mul_of_nonneg_left hlam hn0) n

end LatticeQuantizer
