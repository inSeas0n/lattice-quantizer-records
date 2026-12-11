import Mathlib

/-!
# Ranks of integer matrices over different fields

For an integer matrix `M`, the rank of `M` mapped to any field `F` is at most its rank mapped to a
field `K` of characteristic zero (a nonzero `r × r` minor over `F` is a nonzero integer, hence
nonzero in `K`). Consequently the kernel over `K` has dimension at most the kernel over `F`.
We apply this to the commutant `{Y | Y P_k = P_k Y}` of a family of integer square matrices.
-/

namespace LatticeQuantizer

open Matrix Module

section IntMatrixRank

variable {m p : Type*} [Fintype m] [Fintype p]
  {K F : Type*} [Field K] [CharZero K] [Field F]

/-- The rank of an integer matrix over any field is at most its rank over a field of
characteristic zero (the "minors" argument). -/
theorem rank_map_int_le (M : Matrix m p ℤ) :
    (M.map (Int.cast : ℤ → F)).rank ≤ (M.map (Int.cast : ℤ → K)).rank := by
  classical
  set MF := M.map (Int.cast : ℤ → F) with hMF
  -- independent columns over `F`
  obtain ⟨κ, a, ha, hspa, hlia⟩ : ∃ (κ : Type _) (a : κ → p), Function.Injective a ∧
      Submodule.span F (Set.range (MF.col ∘ a)) = Submodule.span F (Set.range MF.col) ∧
      LinearIndependent F (MF.col ∘ a) := exists_linearIndependent' F MF.col
  have : Fintype κ := Fintype.ofInjective a ha
  have hrF : MF.rank = Fintype.card κ := by
    rw [rank_eq_finrank_span_cols, ← hspa, finrank_span_eq_card hlia]
  set A1 := MF.submatrix id a with hA1
  have hA1col : A1.col = MF.col ∘ a := by funext j i; rfl
  have hr1 : A1.rank = Fintype.card κ := by
    rw [rank_eq_finrank_span_cols, hA1col, finrank_span_eq_card hlia]
  -- independent rows of `A1`
  obtain ⟨l, c, hc, hspc, hlic⟩ : ∃ (l : Type _) (c : l → m), Function.Injective c ∧
      Submodule.span F (Set.range (A1.row ∘ c)) = Submodule.span F (Set.range A1.row) ∧
      LinearIndependent F (A1.row ∘ c) := exists_linearIndependent' F A1.row
  have : Fintype l := Fintype.ofInjective c hc
  have hcard : Fintype.card l = Fintype.card κ := by
    rw [← hr1, rank_eq_finrank_span_row, ← hspc, finrank_span_eq_card hlic]
  let e : l ≃ κ := Fintype.equivOfCardEq hcard
  set N : Matrix κ κ ℤ := M.submatrix (c ∘ e.symm) a with hN
  have hNF : LinearIndependent F (N.map (Int.cast : ℤ → F)).row := by
    have : (N.map (Int.cast : ℤ → F)).row = (A1.row ∘ c) ∘ e.symm := by funext i j; rfl
    rw [this]
    exact hlic.comp e.symm e.symm.injective
  rw [linearIndependent_rows_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hNF
  have hdetF : (N.map (Int.cast : ℤ → F)).det = ((N.det : ℤ) : F) := by
    rw [Int.cast_det]
  have hdet : N.det ≠ 0 := by
    intro h; apply hNF; rw [hdetF, h, Int.cast_zero]
  have hNK : IsUnit (N.map (Int.cast : ℤ → K)) := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← Int.cast_det]
    exact_mod_cast hdet
  have hrK : (N.map (Int.cast : ℤ → K)).rank = Fintype.card κ := by
    rw [rank_of_isUnit _ hNK]
  rw [hrF, ← hrK]
  exact rank_submatrix_le (M.map (Int.cast : ℤ → K)) (c ∘ e.symm) a

/-- The kernel of an integer matrix over a field of characteristic zero has dimension at most
its kernel over any field. -/
theorem finrank_ker_map_int_le (M : Matrix m p ℤ) :
    finrank K (LinearMap.ker (M.map (Int.cast : ℤ → K)).mulVecLin) ≤
      finrank F (LinearMap.ker (M.map (Int.cast : ℤ → F)).mulVecLin) := by
  have hK := LinearMap.finrank_range_add_finrank_ker (M.map (Int.cast : ℤ → K)).mulVecLin
  have hF := LinearMap.finrank_range_add_finrank_ker (M.map (Int.cast : ℤ → F)).mulVecLin
  have h := rank_map_int_le (K := K) (F := F) M
  rw [Matrix.rank, Matrix.rank] at h
  rw [Module.finrank_fintype_fun_eq_card] at hK hF
  omega

end IntMatrixRank

section MatCom

variable (K : Type*) [CommRing K] {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}

/-- The commutant `{Y | Y P_k = P_k Y}` over `K` of a family of integer square matrices. -/
def matCom (P : Fin r → Matrix ι ι ℤ) : Submodule K (Matrix ι ι K) where
  carrier := {Y | ∀ k, Y * (P k).map (Int.cast : ℤ → K) = (P k).map (Int.cast : ℤ → K) * Y}
  add_mem' {Y Z} hY hZ k := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.add_mul, Matrix.mul_add, hY k, hZ k]
  zero_mem' k := by simp
  smul_mem' c Y hY k := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.smul_mul, Matrix.mul_smul, hY k]

/-- The integer matrix of the linear conditions `Y P_k - P_k Y = 0` on the entries of `Y`. -/
def comMat (P : Fin r → Matrix ι ι ℤ) : Matrix (Fin r × ι × ι) (ι × ι) ℤ :=
  Matrix.of fun q x => (if x.1 = q.2.1 then P q.1 x.2 q.2.2 else 0) -
    (if x.2 = q.2.2 then P q.1 q.2.1 x.1 else 0)

/-- Vectorization of square matrices. -/
def vecEquiv : Matrix ι ι K ≃ₗ[K] (ι × ι → K) where
  toFun Y x := Y x.1 x.2
  invFun v := Matrix.of fun i j => v (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable {K}

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem vecEquiv_apply (Y : Matrix ι ι K) (x : ι × ι) : vecEquiv K Y x = Y x.1 x.2 := rfl

theorem comMat_mulVec (P : Fin r → Matrix ι ι ℤ) (Y : Matrix ι ι K) (k : Fin r) (a c : ι) :
    ((comMat P).map (Int.cast : ℤ → K) *ᵥ vecEquiv K Y) (k, a, c) =
      (Y * (P k).map (Int.cast : ℤ → K) - (P k).map (Int.cast : ℤ → K) * Y) a c := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, comMat, Matrix.map_apply,
    Matrix.of_apply, Int.cast_sub, Int.cast_ite, Int.cast_zero, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Matrix.sub_apply, Matrix.mul_apply, vecEquiv_apply]
  rw [Finset.sum_comm (f := fun x y => if x = a then ((P k y c : ℤ) : K) * Y x y else 0)]
  simp [mul_comm]

theorem mem_matCom_iff (P : Fin r → Matrix ι ι ℤ) (Y : Matrix ι ι K) :
    Y ∈ matCom K P ↔ vecEquiv K Y ∈ LinearMap.ker ((comMat P).map (Int.cast : ℤ → K)).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h
    funext ⟨k, a, c⟩
    rw [comMat_mulVec, h k, sub_self]
    rfl
  · intro h k
    rw [← sub_eq_zero]
    ext a c
    have := congrFun h (k, a, c)
    rw [comMat_mulVec] at this
    exact this

theorem finrank_matCom_eq (P : Fin r → Matrix ι ι ℤ) :
    finrank K (matCom K P) =
      finrank K (LinearMap.ker ((comMat P).map (Int.cast : ℤ → K)).mulVecLin) := by
  refine LinearEquiv.finrank_eq (LinearEquiv.ofSubmodules (vecEquiv K) _ _ ?_)
  ext v
  rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, mem_matCom_iff]
  simp

variable {F : Type*} [Field F]

/-- For integer matrices `P_k`, the commutant over a field of characteristic zero has dimension at
most the commutant over any field. -/
theorem finrank_matCom_le {K : Type*} [Field K] [CharZero K] (P : Fin r → Matrix ι ι ℤ) :
    finrank K (matCom K P) ≤ finrank F (matCom F P) := by
  rw [finrank_matCom_eq, finrank_matCom_eq]
  exact finrank_ker_map_int_le _

end MatCom

end LatticeQuantizer
