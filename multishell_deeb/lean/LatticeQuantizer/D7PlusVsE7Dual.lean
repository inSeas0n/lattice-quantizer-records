import LatticeQuantizer.Gram
import LatticeQuantizer.ConeDecomp
import LatticeQuantizer.NR16VsBW16

/-!
# 100% Pure-Lean 4 Closed-Form Zero-MC Proof of `G(D_7^+) < G(E_7^*)`

Machine-checked end-to-end inside Lean 4.36.0 + Mathlib (`0 sorry`, standard axioms only:
`propext`, `Classical.choice`, `Quot.sound`), with zero Monte Carlo, zero C++, zero Arb,
and zero numerical discretization.

Architecture:
  * **Part I (Exact `E_7^*` Closed-Form Lower Bound):**
      - Exact integer Gram matrix `e7DualGram` (`det = 64`, `covol = 8`, matching `certs/E7dual.json`),
        exact duality certification against the even `det = 2` `E_7` root Gram matrix `e7RootGram`
        (`e7DualGram * e7RootGram = 2 • I_7`, `e7DualGram_dual_even_E7`), and an explicit concrete
        realization `e7DualBasis : Module.Basis (Fin 7) ℝ (E 7)`.
      - Exact verification of all 56 minimal vectors (`‖v‖² = 3`) and their 1,540 unordered
        pairwise inner products (`756` at `+1/3`, `756` at `-1/3`, `28` at `-1`).
      - 3-line geometric enclosing-cap inclusion `cap_inter_subset_mid_cap` and pairwise
        disjointness `cap_disjoint_of_neg_inner` for `r ≤ 1119/1000 < 3/2`.
      - Exact degree-5 `S^6` spherical cap area formula `s6_cap_fraction_poly` proved directly
        from `Measure.toSphere`, `measurePreserving_split`, and `InnerProductSpace.volume_ball_of_dim_even`.
      - Exact Bathtub radial lower bound `bathtub_radial_lb` and closed-form polynomial
        antiderivative at `R_0 = 1119/1000` certifying `72747945969 / 10^12 < G b` for every
        basis `b` with `gram b = e7DualGram.map Int.cast`.
  * **Part II (Exact `D_7^+` 70-Simplex Volume & NSM Certificate):**
      - Exact `D_7` lattice (`covol = 2`), non-lattice periodic union `D_7^+ = D_7 ∪ (D_7 + (1/2)^7)`
        with kernel proof that `D_7^+` is not a lattice (`d7PlusSet_not_lattice`), fundamental-domain
        involution proving `vol(V(D_7^+)) = 1`, and equivalence of `G_d7Plus` with the `Metric.infDist`
        periodic fundamental-domain NSM (`G_d7Plus_eq_periodic_nsm`).
      - Exact 322,560-fold symmetry decomposition `|S_7| × 2^6` into two clipped orthoschemes
        `C_+` and `C_-`.
      - Exact Dirichlet monomial integrals on `Δ_7`, affine simplex change of variables,
        determinant-free binary edge-bisection, and kernel-decided 70-simplex rational clipping
        proving `G(D_7^+) = 178751 / 2457600`.
  * **Part III (Headline Pure-Lean Separation Theorems):**
      - `d7Plus_lt_e7Dual_zero_mc`: `G_d7Plus + 139 / 10000000 < G b` for every `E_7^*` basis `b`.
      - `d7Plus_periodic_nsm_lt_e7Dual`: `G_d7Plus_periodic + 139 / 10000000 < G b` directly in
        terms of the `Metric.infDist` fundamental-domain integral over `ZSpan.fundamentalDomain d7Basis`.
      - `d7Plus_lt_e7Dual_strict`: `G_d7Plus < G b`.
      - `d7Plus_lt_e7Dual_concrete`: unconditional separation on `e7DualBasis`.
-/

open MeasureTheory Set Finset Metric
open scoped BigOperators RealInnerProductSpace Matrix Nat Pointwise

set_option linter.constructorNameAsVariable false

namespace LatticeQuantizer

-- ============================================================================
-- Part I.1: Exact E_7^* Integer Gram Matrix, Explicit Basis, & 56 Minimal Vectors
-- ============================================================================

/-- Exact integer Gram matrix of `E_7^*` (scaled by 2, matching `certs/E7dual.json`). -/
def e7DualGram : Matrix (Fin 7) (Fin 7) ℤ :=
  !![  3, -1,  1,  1,  1, -1, -1;
      -1,  3,  1, -1,  1,  1,  1;
       1,  1,  3, -1,  1, -1, -1;
       1, -1, -1,  3,  1, -1,  1;
       1,  1,  1,  1,  3, -1,  1;
      -1,  1, -1, -1, -1,  3,  1;
      -1,  1, -1,  1,  1,  1,  3]

/-- Integer-scaled lower/upper triangular LU factors `(12 L) * (6 U) = 72 * e7DualGram`. -/
private def e7DualLInt : Matrix (Fin 7) (Fin 7) ℤ :=
  !![ 12,  0,  0,  0,  0,  0,  0;
      -4, 12,  0,  0,  0,  0,  0;
       4,  6, 12,  0,  0,  0,  0;
       4, -3, -6, 12,  0,  0,  0;
       4,  6,  0,  6, 12,  0,  0;
      -4,  3, -6, -6, -4, 12,  0;
      -4,  3, -6,  6,  4,  6, 12]

private def e7DualUInt : Matrix (Fin 7) (Fin 7) ℤ :=
  !![18, -6,  6,  6,  6, -6, -6;
      0, 16,  8, -4,  8,  4,  4;
      0,  0, 12, -6,  0, -6, -6;
      0,  0,  0, 12,  6, -6,  6;
      0,  0,  0,  0,  9, -3,  3;
      0,  0,  0,  0,  0,  8,  4;
      0,  0,  0,  0,  0,  0,  6]

theorem e7DualGram_det : e7DualGram.det = 64 := by
  have hLU_entry : ∀ i j : Fin 7, (e7DualLInt * e7DualUInt) i j = ((72 : ℤ) • e7DualGram) i j := by
    decide
  have hLU : e7DualLInt * e7DualUInt = (72 : ℤ) • e7DualGram := Matrix.ext hLU_entry
  have hL_tri : e7DualLInt.IsLowerTriangular := by
    intro i j hij
    have hlt : i.val < j.val := OrderDual.toDual_lt_toDual.mp hij
    fin_cases i <;> fin_cases j <;> dsimp at hlt <;> first | omega | rfl
  have hU_tri : e7DualUInt.IsUpperTriangular := by
    intro i j hij
    have hlt : j.val < i.val := hij
    fin_cases i <;> fin_cases j <;> dsimp at hlt <;> first | omega | rfl
  have hdet_mul : (e7DualLInt * e7DualUInt).det = (72 : ℤ) ^ 7 * 64 := by
    rw [Matrix.det_mul,
        Matrix.det_of_isLowerTriangular e7DualLInt hL_tri,
        Matrix.det_of_isUpperTriangular hU_tri]
    decide
  have hdet_smul : ((72 : ℤ) • e7DualGram).det = (72 : ℤ) ^ 7 * e7DualGram.det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  rw [hLU, hdet_smul] at hdet_mul
  omega

/-- Exact integer Gram matrix of the even `E_7` root lattice (`det = 2`, all diagonal entries `2`),
    dual to `e7DualGram` via `e7DualGram * e7RootGram = 2 • I_7`. -/
def e7RootGram : Matrix (Fin 7) (Fin 7) ℤ :=
  !![  2,  1, -1, -1, -1, -1,  1;
       1,  2, -1,  0, -1, -1,  0;
      -1, -1,  2,  1,  0,  1,  0;
      -1,  0,  1,  2,  0,  1, -1;
      -1, -1,  0,  0,  2,  1, -1;
      -1, -1,  1,  1,  1,  2, -1;
       1,  0,  0, -1, -1, -1,  2]

/-- Kernel certification that `e7DualGram` is the exact scale-2 dual Gram matrix of the symmetric,
    even, `det = 2` 7D root lattice `E_7`. -/
theorem e7DualGram_dual_even_E7 :
    e7RootGram = e7RootGramᵀ ∧
    e7DualGram * e7RootGram = (2 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ) ∧
    e7RootGram.det = 2 ∧
    (∀ i : Fin 7, e7RootGram i i = 2) := by
  have hsym : e7RootGram = e7RootGramᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hmul : e7DualGram * e7RootGram = (2 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hdet : e7RootGram.det = 2 := by
    have h1 : (e7DualGram * e7RootGram).det = (2 : ℤ) ^ 7 := by
      rw [hmul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    rw [Matrix.det_mul, e7DualGram_det] at h1
    omega
  have hdiag : ∀ i : Fin 7, e7RootGram i i = 2 := by
    intro i; fin_cases i <;> rfl
  exact ⟨hsym, hmul, hdet, hdiag⟩

/-- The 28 positive-half minimal integer coordinate vectors of `E_7^*`. -/
def e7DualPos28 (i : Fin 28) : Fin 7 → ℤ :=
  match i.val with
  | 0  => ![0, 0, 0, 0, 0, 0, 1]
  | 1  => ![0, 0, 0, 0, 0, 1, 0]
  | 2  => ![0, 0, 0, 0, 1, 0, 0]
  | 3  => ![0, 0, 0, 0, 1, 1, -1]
  | 4  => ![0, 0, 0, 1, 0, 0, 0]
  | 5  => ![0, 0, 0, 1, 0, 1, -1]
  | 6  => ![0, 0, 1, 0, -1, 0, 1]
  | 7  => ![0, 0, 1, 0, 0, 0, 0]
  | 8  => ![0, 0, 1, 1, -1, 0, 0]
  | 9  => ![0, 0, 1, 1, 0, 1, 0]
  | 10 => ![0, 1, -1, 0, 0, -1, 0]
  | 11 => ![0, 1, -1, 0, 0, 0, -1]
  | 12 => ![0, 1, 0, 0, -1, -1, 0]
  | 13 => ![0, 1, 0, 0, 0, 0, 0]
  | 14 => ![0, 1, 0, 1, -1, 0, 0]
  | 15 => ![0, 1, 0, 1, 0, 0, -1]
  | 16 => ![1, 0, -1, -1, 0, -1, 1]
  | 17 => ![1, 0, -1, -1, 0, 0, 0]
  | 18 => ![1, 0, 0, -1, -1, -1, 1]
  | 19 => ![1, 0, 0, -1, 0, 0, 1]
  | 20 => ![1, 0, 0, 0, -1, 0, 1]
  | 21 => ![1, 0, 0, 0, 0, 0, 0]
  | 22 => ![1, 1, -1, -1, -1, -1, 1]
  | 23 => ![1, 1, -1, -1, 0, -1, 0]
  | 24 => ![1, 1, -1, 0, -1, -1, 0]
  | 25 => ![1, 1, -1, 0, 0, 0, 0]
  | 26 => ![1, 1, 0, 0, -1, -1, 1]
  | _  => ![1, 1, 0, 0, -1, 0, 0]

/-- All 56 minimal integer coordinate vectors of `E_7^*` (`e7DualPos28` and their negatives). -/
def e7DualMinCoords (i : Fin 56) : Fin 7 → ℤ :=
  if h : i.val < 28 then e7DualPos28 ⟨i.val, h⟩
  else fun k => -(e7DualPos28 ⟨i.val - 28, by omega⟩ k)

/-- Integer quadratic form `uᵀ A v` for `A = e7DualGram`. -/
def e7DualQForm (u v : Fin 7 → ℤ) : ℤ :=
  ∑ a : Fin 7, ∑ b : Fin 7, u a * e7DualGram a b * v b

noncomputable section

/-- Explicit lower-triangular Cholesky matrix `L` with `L * Lᵀ = e7DualGram`. -/
def e7DualCholMat : Matrix (Fin 7) (Fin 7) ℝ :=
  !![ Real.sqrt 3, 0, 0, 0, 0, 0, 0;
      -Real.sqrt 3 / 3, 2 * Real.sqrt 6 / 3, 0, 0, 0, 0, 0;
       Real.sqrt 3 / 3, Real.sqrt 6 / 3, Real.sqrt 2, 0, 0, 0, 0;
       Real.sqrt 3 / 3, -Real.sqrt 6 / 6, -Real.sqrt 2 / 2, Real.sqrt 2, 0, 0, 0;
       Real.sqrt 3 / 3, Real.sqrt 6 / 3, 0, Real.sqrt 2 / 2, Real.sqrt 6 / 2, 0, 0;
      -Real.sqrt 3 / 3, Real.sqrt 6 / 6, -Real.sqrt 2 / 2, -Real.sqrt 2 / 2, -Real.sqrt 6 / 6, 2 * Real.sqrt 3 / 3, 0;
      -Real.sqrt 3 / 3, Real.sqrt 6 / 6, -Real.sqrt 2 / 2, Real.sqrt 2 / 2, Real.sqrt 6 / 6, Real.sqrt 3 / 3, 1]

lemma e7DualCholMat_mul_transpose :
    e7DualCholMat * e7DualCholMatᵀ = e7DualGram.map (Int.cast : ℤ → ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e7DualCholMat, e7DualGram, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
               Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
               Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]

lemma e7DualCholMat_det_ne_zero : e7DualCholMat.det ≠ 0 := by
  have hsq : e7DualCholMat.det ^ 2 = 64 := by
    calc e7DualCholMat.det ^ 2
        = (e7DualCholMat * e7DualCholMatᵀ).det := by rw [Matrix.det_mul, Matrix.det_transpose, sq]
      _ = (e7DualGram.map (Int.cast : ℤ → ℝ)).det := by rw [e7DualCholMat_mul_transpose]
      _ = (e7DualGram.det : ℝ) := by rw [← Int.cast_det]
      _ = 64 := by rw [e7DualGram_det]; norm_num
  intro h0
  rw [h0] at hsq
  norm_num at hsq

/-- Explicit basis of `E_7^*` in `E 7` whose rows are the rows of `e7DualCholMat`. -/
def e7DualBasis : Module.Basis (Fin 7) ℝ (E 7) :=
  let hu : IsUnit e7DualCholMatᵀ.det := by
    rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr e7DualCholMat_det_ne_zero
  (Pi.basisFun ℝ (Fin 7)).map
    ((LinearEquiv.ofBijective (Matrix.toLin' e7DualCholMatᵀ)
      (Function.bijective_iff_has_inverse.mpr
        ⟨Matrix.toLin' e7DualCholMatᵀ⁻¹,
         fun x => by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu],
         fun x => by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu]⟩)).trans
      (WithLp.linearEquiv 2 ℝ (Fin 7 → ℝ)).symm)

theorem gram_e7DualBasis :
    gram e7DualBasis = e7DualGram.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp only [e7DualBasis, gram, Matrix.of_apply, Module.Basis.map_apply, LinearEquiv.trans_apply,
    Pi.basisFun_apply, LinearEquiv.ofBijective_apply, Matrix.toLin'_apply]
  rw [PiLp.inner_apply]
  have hdot : (∑ k : Fin 7, e7DualCholMat j k * e7DualCholMat i k) =
      (e7DualCholMat * e7DualCholMatᵀ) i j := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Matrix.transpose_apply, mul_comm]
  simp [WithLp.linearEquiv_symm_apply, hdot, e7DualCholMat_mul_transpose]

theorem exists_e7Dual_basis :
    ∃ b : Module.Basis (Fin 7) ℝ (E 7), gram b = e7DualGram.map (Int.cast : ℤ → ℝ) :=
  ⟨e7DualBasis, gram_e7DualBasis⟩

private lemma card_lt_pairs (n : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card = n * (n - 1) / 2 := by
  let sLt := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
  let sGt := Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1)
  let sEq := Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)
  have hswap : sGt.card = sLt.card := by
    refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
    · intro p hp; simp only [sGt, sLt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p _ q _ h; exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [sGt, sLt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
  have heq_card : sEq.card = n := by
    have : sEq = Finset.univ.image (fun i : Fin n => (i, i)) := by
      ext ⟨a, b⟩
      simp only [sEq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h; subst h; exact ⟨a, rfl⟩
      · rintro ⟨i, h⟩; cases h; rfl
    rw [this, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
    simp
  have hunion : (sLt ∪ sGt) ∪ sEq = Finset.univ := by
    ext ⟨a, b⟩
    simp only [sLt, sGt, sEq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases lt_trichotomy a b with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hd1 : Disjoint sLt sGt := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1 h2
  have hd2 : Disjoint (sLt ∪ sGt) sEq := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [sLt, sGt, sEq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    rcases hp1 with h | h <;> exact ne_of_lt h (by first | exact hp2 | exact hp2.symm)
  have htot : sLt.card + sGt.card + sEq.card = n * n := by
    have hcard : ((sLt ∪ sGt) ∪ sEq).card = (Finset.univ : Finset (Fin n × Fin n)).card :=
      congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hcard
    simpa [Fintype.card_prod, Fintype.card_fin] using hcard
  rw [hswap, heq_card] at htot
  cases n with
  | zero => simp
  | succ m =>
    have hmul : (m + 1) * m = 2 * sLt.card := by
      have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      omega
    change sLt.card = (m + 1) * (m + 1 - 1) / 2
    rw [Nat.add_sub_cancel]
    omega

private lemma e7DualPos28_norm : ∀ i : Fin 28, e7DualQForm (e7DualPos28 i) (e7DualPos28 i) = 3 := by
  decide

private lemma e7DualPos28_pairs : ∀ i j : Fin 28, i < j →
    e7DualQForm (e7DualPos28 i) (e7DualPos28 j) = 1 ∨
    e7DualQForm (e7DualPos28 i) (e7DualPos28 j) = -1 := by
  decide

/-- Exact integer inner-product verification of the 56 minimal vectors of `E_7^*`:
    all 56 vectors have norm² `= 3`, and the 1,540 unordered pairs split exhaustively into
    `756` pairs with inner product `+1`, `756` with `-1`, and `28` with `-3`. -/
theorem e7Dual_shell56_inner_products :
    (∀ i : Fin 56, e7DualQForm (e7DualMinCoords i) (e7DualMinCoords i) = 3) ∧
    (∀ i j : Fin 56, i < j →
      e7DualQForm (e7DualMinCoords i) (e7DualMinCoords j) = 1 ∨
      e7DualQForm (e7DualMinCoords i) (e7DualMinCoords j) = -1 ∨
      e7DualQForm (e7DualMinCoords i) (e7DualMinCoords j) = -3) ∧
    (Finset.univ.filter (fun p : Fin 56 × Fin 56 =>
      p.1 < p.2 ∧ e7DualQForm (e7DualMinCoords p.1) (e7DualMinCoords p.2) = 1)).card = 756 ∧
    (Finset.univ.filter (fun p : Fin 56 × Fin 56 =>
      p.1 < p.2 ∧ e7DualQForm (e7DualMinCoords p.1) (e7DualMinCoords p.2) = -1)).card = 756 ∧
    (Finset.univ.filter (fun p : Fin 56 × Fin 56 =>
      p.1 < p.2 ∧ e7DualQForm (e7DualMinCoords p.1) (e7DualMinCoords p.2) = -3)).card = 28 := by
  have hpos_norm := e7DualPos28_norm
  have hpos_pairs := e7DualPos28_pairs
  have hqf_neg_left : ∀ u v : Fin 7 → ℤ, e7DualQForm (fun k => -u k) v = -e7DualQForm u v := by
    intro u v
    simp only [e7DualQForm, neg_mul, Finset.sum_neg_distrib]
  have hqf_neg_right : ∀ u v : Fin 7 → ℤ, e7DualQForm u (fun k => -v k) = -e7DualQForm u v := by
    intro u v
    simp only [e7DualQForm, mul_neg, Finset.sum_neg_distrib]
  have hqf_symm : ∀ u v : Fin 7 → ℤ, e7DualQForm u v = e7DualQForm v u := by
    intro u v
    have hsym : ∀ a b : Fin 7, e7DualGram a b = e7DualGram b a := by
      intro a b; fin_cases a <;> fin_cases b <;> rfl
    simp only [e7DualQForm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hsym b a]; ring
  have hnorm56 : ∀ i : Fin 56, e7DualQForm (e7DualMinCoords i) (e7DualMinCoords i) = 3 := by
    intro i
    dsimp [e7DualMinCoords]
    split_ifs with h
    · exact hpos_norm ⟨i.val, h⟩
    · rw [hqf_neg_left, hqf_neg_right, neg_neg]
      exact hpos_norm ⟨i.val - 28, by omega⟩
  have hpairs_trich : ∀ i j : Fin 56, i < j →
      e7DualQForm (e7DualMinCoords i) (e7DualMinCoords j) = 1 ∨
      e7DualQForm (e7DualMinCoords i) (e7DualMinCoords j) = -1 ∨
      e7DualQForm (e7DualMinCoords i) (e7DualMinCoords j) = -3 := by
    intro i j hij
    have hijv : i.val < j.val := hij
    dsimp [e7DualMinCoords]
    split_ifs with hi hj hj
    · rcases hpos_pairs ⟨i.val, hi⟩ ⟨j.val, hj⟩ hijv with h1 | hm1
      · exact Or.inl h1
      · exact Or.inr (Or.inl hm1)
    · rw [hqf_neg_right]
      by_cases heq : i.val = j.val - 28
      · have hidx : (⟨j.val - 28, by omega⟩ : Fin 28) = ⟨i.val, hi⟩ := Fin.ext heq.symm
        rw [hidx, hpos_norm]
        exact Or.inr (Or.inr rfl)
      · rcases lt_or_gt_of_ne heq with hlt | hgt
        · rcases hpos_pairs ⟨i.val, hi⟩ ⟨j.val - 28, by omega⟩ hlt with h1 | hm1
          · rw [h1]; exact Or.inr (Or.inl rfl)
          · rw [hm1]; exact Or.inl (by decide)
        · rw [hqf_symm]
          rcases hpos_pairs ⟨j.val - 28, by omega⟩ ⟨i.val, hi⟩ hgt with h1 | hm1
          · rw [h1]; exact Or.inr (Or.inl rfl)
          · rw [hm1]; exact Or.inl (by decide)
    · omega
    · rw [hqf_neg_left, hqf_neg_right, neg_neg]
      have hlt : i.val - 28 < j.val - 28 := by omega
      rcases hpos_pairs ⟨i.val - 28, by omega⟩ ⟨j.val - 28, by omega⟩ hlt with h1 | hm1
      · exact Or.inl h1
      · exact Or.inr (Or.inl hm1)
  -- Count each bucket via explicit bijections with Fin 28 pairs:
  have hcard_m3 :
      (Finset.univ.filter (fun p : Fin 56 × Fin 56 =>
        p.1 < p.2 ∧ e7DualQForm (e7DualMinCoords p.1) (e7DualMinCoords p.2) = -3)).card = 28 := by
    have heq_set :
        Finset.univ.filter (fun p : Fin 56 × Fin 56 =>
          p.1 < p.2 ∧ e7DualQForm (e7DualMinCoords p.1) (e7DualMinCoords p.2) = -3) =
        Finset.univ.image (fun k : Fin 28 => ((⟨k.val, by omega⟩ : Fin 56), (⟨k.val + 28, by omega⟩ : Fin 56))) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hij, hip⟩
        have hijv : i.val < j.val := hij
        dsimp [e7DualMinCoords] at hip
        split_ifs at hip with hi hj hj
        · rcases hpos_pairs ⟨i.val, hi⟩ ⟨j.val, hj⟩ hijv with h1 | hm1 <;> omega
        · rw [hqf_neg_right] at hip
          by_cases heq : i.val = j.val - 28
          · refine ⟨⟨i.val, hi⟩, Prod.ext (Fin.ext rfl) (Fin.ext ?_)⟩
            dsimp only; omega
          · rcases lt_or_gt_of_ne heq with hlt | hgt
            · rcases hpos_pairs ⟨i.val, hi⟩ ⟨j.val - 28, by omega⟩ hlt with h1 | hm1 <;> omega
            · rw [hqf_symm] at hip
              rcases hpos_pairs ⟨j.val - 28, by omega⟩ ⟨i.val, hi⟩ hgt with h1 | hm1 <;> omega
        · omega
        · rw [hqf_neg_left, hqf_neg_right, neg_neg] at hip
          have hlt28 : (⟨i.val - 28, by omega⟩ : Fin 28) < ⟨j.val - 28, by omega⟩ := by
            change i.val - 28 < j.val - 28; omega
          rcases hpos_pairs ⟨i.val - 28, by omega⟩ ⟨j.val - 28, by omega⟩ hlt28 with h1 | hm1 <;> omega
      · rintro ⟨k, hk⟩
        have hi : i = ⟨k.val, by omega⟩ := (congrArg Prod.fst hk).symm
        have hj : j = ⟨k.val + 28, by omega⟩ := (congrArg Prod.snd hk).symm
        subst hi; subst hj
        refine ⟨show k.val < k.val + 28 by omega, ?_⟩
        have hlt : k.val < 28 := k.isLt
        have hnot : ¬ (k.val + 28 < 28) := by omega
        simp only [e7DualMinCoords, hlt, hnot, ↓reduceDIte, hqf_neg_right]
        have hidx : (⟨k.val + 28 - 28, by omega⟩ : Fin 28) = k := by
          apply Fin.ext; dsimp only; omega
        rw [hidx, hpos_norm]
    rw [heq_set, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Fin.ext (congrArg (fun p : Fin 56 × Fin 56 => p.1.val) hab)
  let posPairs : Finset (Fin 28 × Fin 28) := Finset.univ.filter (fun p => p.1 < p.2)
  have hposPairs_card : posPairs.card = 378 := by
    simpa [posPairs] using card_lt_pairs 28
  let s1 := Finset.univ.filter (fun p : Fin 56 × Fin 56 =>
    p.1 < p.2 ∧ e7DualQForm (e7DualMinCoords p.1) (e7DualMinCoords p.2) = 1)
  let sm1 := Finset.univ.filter (fun p : Fin 56 × Fin 56 =>
    p.1 < p.2 ∧ e7DualQForm (e7DualMinCoords p.1) (e7DualMinCoords p.2) = -1)
  let sm3 := Finset.univ.filter (fun p : Fin 56 × Fin 56 =>
    p.1 < p.2 ∧ e7DualQForm (e7DualMinCoords p.1) (e7DualMinCoords p.2) = -3)
  let toS1 : (Fin 28 × Fin 28) × Bool → Fin 56 × Fin 56 := fun ⟨⟨a, b⟩, fl⟩ =>
    if e7DualQForm (e7DualPos28 a) (e7DualPos28 b) = 1 then
      if fl then (⟨a.val, by omega⟩, ⟨b.val, by omega⟩)
      else (⟨a.val + 28, by omega⟩, ⟨b.val + 28, by omega⟩)
    else
      if fl then (⟨a.val, by omega⟩, ⟨b.val + 28, by omega⟩)
      else (⟨b.val, by omega⟩, ⟨a.val + 28, by omega⟩)
  have hs1_card : s1.card = 756 := by
    have hbij : s1.card = (posPairs ×ˢ (Finset.univ : Finset Bool)).card := by
      symm
      refine Finset.card_bij (fun x _ => toS1 x) ?_ ?_ ?_
      · rintro ⟨⟨a, b⟩, fl⟩ hx
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, posPairs] at hx
        have hab : a.val < b.val := hx.1
        simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and, toS1]
        rcases hpos_pairs a b hab with h1 | hm1
        · simp only [h1, ↓reduceIte]
          cases fl
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨show a.val + 28 < b.val + 28 by omega, ?_⟩
            have ha : ¬ (a.val + 28 < 28) := by omega
            have hb : ¬ (b.val + 28 < 28) := by omega
            simp only [e7DualMinCoords, ha, hb, ↓reduceDIte, hqf_neg_left, hqf_neg_right, neg_neg]
            have ha' : (⟨a.val + 28 - 28, by omega⟩ : Fin 28) = a := by apply Fin.ext; dsimp only; omega
            have hb' : (⟨b.val + 28 - 28, by omega⟩ : Fin 28) = b := by apply Fin.ext; dsimp only; omega
            rw [ha', hb', h1]
          · simp only [↓reduceIte]
            refine ⟨show a.val < b.val by omega, ?_⟩
            simp only [e7DualMinCoords, a.isLt, b.isLt, ↓reduceDIte]
            exact h1
        · have hne1 : e7DualQForm (e7DualPos28 a) (e7DualPos28 b) ≠ 1 := by omega
          simp only [hne1, ↓reduceIte]
          cases fl
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨show b.val < a.val + 28 by omega, ?_⟩
            have ha : ¬ (a.val + 28 < 28) := by omega
            simp only [e7DualMinCoords, b.isLt, ha, ↓reduceDIte, hqf_neg_right]
            have ha' : (⟨a.val + 28 - 28, by omega⟩ : Fin 28) = a := by apply Fin.ext; dsimp only; omega
            rw [ha', hqf_symm, hm1]; decide
          · simp only [↓reduceIte]
            refine ⟨show a.val < b.val + 28 by omega, ?_⟩
            have hb : ¬ (b.val + 28 < 28) := by omega
            simp only [e7DualMinCoords, a.isLt, hb, ↓reduceDIte, hqf_neg_right]
            have hb' : (⟨b.val + 28 - 28, by omega⟩ : Fin 28) = b := by apply Fin.ext; dsimp only; omega
            rw [hb', hm1]; decide
      · rintro ⟨⟨a1, b1⟩, fl1⟩ hx1 ⟨⟨a2, b2⟩, fl2⟩ hx2 hEq
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, posPairs] at hx1 hx2
        have h1lt : a1.val < b1.val := hx1.1
        have h2lt : a2.val < b2.val := hx2.1
        have hfst := congrArg (fun p : Fin 56 × Fin 56 => p.1.val) hEq
        have hsnd := congrArg (fun p : Fin 56 × Fin 56 => p.2.val) hEq
        dsimp only [toS1] at hfst hsnd
        split_ifs at hfst hsnd with c1 f1 c2 f2
        all_goals
          cases fl1 <;> cases fl2 <;> simp_all [Fin.ext_iff]
        all_goals omega
      · rintro ⟨i, j⟩ hij
        simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and] at hij
        rcases hij with ⟨hlt, hip⟩
        have hltv : i.val < j.val := hlt
        dsimp [e7DualMinCoords] at hip
        split_ifs at hip with hi hj hj
        · refine ⟨((⟨i.val, hi⟩, ⟨j.val, hj⟩), true), ?_, ?_⟩
          · simp [posPairs]; exact hltv
          · simp [toS1, hip]
        · rw [hqf_neg_right] at hip
          have hne : i.val ≠ j.val - 28 := by
            intro heq
            have hidx : (⟨j.val - 28, by omega⟩ : Fin 28) = ⟨i.val, hi⟩ := Fin.ext heq.symm
            rw [hidx, hpos_norm] at hip; omega
          rcases lt_or_gt_of_ne hne with h1 | h2
          · refine ⟨((⟨i.val, hi⟩, ⟨j.val - 28, by omega⟩), true), ?_, ?_⟩
            · simp [posPairs]; exact h1
            · have hne1 : e7DualQForm (e7DualPos28 ⟨i.val, hi⟩) (e7DualPos28 ⟨j.val - 28, by omega⟩) ≠ 1 := by omega
              simp only [toS1, hne1, ↓reduceIte]
              exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega))
          · refine ⟨((⟨j.val - 28, by omega⟩, ⟨i.val, hi⟩), false), ?_, ?_⟩
            · simp [posPairs]; exact h2
            · have hne1 : e7DualQForm (e7DualPos28 ⟨j.val - 28, by omega⟩) (e7DualPos28 ⟨i.val, hi⟩) ≠ 1 := by
                rw [hqf_symm]; omega
              simp only [toS1, hne1, ↓reduceIte, Bool.false_eq_true]
              exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega))
        · omega
        · rw [hqf_neg_left, hqf_neg_right, neg_neg] at hip
          refine ⟨((⟨i.val - 28, by omega⟩, ⟨j.val - 28, by omega⟩), false), ?_, ?_⟩
          · simp [posPairs]; omega
          · simp only [toS1, hip, ↓reduceIte, Bool.false_eq_true]
            exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
    rw [hbij, Finset.card_product, hposPairs_card]
    simp
  have hcard_all :
      (Finset.univ.filter (fun p : Fin 56 × Fin 56 => p.1 < p.2)).card = 1540 := by
    simpa using card_lt_pairs 56
  have hcard_sum : s1.card + sm1.card + sm3.card = 1540 := by
    have hunion : (s1 ∪ sm1) ∪ sm3 = Finset.univ.filter (fun p : Fin 56 × Fin 56 => p.1 < p.2) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, s1, sm1, sm3]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        rcases hpairs_trich p.1 p.2 h with h1 | hm1 | hm3
        · exact Or.inl (Or.inl ⟨h, h1⟩)
        · exact Or.inl (Or.inr ⟨h, hm1⟩)
        · exact Or.inr ⟨h, hm3⟩
    have hd1 : Disjoint s1 sm1 := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
    have hd2 : Disjoint (s1 ∪ sm1) sm3 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, s1, sm1, sm3] at hp1 hp2
      rcases hp1 with ⟨_, h1⟩ | ⟨_, hm1⟩ <;> omega
    rw [← hcard_all, ← hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hsm1_card : sm1.card = 756 := by
    have h3 : sm3.card = 28 := hcard_m3
    omega
  exact ⟨hnorm56, hpairs_trich, hs1_card, hsm1_card, hcard_m3⟩

-- ============================================================================
-- Part I.2: 3-Line Geometric Enclosing-Cap & Pairwise Disjointness Lemmas
-- ============================================================================

/-- Open spherical cap `{ω ∈ S^6 | c < ⟪ω, u⟫}` on the unit sphere in `E 7`. -/
def openCap (u : E 7) (c : ℝ) : Set (Metric.sphere (0 : E 7) 1) :=
  {ω | c < ⟪(ω : E 7), u⟫}

lemma measurableSet_openCap (u : E 7) (c : ℝ) : MeasurableSet (openCap u c) := by
  have hcont : Continuous (fun ω : Metric.sphere (0 : E 7) 1 => ⟪(ω : E 7), u⟫) :=
    continuous_subtype_val.inner continuous_const
  exact (isOpen_lt continuous_const hcont).measurableSet

/-- Empty cap when threshold `c ≥ 1` and `‖u‖ = 1`. -/
theorem cap_empty_of_one_le {u : E 7} (hu : ‖u‖ = 1) {c : ℝ} (hc : 1 ≤ c) :
    openCap u c = ∅ := by
  ext ω
  simp only [openCap, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
  have hω : ‖(ω : E 7)‖ = 1 := by simp
  calc ⟪(ω : E 7), u⟫ ≤ ‖(ω : E 7)‖ * ‖u‖ := real_inner_le_norm _ _
    _ = 1 := by rw [hω, hu, mul_one]
    _ ≤ c := hc

/-- 3-line geometric enclosing-cap inclusion for `+1/3`-inner-product unit vectors:
    if `‖u‖ = ‖v‖ = 1` and `⟪u, v⟫ = 1 / 3`, then `m := √(3 / 8) • (u + v)` has `‖m‖ = 1`
    and `openCap u c ∩ openCap v c ⊆ openCap m (√(3 / 2) * c)`. -/
theorem cap_inter_subset_mid_cap {u v : E 7} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = (1 / 3 : ℝ)) (c : ℝ) :
    let m : E 7 := Real.sqrt (3 / 8 : ℝ) • (u + v)
    ‖m‖ = 1 ∧ openCap u c ∩ openCap v c ⊆ openCap m (Real.sqrt (3 / 2 : ℝ) * c) := by
  intro m
  have hnorm_add_sq : ‖u + v‖ ^ 2 = (8 / 3 : ℝ) := by
    rw [norm_add_sq_real, hu, hv, huv]; ring
  have hnorm_add : ‖u + v‖ = Real.sqrt (8 / 3 : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg (u + v)), hnorm_add_sq]
  have hm_norm : ‖m‖ = 1 := by
    dsimp [m]
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hnorm_add, ← Real.sqrt_mul (by norm_num)]
    norm_num
  refine ⟨hm_norm, fun ω ⟨h1, h2⟩ => ?_⟩
  simp only [openCap, Set.mem_ofPred_eq] at h1 h2 ⊢
  dsimp [m]
  rw [inner_smul_right, inner_add_right]
  have hs : Real.sqrt (3 / 8 : ℝ) * (2 : ℝ) = Real.sqrt (3 / 2 : ℝ) := by
    have h2eq : (2 : ℝ) = Real.sqrt 4 := by norm_num
    rw [h2eq, ← Real.sqrt_mul (by norm_num)]
    norm_num
  have hpos : (0 : ℝ) < Real.sqrt (3 / 8 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  rw [← hs]
  nlinarith

/-- Pairwise disjointness for antipodal (`-1`) and obtuse (`-1/3`) unit vectors:
    * if `⟪u, v⟫ = -1` and `0 < c`, then `openCap u c ∩ openCap v c = ∅`;
    * if `⟪u, v⟫ = -1/3` and `1 / √3 ≤ c`, then `openCap u c ∩ openCap v c = ∅`. -/
theorem cap_disjoint_of_neg_inner {u v : E 7} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (∀ c : ℝ, 0 < c → ⟪u, v⟫ = -1 → openCap u c ∩ openCap v c = ∅) ∧
    (∀ c : ℝ, 1 / Real.sqrt 3 ≤ c → ⟪u, v⟫ = (-1 / 3 : ℝ) → openCap u c ∩ openCap v c = ∅) := by
  constructor
  · intro c hc huv
    ext ω
    simp only [openCap, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩
    have hzero : ‖u + v‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hu, hv, huv]; ring
    have huv0 : u + v = 0 := by
      have : ‖u + v‖ = 0 := by nlinarith [norm_nonneg (u + v)]
      exact norm_eq_zero.mp this
    have hsum : ⟪(ω : E 7), u + v⟫ = 0 := by rw [huv0, inner_zero_right]
    rw [inner_add_right] at hsum
    linarith
  · intro c hc huv
    ext ω
    simp only [openCap, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩
    have hω : ‖(ω : E 7)‖ = 1 := by simp
    have hadd_sq : ‖u + v‖ ^ 2 = (4 / 3 : ℝ) := by
      rw [norm_add_sq_real, hu, hv, huv]; ring
    have hadd : ‖u + v‖ = 2 / Real.sqrt 3 := by
      have hsq : (2 / Real.sqrt 3) ^ 2 = (4 / 3 : ℝ) := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hnn : 0 ≤ 2 / Real.sqrt 3 := by positivity
      nlinarith [norm_nonneg (u + v)]
    have hcs : ⟪(ω : E 7), u + v⟫ ≤ 2 / Real.sqrt 3 := by
      calc ⟪(ω : E 7), u + v⟫ ≤ ‖(ω : E 7)‖ * ‖u + v‖ := real_inner_le_norm _ _
        _ = 2 / Real.sqrt 3 := by rw [hω, hadd, one_mul]
    rw [inner_add_right] at hcs
    have h2 : (2 : ℝ) / Real.sqrt 3 = 2 * (1 / Real.sqrt 3) := by ring
    linarith

-- ============================================================================
-- Part I.3: Exact Degree-5 S^6 Spherical Cap Area Formula
-- ============================================================================

/-- Exact degree-5 `S^6` spherical cap area fraction `p_1(c)` for `c ∈ [0, 1]`. -/
def s6CapPoly (c : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - (15 / 8 : ℝ) * c + (5 / 4 : ℝ) * c ^ 3 - (3 / 8 : ℝ) * c ^ 5)

/-- Total `toSphere` measure of `S^6 ⊂ E 7` equals `(16 / 15) * π^3`. -/
theorem toSphere_univ_E7 :
    (volume.toSphere (Set.univ : Set (Metric.sphere (0 : E 7) 1))).toReal =
      (16 / 15 : ℝ) * Real.pi ^ 3 := by
  have hfin : Module.finrank ℝ (E 7) = 2 * 3 + 1 := by simp
  have hball := InnerProductSpace.volume_ball_of_dim_odd hfin (0 : E 7) 1
  have hdf : ((7 : ℕ)‼ : ℝ) = 105 := by
    have : (7 : ℕ)‼ = 105 := by decide
    exact_mod_cast this
  rw [← measureReal_def, Measure.toSphere_real_apply_univ, measureReal_def, hball]
  simp only [finrank_euclideanSpace_fin, ENNReal.ofReal_one, one_pow, one_mul, hdf]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma finrank_orth_unit_E7 {u : E 7} (hu : ‖u‖ = 1) :
    Module.finrank ℝ (ℝ ∙ u)ᗮ = 2 * 3 := by
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  have h1 : Module.finrank ℝ (ℝ ∙ u) = 1 := finrank_span_singleton hu0
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
  simp only [finrank_euclideanSpace_fin] at hsum
  omega

/-- Exact `S^6` spherical cap measure for any unit vector `u : E 7` and `c ∈ [0, 1]`:
    `toSphere (openCap u c) = (16 / 15) * π^3 * s6CapPoly c`. -/
theorem s6_cap_fraction_poly {u : E 7} (hu : ‖u‖ = 1) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (volume.toSphere (openCap u c)).toReal = (16 / 15 : ℝ) * Real.pi ^ 3 * s6CapPoly c := by
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  by_cases hceq1 : c = 1
  · subst hceq1
    rw [cap_empty_of_one_le hu le_rfl]
    simp [s6CapPoly]
    ring
  by_cases hceq0 : c = 0
  · subst hceq0
    -- Symmetry `ω ↦ -ω` swaps `openCap u 0` and `openCap (-u) 0`, and the equator has measure 0
    let negS : Metric.sphere (0 : E 7) 1 → Metric.sphere (0 : E 7) 1 :=
      fun ω => ⟨-(ω : E 7), by simp⟩
    have hcap_eq : volume.toSphere (openCap (-u) 0) = volume.toSphere (openCap u 0) := by
      rw [Measure.toSphere_apply' _ (measurableSet_openCap (-u) 0),
          Measure.toSphere_apply' _ (measurableSet_openCap u 0)]
      congr 1
      have hneg : MeasurePreserving (Neg.neg : E 7 → E 7) volume volume :=
        Measure.measurePreserving_neg volume
      have himg : Ioo (0 : ℝ) 1 • ((↑) '' openCap (-u) 0) =
          (Neg.neg : E 7 → E 7) ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' openCap u 0)) := by
        ext x
        simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage, openCap, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨r, hr, y, ⟨ω, hω, rfl⟩, rfl⟩
          refine ⟨r, hr, -(ω : E 7), ⟨⟨-(ω : E 7), by simp⟩, ?_, rfl⟩, ?_⟩
          · simpa [inner_neg_left, inner_neg_right] using hω
          · simp [smul_neg]
        · rintro ⟨r, hr, y, ⟨ω, hω, rfl⟩, hrx⟩
          refine ⟨r, hr, -(ω : E 7), ⟨⟨-(ω : E 7), by simp⟩, ?_, rfl⟩, ?_⟩
          · simpa [inner_neg_left, inner_neg_right] using hω
          · have : x = -(r • (ω : E 7)) := by
              have h' := congrArg Neg.neg hrx
              simpa using h'.symm
            rw [this, smul_neg]
      have hopen : IsOpen (Ioo (0 : ℝ) 1 • (Subtype.val '' openCap u 0)) := by
        have hcone : Ioo (0 : ℝ) 1 • (Subtype.val '' openCap u 0) =
            {x : E 7 | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ 0 < ⟪x, u⟫} := by
          ext x
          simp only [Set.mem_smul, Set.mem_image, openCap, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨r, ⟨hr0, hr1⟩, y, ⟨ω, hω, rfl⟩, rfl⟩
            have hω1 : ‖(ω : E 7)‖ = 1 := by simp
            have hnorm : ‖r • (ω : E 7)‖ = r := by
              rw [norm_smul, Real.norm_of_nonneg hr0.le, hω1, mul_one]
            refine ⟨by rw [hnorm]; exact hr0, by rw [hnorm]; exact hr1, ?_⟩
            rw [inner_smul_left]; simp only [conj_trivial]; positivity
          · rintro ⟨hx0, hx1, hxu⟩
            let ω : Metric.sphere (0 : E 7) 1 :=
              ⟨‖x‖⁻¹ • x, by
                simp only [Metric.mem_sphere, dist_zero_right, norm_smul,
                  Real.norm_of_nonneg (inv_nonneg.mpr hx0.le)]
                exact inv_mul_cancel₀ hx0.ne'⟩
            refine ⟨‖x‖, ⟨hx0, hx1⟩, (ω : E 7), ⟨ω, ?_, rfl⟩, ?_⟩
            · dsimp [ω]; rw [inner_smul_left]; simp only [conj_trivial]; positivity
            · dsimp [ω]; exact smul_inv_smul₀ hx0.ne' x
        rw [hcone]
        have hm1 : IsOpen {x : E 7 | 0 < ‖x‖} := isOpen_lt continuous_const continuous_norm
        have hm2 : IsOpen {x : E 7 | ‖x‖ < 1} := isOpen_lt continuous_norm continuous_const
        have hm3 : IsOpen {x : E 7 | 0 < ⟪x, u⟫} :=
          isOpen_lt continuous_const (continuous_id.inner continuous_const)
        exact hm1.inter (hm2.inter hm3)
      rw [himg]
      exact hneg.measure_preimage hopen.measurableSet.nullMeasurableSet
    have heq_zero : volume.toSphere {ω : Metric.sphere (0 : E 7) 1 | ⟪(ω : E 7), u⟫ = 0} = 0 := by
      have hm : MeasurableSet {ω : Metric.sphere (0 : E 7) 1 | ⟪(ω : E 7), u⟫ = 0} :=
        (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet
      rw [Measure.toSphere_apply' _ hm]
      have hsub : Ioo (0 : ℝ) 1 • ((↑) '' {ω : Metric.sphere (0 : E 7) 1 | ⟪(ω : E 7), u⟫ = 0}) ⊆
          {x : E 7 | ⟪x, u⟫ = 0} := by
        rintro x ⟨r, _, y, ⟨ω, hω, rfl⟩, rfl⟩
        simp only [Set.mem_ofPred_eq] at hω ⊢
        rw [inner_smul_left, hω, mul_zero]
      rw [measure_mono_null hsub (volume_hyperplane hu0 0), mul_zero]
    have hunion : (Set.univ : Set (Metric.sphere (0 : E 7) 1)) =
        (openCap u 0 ∪ openCap (-u) 0) ∪ {ω | ⟪(ω : E 7), u⟫ = 0} := by
      ext ω
      simp only [Set.mem_univ, Set.mem_union, openCap, Set.mem_ofPred_eq, inner_neg_right,
        true_iff]
      rcases lt_trichotomy (0 : ℝ) ⟪(ω : E 7), u⟫ with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h.symm
      · exact Or.inl (Or.inr (by linarith))
    have hd1 : Disjoint (openCap u 0) (openCap (-u) 0) := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [openCap, Set.mem_ofPred_eq, inner_neg_right] at h1 h2
      linarith
    have hd2 : Disjoint (openCap u 0 ∪ openCap (-u) 0) {ω | ⟪(ω : E 7), u⟫ = 0} := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [Set.mem_union, openCap, Set.mem_ofPred_eq, inner_neg_right] at h1 h2
      rcases h1 with h | h <;> linarith
    have hmEq : MeasurableSet {ω : Metric.sphere (0 : E 7) 1 | ⟪(ω : E 7), u⟫ = 0} :=
      (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet
    have htot := toSphere_univ_E7
    rw [hunion, measure_union hd2 hmEq, heq_zero, add_zero,
        measure_union hd1 (measurableSet_openCap (-u) 0), hcap_eq,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htot
    unfold s6CapPoly
    linarith
  -- Main case: 0 < c < 1
  have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hceq0)
  have hc_lt1 : c < 1 := lt_of_le_of_ne hc1 hceq1
  have h1mc2_pos : 0 < 1 - c ^ 2 := by nlinarith
  -- Express toSphere (openCap u c) via the solid spherical cone in B^7(0, 1)
  have hcone_eq :
      Ioo (0 : ℝ) 1 • ((↑) '' openCap u c) =
        {x : E 7 | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ c * ‖x‖ < ⟪x, u⟫} := by
    ext x
    simp only [Set.mem_smul, Set.mem_image, openCap, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r, ⟨hr0, hr1⟩, y, ⟨ω, hω, rfl⟩, rfl⟩
      have hω1 : ‖(ω : E 7)‖ = 1 := by simp
      have hnorm : ‖r • (ω : E 7)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le, hω1, mul_one]
      refine ⟨by rw [hnorm]; exact hr0, by rw [hnorm]; exact hr1, ?_⟩
      rw [hnorm, inner_smul_left]
      simp only [conj_trivial]
      nlinarith
    · rintro ⟨hx0, hx1, hxu⟩
      let ω : Metric.sphere (0 : E 7) 1 :=
        ⟨‖x‖⁻¹ • x, by
          simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx0.le)]
          exact inv_mul_cancel₀ hx0.ne'⟩
      refine ⟨‖x‖, ⟨hx0, hx1⟩, (ω : E 7), ⟨ω, ?_, rfl⟩, ?_⟩
      · dsimp [ω]
        rw [inner_smul_left]
        simp only [conj_trivial]
        rw [inv_mul_eq_div, lt_div_iff₀ hx0]
        exact hxu
      · dsimp [ω]; exact smul_inv_smul₀ hx0.ne' x
  rw [Measure.toSphere_apply' _ (measurableSet_openCap u c), hcone_eq]
  simp only [finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  -- Pull back the solid cone via measurePreserving_split : ℝ × (ℝ ∙ u)ᗮ → E 7
  let splitMap : ℝ × (ℝ ∙ u)ᗮ → E 7 := fun p => p.1 • (‖u‖⁻¹ • u) + (p.2 : E 7)
  have hmp : MeasurePreserving splitMap volume volume := measurePreserving_split hu0
  have hemb : MeasurableEmbedding splitMap := measurableEmbedding_split hu0
  let coneSet : Set (E 7) := {x : E 7 | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ c * ‖x‖ < ⟪x, u⟫}
  have hcone_meas : MeasurableSet coneSet := by
    have hm1 : MeasurableSet {x : E 7 | 0 < ‖x‖} := (isOpen_lt continuous_const continuous_norm).measurableSet
    have hm2 : MeasurableSet {x : E 7 | ‖x‖ < 1} := (isOpen_lt continuous_norm continuous_const).measurableSet
    have hm3 : MeasurableSet {x : E 7 | c * ‖x‖ < ⟪x, u⟫} :=
      (isOpen_lt (continuous_const.mul continuous_norm) (continuous_id.inner continuous_const)).measurableSet
    exact hm1.inter (hm2.inter hm3)
  have hpre : volume coneSet = volume (splitMap ⁻¹' coneSet) :=
    (hmp.measure_preimage hcone_meas.nullMeasurableSet).symm
  -- Characterize the slice of `splitMap ⁻¹' coneSet` at each height `t : ℝ`
  let rad : ℝ → ℝ := fun t => min (Real.sqrt (1 - c ^ 2) / c * t) (Real.sqrt (1 - t ^ 2))
  have hslice : ∀ t : ℝ, Prod.mk t ⁻¹' (splitMap ⁻¹' coneSet) =
      if t ∈ Ioo (0 : ℝ) 1 then Metric.ball (0 : (ℝ ∙ u)ᗮ) (rad t) else ∅ := by
    intro t
    ext w
    simp only [Set.mem_preimage, coneSet, Set.mem_ofPred_eq, splitMap]
    have hwu : ⟪u, (w : E 7)⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2
    have hip : ⟪t • (‖u‖⁻¹ • u) + (w : E 7), u⟫ = t := by
      rw [inner_split hu0, hu, mul_one]
    have hnorm_sq : ‖t • (‖u‖⁻¹ • u) + (w : E 7)‖ ^ 2 = t ^ 2 + ‖w‖ ^ 2 := by
      rw [hu, inv_one, one_smul, norm_add_sq_real, inner_smul_left,
          hwu, mul_zero, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]
      simp
    split_ifs with ht
    · simp only [Metric.mem_ball, dist_zero_right, rad, lt_min_iff]
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
      constructor
      · rintro ⟨_, hx1, hxu⟩
        rw [hip] at hxu
        have hxlt : t ^ 2 + ‖w‖ ^ 2 < 1 := by
          rw [← hnorm_sq]; nlinarith [norm_nonneg (t • (‖u‖⁻¹ • u) + (w : E 7))]
        have hsq_c : c ^ 2 * (t ^ 2 + ‖w‖ ^ 2) < t ^ 2 := by
          rw [← hnorm_sq]
          have h1 : (c * ‖t • (‖u‖⁻¹ • u) + (w : E 7)‖) ^ 2 < t ^ 2 :=
            pow_lt_pow_left₀ hxu (by positivity) (by norm_num : 2 ≠ 0)
          nlinarith
        constructor
        · have hw2 : ‖w‖ ^ 2 < (Real.sqrt (1 - c ^ 2) / c * t) ^ 2 := by
            rw [mul_pow, div_pow, Real.sq_sqrt h1mc2_pos.le,
                div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
            nlinarith
          have hrhs_nn : 0 ≤ Real.sqrt (1 - c ^ 2) / c * t := by positivity
          nlinarith [norm_nonneg w]
        · have hw2 : ‖w‖ ^ 2 < Real.sqrt (1 - t ^ 2) ^ 2 := by
            rw [Real.sq_sqrt h1mt2.le]; linarith
          nlinarith [norm_nonneg w, Real.sqrt_nonneg (1 - t ^ 2)]
      · rintro ⟨hw1, hw2⟩
        have hnorm_pos : 0 < ‖t • (‖u‖⁻¹ • u) + (w : E 7)‖ := by
          have : 0 < ‖t • (‖u‖⁻¹ • u) + (w : E 7)‖ ^ 2 := by rw [hnorm_sq]; positivity
          nlinarith [norm_nonneg (t • (‖u‖⁻¹ • u) + (w : E 7))]
        have hw2_sq : ‖w‖ ^ 2 < 1 - t ^ 2 := by
          have := pow_lt_pow_left₀ hw2 (norm_nonneg w) (by norm_num : 2 ≠ 0)
          rwa [Real.sq_sqrt h1mt2.le] at this
        have hnorm_lt1 : ‖t • (‖u‖⁻¹ • u) + (w : E 7)‖ < 1 := by
          nlinarith [hnorm_sq, norm_nonneg (t • (‖u‖⁻¹ • u) + (w : E 7))]
        have hw1_sq : ‖w‖ ^ 2 < (1 - c ^ 2) / c ^ 2 * t ^ 2 := by
          have := pow_lt_pow_left₀ hw1 (norm_nonneg w) (by norm_num : 2 ≠ 0)
          rwa [mul_pow, div_pow, Real.sq_sqrt h1mc2_pos.le] at this
        have hcsq : c ^ 2 * (t ^ 2 + ‖w‖ ^ 2) < t ^ 2 := by
          have hmul := mul_lt_mul_of_pos_left hw1_sq (by positivity : (0 : ℝ) < c ^ 2)
          have hsimp : c ^ 2 * ((1 - c ^ 2) / c ^ 2 * t ^ 2) = (1 - c ^ 2) * t ^ 2 := by
            field_simp
          linarith
        refine ⟨hnorm_pos, hnorm_lt1, ?_⟩
        rw [hip]
        have hsq : (c * ‖t • (‖u‖⁻¹ • u) + (w : E 7)‖) ^ 2 < t ^ 2 := by
          rw [mul_pow, hnorm_sq]; exact hcsq
        nlinarith [norm_nonneg (t • (‖u‖⁻¹ • u) + (w : E 7))]
    · simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hx0, hx1, hxu⟩
      rw [hip] at hxu
      have ht_pos : 0 < t := lt_of_le_of_lt (by positivity) hxu
      have ht_lt1 : t < 1 := by
        have hle : t ^ 2 ≤ ‖t • (‖u‖⁻¹ • u) + (w : E 7)‖ ^ 2 := by
          rw [hnorm_sq]; linarith [sq_nonneg ‖w‖]
        nlinarith [norm_nonneg (t • (‖u‖⁻¹ • u) + (w : E 7))]
      exact ht ⟨ht_pos, ht_lt1⟩
  -- Apply Tonelli (`Measure.prod_apply`) on `ℝ × (ℝ ∙ u)ᗮ`
  have hprod : volume (splitMap ⁻¹' coneSet) =
      ∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' (splitMap ⁻¹' coneSet)) := by
    have hvol : (volume : Measure (ℝ × (ℝ ∙ u)ᗮ)) = volume.prod volume := rfl
    rw [hvol, Measure.prod_apply (hcone_meas.preimage hmp.measurable)]
  rw [hpre, hprod]
  simp_rw [hslice]
  -- Evaluate each 6D ball slice volume via `InnerProductSpace.volume_ball_of_dim_even`
  have hfin6 : Module.finrank ℝ (ℝ ∙ u)ᗮ = 2 * 3 := finrank_orth_unit_E7 hu
  have : Nontrivial (ℝ ∙ u)ᗮ := Module.nontrivial_of_finrank_pos (by rw [hfin6]; norm_num)
  have hball6 : ∀ r : ℝ, 0 ≤ r →
      volume (Metric.ball (0 : (ℝ ∙ u)ᗮ) r) = ENNReal.ofReal ((Real.pi ^ 3 / 6) * r ^ 6) := by
    intro r hr
    rw [InnerProductSpace.volume_ball_of_dim_even hfin6 (0 : (ℝ ∙ u)ᗮ) r, hfin6]
    have h3f : ((3 : ℕ)! : ℝ) = 6 := by norm_num
    rw [h3f, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  let g : ℝ → ℝ := fun t =>
    if t ≤ c then (Real.pi ^ 3 / 6) * ((1 - c ^ 2) ^ 3 / c ^ 6) * t ^ 6
    else (Real.pi ^ 3 / 6) * (1 - t ^ 2) ^ 3
  have hg_slice : ∀ t ∈ Ioo (0 : ℝ) 1,
      volume (Metric.ball (0 : (ℝ ∙ u)ᗮ) (rad t)) = ENNReal.ofReal (g t) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
    have hrad_nn : 0 ≤ rad t := le_min (by positivity) (Real.sqrt_nonneg _)
    rw [hball6 (rad t) hrad_nn]
    congr 1
    dsimp [rad, g]
    by_cases htc : t ≤ c
    · simp only [htc, ↓reduceIte]
      have hmin : min (Real.sqrt (1 - c ^ 2) / c * t) (Real.sqrt (1 - t ^ 2)) =
          Real.sqrt (1 - c ^ 2) / c * t := by
        refine min_eq_left ?_
        have hsq : (Real.sqrt (1 - c ^ 2) / c * t) ^ 2 ≤ Real.sqrt (1 - t ^ 2) ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt h1mc2_pos.le, Real.sq_sqrt h1mt2.le,
              div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
        by_contra hlt
        push Not at hlt
        have := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
        linarith
      rw [hmin, mul_pow, div_pow]
      have hsq3 : Real.sqrt (1 - c ^ 2) ^ 6 = (1 - c ^ 2) ^ 3 := by
        have : (6 : ℕ) = 2 * 3 := rfl
        rw [this, pow_mul, Real.sq_sqrt h1mc2_pos.le]
      rw [hsq3]; ring
    · simp only [htc, ↓reduceIte]
      have hmin : min (Real.sqrt (1 - c ^ 2) / c * t) (Real.sqrt (1 - t ^ 2)) =
          Real.sqrt (1 - t ^ 2) := by
        refine min_eq_right ?_
        have hsq : Real.sqrt (1 - t ^ 2) ^ 2 ≤ (Real.sqrt (1 - c ^ 2) / c * t) ^ 2 := by
          rw [mul_pow, div_pow, Real.sq_sqrt h1mc2_pos.le, Real.sq_sqrt h1mt2.le,
              div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith
        by_contra hlt
        push Not at hlt
        have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 2 ≠ 0)
        linarith
      rw [hmin]
      have hsq3 : Real.sqrt (1 - t ^ 2) ^ 6 = (1 - t ^ 2) ^ 3 := by
        have : (6 : ℕ) = 2 * 3 := rfl
        rw [this, pow_mul, Real.sq_sqrt h1mt2.le]
      rw [hsq3]
  have hlint_eq :
      (∫⁻ t : ℝ, volume (if t ∈ Ioo (0 : ℝ) 1 then Metric.ball (0 : (ℝ ∙ u)ᗮ) (rad t) else ∅)) =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (g t) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · simp only [ht, ↓reduceIte, Set.indicator_of_mem, hg_slice t ht]
    · simp only [ht, ↓reduceIte, measure_empty, Set.indicator_of_notMem ht]
  rw [hlint_eq]
  -- Convert lintegral on Ioo 0 1 to intervalIntegral on 0..1 and split at c
  have hg_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ g t := by
    intro t ht
    dsimp [g]
    split_ifs
    · positivity
    · have : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      positivity
  have hg1_int : IntervalIntegrable (fun t : ℝ => (Real.pi ^ 3 / 6) * ((1 - c ^ 2) ^ 3 / c ^ 6) * t ^ 6) volume 0 c :=
    (by fun_prop : Continuous _).intervalIntegrable 0 c
  have hg2_int : IntervalIntegrable (fun t : ℝ => (Real.pi ^ 3 / 6) * (1 - t ^ 2) ^ 3) volume c 1 :=
    (by fun_prop : Continuous _).intervalIntegrable c 1
  have hg_int_0c : IntervalIntegrable g volume 0 c := by
    refine hg1_int.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hc_pos.le] at ht
    simp [g, ht.2]
  have hg_int_c1 : IntervalIntegrable g volume c 1 := by
    refine hg2_int.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hc_lt1.le] at ht
    have hnot : ¬ (t ≤ c) := not_le.mpr ht.1
    simp [g, hnot]
  have hg_int_01 : IntervalIntegrable g volume 0 1 := hg_int_0c.trans hg_int_c1
  have hlint_to_int :
      (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (g t)).toReal = ∫ t in (0 : ℝ)..1, g t := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal hg_int_01.1
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact hg_nn t ht),
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg (by norm_num) fun t ht => by
      dsimp [g]; split_ifs
      · positivity
      · have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
        exact mul_nonneg (by positivity) (pow_nonneg h1 3))
  rw [hlint_to_int, ← intervalIntegral.integral_add_adjacent_intervals hg_int_0c hg_int_c1]
  have hint1 : ∫ t in (0 : ℝ)..c, g t =
      (Real.pi ^ 3 / 6) * ((1 - c ^ 2) ^ 3 / c ^ 6) * (c ^ 7 / 7) := by
    have hcongr : ∫ t in (0 : ℝ)..c, g t =
        ∫ t in (0 : ℝ)..c, (Real.pi ^ 3 / 6) * ((1 - c ^ 2) ^ 3 / c ^ 6) * t ^ 6 := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le hc_pos.le] at ht
      simp [g, ht.2]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]
    ring
  have hint2 : ∫ t in c..1, g t =
      (Real.pi ^ 3 / 6) * ((16 / 35 : ℝ) - (c - c ^ 3 + (3 / 5 : ℝ) * c ^ 5 - (1 / 7 : ℝ) * c ^ 7)) := by
    have hcongr : ∫ t in c..1, g t = ∫ t in c..1, (Real.pi ^ 3 / 6) * (1 - t ^ 2) ^ 3 := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le hc_lt1.le] at ht
      have hnot : ¬ (t ≤ c) := not_le.mpr ht.1
      simp [g, hnot]
    rw [hcongr, intervalIntegral.integral_const_mul]
    congr 1
    have hderiv : ∀ t ∈ Set.uIcc c 1,
        HasDerivAt (fun x : ℝ => x - x ^ 3 + (3 / 5 : ℝ) * x ^ 5 - (1 / 7 : ℝ) * x ^ 7)
          ((1 - t ^ 2) ^ 3) t := by
      intro t _
      have d1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
      have d3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := hasDerivAt_pow 3 t
      have d5 : HasDerivAt (fun x : ℝ => (3 / 5 : ℝ) * x ^ 5) ((3 / 5 : ℝ) * (5 * t ^ 4)) t :=
        (hasDerivAt_pow 5 t).const_mul (3 / 5 : ℝ)
      have d7 : HasDerivAt (fun x : ℝ => (1 / 7 : ℝ) * x ^ 7) ((1 / 7 : ℝ) * (7 * t ^ 6)) t :=
        (hasDerivAt_pow 7 t).const_mul (1 / 7 : ℝ)
      convert ((d1.sub d3).add d5).sub d7 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ => (1 - x ^ 2) ^ 3).intervalIntegrable c 1)]
    ring
  rw [hint1, hint2]
  unfold s6CapPoly
  field_simp [hc_pos.ne']
  ring

-- ============================================================================
-- Part I.4: General 7D Bathtub Radial Lower Bound & Closed-Form E_7^* Bound
-- ============================================================================

private lemma integrable_comap_subtype_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) {f : α → ℝ} :
    Integrable (fun x : s => f x.1) (Measure.comap Subtype.val μ) ↔ IntegrableOn f s μ := by
  rw [IntegrableOn, ← map_comap_subtype_coe hs, (MeasurableEmbedding.subtype_coe hs).integrable_map_iff]
  rfl

/-- General 7D Bathtub radial lower bound:
    for any bounded measurable set `V ⊆ E 7` (e.g., compact Voronoi cell), cutoff `R0 > 0`,
    and radial upper-bound envelope `f_ub` satisfying `toSphere {ω | r • ω ∈ V} ≤ f_ub r`
    for all `r ∈ (0, R0)`:
      `vol(V) * R0^2 + ∫_0^{R0} (r^2 - R0^2) * r^6 * f_ub(r) dr ≤ ∫_V ‖x‖^2`. -/
theorem bathtub_radial_lb
    (V : Set (E 7)) (hVm : MeasurableSet V) (hVb : Bornology.IsBounded V)
    (R0 : ℝ) (hR0 : 0 < R0)
    (f_ub : ℝ → ℝ) (hf_int : IntervalIntegrable (fun r => (r ^ 2 - R0 ^ 2) * r ^ 6 * f_ub r) volume 0 R0)
    (hf_bound : ∀ r ∈ Set.Ioo (0 : ℝ) R0,
      (volume.toSphere {ω : Metric.sphere (0 : E 7) 1 | r • (ω : E 7) ∈ V}).toReal ≤ f_ub r) :
    (volume V).toReal * R0 ^ 2 + ∫ r in (0 : ℝ)..R0, (r ^ 2 - R0 ^ 2) * r ^ 6 * f_ub r ≤
      ∫ x in V, ‖x‖ ^ 2 := by
  have hVfin : volume V ≠ ⊤ := hVb.measure_lt_top.ne
  have hint_norm2 : IntegrableOn (fun x : E 7 => ‖x‖ ^ 2) V volume := by
    have hcomp : IsCompact (closure V) := hVb.isCompact_closure
    exact ((continuous_norm.pow 2).continuousOn.integrableOn_compact hcomp).mono_set subset_closure
  have hint_const : IntegrableOn (fun _ : E 7 => R0 ^ 2) V volume :=
    integrableOn_const hVfin
  have hint_diff : IntegrableOn (fun x : E 7 => ‖x‖ ^ 2 - R0 ^ 2) V volume :=
    hint_norm2.sub hint_const
  have hdecomp : ∫ x in V, ‖x‖ ^ 2 = (volume V).toReal * R0 ^ 2 + ∫ x in V, (‖x‖ ^ 2 - R0 ^ 2) := by
    rw [integral_sub hint_norm2 hint_const, setIntegral_const, smul_eq_mul, measureReal_def]
    ring
  rw [hdecomp]
  gcongr
  -- Split V into (V ∩ ball 0 R0) and (V \ ball 0 R0)
  have hdisj : Disjoint (V ∩ Metric.ball (0 : E 7) R0) (V \ Metric.ball (0 : E 7) R0) :=
    disjoint_sdiff_self_right.mono_left Set.inter_subset_right
  have hunion : (V ∩ Metric.ball (0 : E 7) R0) ∪ (V \ Metric.ball (0 : E 7) R0) = V :=
    Set.inter_union_sdiff V _
  have hsplit : ∫ x in V, (‖x‖ ^ 2 - R0 ^ 2) =
      (∫ x in V ∩ Metric.ball (0 : E 7) R0, (‖x‖ ^ 2 - R0 ^ 2)) +
      (∫ x in V \ Metric.ball (0 : E 7) R0, (‖x‖ ^ 2 - R0 ^ 2)) := by
    rw [← setIntegral_union hdisj (hVm.diff measurableSet_ball)
        (hint_diff.mono_set Set.inter_subset_left) (hint_diff.mono_set Set.sdiff_subset), hunion]
  have hout_nn : 0 ≤ ∫ x in V \ Metric.ball (0 : E 7) R0, (‖x‖ ^ 2 - R0 ^ 2) := by
    refine setIntegral_nonneg (hVm.diff measurableSet_ball) fun x hx => ?_
    have hge : R0 ≤ ‖x‖ := by
      have hn := hx.2
      simp only [Metric.mem_ball, dist_zero_right, not_lt] at hn
      exact hn
    nlinarith
  -- Evaluate the inner integral over `V ∩ ball 0 R0` in spherical coordinates
  let F : E 7 → ℝ := (V ∩ Metric.ball (0 : E 7) R0).indicator (fun x => ‖x‖ ^ 2 - R0 ^ 2)
  have hF_int : Integrable F volume :=
    (integrable_indicator_iff (hVm.inter measurableSet_ball)).mpr (hint_diff.mono_set Set.inter_subset_left)
  have hpolar :
      ∫ x in V ∩ Metric.ball (0 : E 7) R0, (‖x‖ ^ 2 - R0 ^ 2) =
      ∫ r in (0 : ℝ)..R0, (r ^ 2 - R0 ^ 2) * r ^ 6 *
        (volume.toSphere {ω : Metric.sphere (0 : E 7) 1 | r • (ω : E 7) ∈ V}).toReal := by
    rw [← integral_indicator (hVm.inter measurableSet_ball)]
    change ∫ x : E 7, F x = _
    have h1 : ∫ x : E 7, F x =
        ∫ x : ({(0 : E 7)}ᶜ : Set (E 7)), F x.1 ∂(Measure.comap Subtype.val volume) := by
      have hae : ({(0 : E 7)}ᶜ : Set (E 7)) =ᵐ[volume] Set.univ := by
        rw [ae_eq_univ]
        simp [measure_singleton]
      rw [integral_subtype_comap (measurableSet_singleton (0 : E 7)).compl F,
          Measure.restrict_congr_set hae, Measure.restrict_univ]
    have h2 : ∫ x : ({(0 : E 7)}ᶜ : Set (E 7)), F x.1 ∂(Measure.comap Subtype.val volume) =
        ∫ p : Metric.sphere (0 : E 7) 1 × Ioi (0 : ℝ), F (p.2.1 • (p.1 : E 7))
          ∂(volume.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (E 7) - 1))) := by
      have hmp := (volume : Measure (E 7)).measurePreserving_homeomorphUnitSphereProd
      have hcomp := hmp.integral_comp (Homeomorph.measurableEmbedding _)
        (fun p : Metric.sphere (0 : E 7) 1 × Ioi (0 : ℝ) => F (p.2.1 • (p.1 : E 7)))
      rw [← hcomp]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have hne : (x : E 7) ≠ 0 := x.2
      simp only [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
      exact congrArg F (smul_inv_smul₀ (norm_ne_zero_iff.mpr hne) (x : E 7)).symm
    have hF_prod_int : Integrable
        (fun p : Metric.sphere (0 : E 7) 1 × Ioi (0 : ℝ) => F (p.2.1 • (p.1 : E 7)))
        (volume.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ (E 7) - 1))) := by
      have hmp := (volume : Measure (E 7)).measurePreserving_homeomorphUnitSphereProd
      rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
      have hcomap : Integrable (fun x : ({(0 : E 7)}ᶜ : Set (E 7)) => F x.1)
          (Measure.comap Subtype.val volume) :=
        (integrable_comap_subtype_iff (measurableSet_singleton (0 : E 7)).compl).mpr hF_int.integrableOn
      refine hcomap.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Function.comp_apply, homeomorphUnitSphereProd_apply_fst_coe,
        homeomorphUnitSphereProd_apply_snd_coe]
      congr 1
      exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr x.2) (x : E 7)).symm
    rw [h1, h2, integral_prod_symm _ hF_prod_int]
    -- Evaluate the inner spherical integral at each radius `r : Ioi 0`
    have hinner : ∀ r : Ioi (0 : ℝ),
        (∫ ω : Metric.sphere (0 : E 7) 1, F (r.1 • (ω : E 7)) ∂volume.toSphere) =
        if r.1 < R0 then
          (r.1 ^ 2 - R0 ^ 2) * (volume.toSphere {ω : Metric.sphere (0 : E 7) 1 | r.1 • (ω : E 7) ∈ V}).toReal
        else 0 := by
      intro r
      have hr0 : 0 < r.1 := r.2
      by_cases hrR : r.1 < R0
      · simp only [hrR, ↓reduceIte]
        have hfun : (fun ω : Metric.sphere (0 : E 7) 1 => F (r.1 • (ω : E 7))) =
            {ω : Metric.sphere (0 : E 7) 1 | r.1 • (ω : E 7) ∈ V}.indicator (fun _ => r.1 ^ 2 - R0 ^ 2) := by
          ext ω
          have hω1 : ‖(ω : E 7)‖ = 1 := by simp
          have hnorm : ‖r.1 • (ω : E 7)‖ = r.1 := by
            rw [norm_smul, Real.norm_of_nonneg hr0.le, hω1, mul_one]
          have hball : r.1 • (ω : E 7) ∈ Metric.ball (0 : E 7) R0 := by
            simp [Metric.mem_ball, dist_zero_right, hnorm, hrR]
          by_cases hmem : r.1 • (ω : E 7) ∈ V
          · simp [F, Set.indicator_of_mem, hmem, hball, hnorm]
          · simp [F, Set.indicator_of_notMem, hmem]
        have hslice_meas : MeasurableSet {ω : Metric.sphere (0 : E 7) 1 | r.1 • (ω : E 7) ∈ V} :=
          hVm.preimage ((continuous_const_smul r.1).comp continuous_subtype_val).measurable
        rw [hfun, integral_indicator_const _ hslice_meas, smul_eq_mul, measureReal_def, mul_comm]
      · simp only [hrR, ↓reduceIte]
        have hfun : (fun ω : Metric.sphere (0 : E 7) 1 => F (r.1 • (ω : E 7))) = fun _ => 0 := by
          ext ω
          have hω1 : ‖(ω : E 7)‖ = 1 := by simp
          have hnorm : ‖r.1 • (ω : E 7)‖ = r.1 := by
            rw [norm_smul, Real.norm_of_nonneg hr0.le, hω1, mul_one]
          have hnotball : r.1 • (ω : E 7) ∉ Metric.ball (0 : E 7) R0 := by
            simp [Metric.mem_ball, dist_zero_right, hnorm, hrR]
          simp [F, hnotball]
        rw [hfun, integral_zero]
    simp_rw [hinner]
    -- Unfold `volumeIoiPow (7 - 1)` = `volumeIoiPow 6`
    have hdim : Module.finrank ℝ (E 7) - 1 = 6 := by simp
    rw [hdim]
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul (measurable_subtype_coe.pow_const _).real_toNNReal,
        integral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => Real.toNNReal (r ^ 6) •
            (if r < R0 then (r ^ 2 - R0 ^ 2) *
              (volume.toSphere {ω : Metric.sphere (0 : E 7) 1 | r • (ω : E 7) ∈ V}).toReal else 0)),
        intervalIntegral.integral_of_le hR0.le,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    -- Replace integral over `Ioi 0` of indicator `r < R0` with integral over `Ioo 0 R0`
    have hioo :
        (∫ r in Ioi (0 : ℝ), Real.toNNReal (r ^ 6) •
          (if r < R0 then (r ^ 2 - R0 ^ 2) *
            (volume.toSphere {ω : Metric.sphere (0 : E 7) 1 | r • (ω : E 7) ∈ V}).toReal else 0)) =
        ∫ r in Ioo (0 : ℝ) R0, (r ^ 2 - R0 ^ 2) * r ^ 6 *
          (volume.toSphere {ω : Metric.sphere (0 : E 7) 1 | r • (ω : E 7) ∈ V}).toReal := by
      have heq_ind :
          (fun r : ℝ => Real.toNNReal (r ^ 6) •
            (if r < R0 then (r ^ 2 - R0 ^ 2) *
              (volume.toSphere {ω : Metric.sphere (0 : E 7) 1 | r • (ω : E 7) ∈ V}).toReal else 0)) =
          (Iio R0).indicator (fun r : ℝ => Real.toNNReal (r ^ 6) •
            ((r ^ 2 - R0 ^ 2) *
              (volume.toSphere {ω : Metric.sphere (0 : E 7) 1 | r • (ω : E 7) ∈ V}).toReal)) := by
        ext r
        by_cases hr : r < R0 <;> simp [Set.indicator, hr]
      rw [heq_ind, setIntegral_indicator measurableSet_Iio]
      have hinter : Ioi (0 : ℝ) ∩ Iio R0 = Ioo (0 : ℝ) R0 := rfl
      rw [hinter]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.1.le _)]
      ring
    exact hioo
  -- Also note integrability of the spherical-slice integrand on `0..R0`
  have hslice_int : IntervalIntegrable
      (fun r : ℝ => (r ^ 2 - R0 ^ 2) * r ^ 6 *
        (volume.toSphere {ω : Metric.sphere (0 : E 7) 1 | r • (ω : E 7) ∈ V}).toReal)
      volume 0 R0 := by
    have hmp := (volume : Measure (E 7)).measurePreserving_homeomorphUnitSphereProd
    have hF_prod_int : Integrable
        (fun p : Metric.sphere (0 : E 7) 1 × Ioi (0 : ℝ) => F (p.2.1 • (p.1 : E 7)))
        (volume.toSphere.prod (Measure.volumeIoiPow 6)) := by
      have hdim : Module.finrank ℝ (E 7) - 1 = 6 := by simp
      rw [← hdim, ← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
      have hcomap : Integrable (fun x : ({(0 : E 7)}ᶜ : Set (E 7)) => F x.1)
          (Measure.comap Subtype.val volume) :=
        (integrable_comap_subtype_iff (measurableSet_singleton (0 : E 7)).compl).mpr hF_int.integrableOn
      refine hcomap.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Function.comp_apply, homeomorphUnitSphereProd_apply_fst_coe,
        homeomorphUnitSphereProd_apply_snd_coe]
      congr 1
      exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr x.2) (x : E 7)).symm
    have hint_r := hF_prod_int.integral_prod_right
    have hint_ioi : IntegrableOn
        (fun r : ℝ => Real.toNNReal (r ^ 6) •
          (if r < R0 then (r ^ 2 - R0 ^ 2) *
            (volume.toSphere {ω : Metric.sphere (0 : E 7) 1 | r • (ω : E 7) ∈ V}).toReal else 0))
        (Ioi (0 : ℝ)) volume := by
      rw [← integrable_comap_subtype_iff measurableSet_Ioi]
      have := (integrable_withDensity_iff_integrable_smul
        (measurable_subtype_coe.pow_const _).real_toNNReal).mp hint_r
      refine this.congr (Filter.Eventually.of_forall fun r => ?_)
      dsimp only
      congr 1
      have hr0 : 0 < r.1 := r.2
      by_cases hrR : r.1 < R0
      · simp only [hrR, ↓reduceIte]
        have hfun : (fun ω : Metric.sphere (0 : E 7) 1 => F (r.1 • (ω : E 7))) =
            {ω : Metric.sphere (0 : E 7) 1 | r.1 • (ω : E 7) ∈ V}.indicator (fun _ => r.1 ^ 2 - R0 ^ 2) := by
          ext ω
          have hω1 : ‖(ω : E 7)‖ = 1 := by simp
          have hnorm : ‖r.1 • (ω : E 7)‖ = r.1 := by
            rw [norm_smul, Real.norm_of_nonneg hr0.le, hω1, mul_one]
          have hball : r.1 • (ω : E 7) ∈ Metric.ball (0 : E 7) R0 := by
            simp [Metric.mem_ball, dist_zero_right, hnorm, hrR]
          by_cases hmem : r.1 • (ω : E 7) ∈ V
          · simp [F, Set.indicator_of_mem, hmem, hball, hnorm]
          · simp [F, Set.indicator_of_notMem, hmem]
        have hslice_meas : MeasurableSet {ω : Metric.sphere (0 : E 7) 1 | r.1 • (ω : E 7) ∈ V} :=
          hVm.preimage ((continuous_const_smul r.1).comp continuous_subtype_val).measurable
        rw [hfun, integral_indicator_const _ hslice_meas, smul_eq_mul, measureReal_def, mul_comm]
      · simp only [hrR, ↓reduceIte]
        have hfun : (fun ω : Metric.sphere (0 : E 7) 1 => F (r.1 • (ω : E 7))) = fun _ => 0 := by
          ext ω
          have hω1 : ‖(ω : E 7)‖ = 1 := by simp
          have hnorm : ‖r.1 • (ω : E 7)‖ = r.1 := by
            rw [norm_smul, Real.norm_of_nonneg hr0.le, hω1, mul_one]
          have hnotball : r.1 • (ω : E 7) ∉ Metric.ball (0 : E 7) R0 := by
            simp [Metric.mem_ball, dist_zero_right, hnorm, hrR]
          simp [F, hnotball]
        rw [hfun, integral_zero]
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hR0.le]
    refine (hint_ioi.mono_set Ioo_subset_Ioi_self).congr_fun (fun r hr => ?_) measurableSet_Ioo
    simp only [hr.2, ↓reduceIte, NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.1.le _)]
    ring
  -- Monotonicity on `(0, R0)` since `r^2 - R0^2 ≤ 0` and `r^6 ≥ 0`
  have hmono :
      ∫ r in (0 : ℝ)..R0, (r ^ 2 - R0 ^ 2) * r ^ 6 * f_ub r ≤
      ∫ r in (0 : ℝ)..R0, (r ^ 2 - R0 ^ 2) * r ^ 6 *
        (volume.toSphere {ω : Metric.sphere (0 : E 7) 1 | r • (ω : E 7) ∈ V}).toReal := by
    refine intervalIntegral.integral_mono_ae_restrict hR0.le hf_int hslice_int ?_
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hcoeff_np : (r ^ 2 - R0 ^ 2) * r ^ 6 ≤ 0 := by
      have h1 : r ^ 2 - R0 ^ 2 ≤ 0 := by nlinarith [hr.1, hr.2]
      have h2 : 0 ≤ r ^ 6 := pow_nonneg hr.1.le 6
      nlinarith
    exact mul_le_mul_of_nonpos_left (hf_bound r hr) hcoeff_np
  linarith

/-- Closed-form polynomial integral `J_0(R) = ∫_0^R (r^2 - R^2) r^6 dr = -2/63 * R^9`. -/
lemma integral_bathtub_J0 (R : ℝ) :
    ∫ r in (0 : ℝ)..R, (r ^ 2 - R ^ 2) * r ^ 6 = (-2 / 63 : ℝ) * R ^ 9 := by
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt (fun t : ℝ => (1 / 9 : ℝ) * t ^ 9 - (1 / 7 : ℝ) * R ^ 2 * t ^ 7)
        ((r ^ 2 - R ^ 2) * r ^ 6) r := by
    intro r _
    have d9 : HasDerivAt (fun t : ℝ => (1 / 9 : ℝ) * t ^ 9) ((1 / 9 : ℝ) * (9 * r ^ 8)) r :=
      (hasDerivAt_pow 9 r).const_mul (1 / 9 : ℝ)
    have d7 : HasDerivAt (fun t : ℝ => (1 / 7 : ℝ) * R ^ 2 * t ^ 7)
        ((1 / 7 : ℝ) * R ^ 2 * (7 * r ^ 6)) r :=
      (hasDerivAt_pow 7 r).const_mul ((1 / 7 : ℝ) * R ^ 2)
    convert d9.sub d7 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ => (t ^ 2 - R ^ 2) * t ^ 6).intervalIntegrable 0 R)]
  ring

/-- Closed-form polynomial integral `J_1(a, R) = ∫_a^R (r^2 - R^2) r^6 s6CapPoly(a / r) dr`
    for `0 < a ≤ R`. Every power of `r` in the integrand is a non-negative integer power! -/
lemma integral_bathtub_J1 {a R : ℝ} (ha : 0 < a) (haR : a ≤ R) :
    ∫ r in a..R, (r ^ 2 - R ^ 2) * r ^ 6 * s6CapPoly (a / r) =
      (-1 / 63 : ℝ) * R ^ 9 +
      a * ((5 / 128 : ℝ) * R ^ 8 - (5 / 96 : ℝ) * R ^ 6 * a ^ 2 +
           (3 / 64 : ℝ) * R ^ 4 * a ^ 4 - (5 / 224 : ℝ) * R ^ 2 * a ^ 6 +
           (5 / 1152 : ℝ) * a ^ 8) := by
  let poly : ℝ → ℝ := fun r =>
    (1 / 2 : ℝ) * r ^ 8 - (1 / 2 : ℝ) * R ^ 2 * r ^ 6
    - (15 / 16 : ℝ) * a * r ^ 7 + (15 / 16 : ℝ) * a * R ^ 2 * r ^ 5
    + (5 / 8 : ℝ) * a ^ 3 * r ^ 5 - (5 / 8 : ℝ) * a ^ 3 * R ^ 2 * r ^ 3
    - (3 / 16 : ℝ) * a ^ 5 * r ^ 3 + (3 / 16 : ℝ) * a ^ 5 * R ^ 2 * r
  have hcongr : ∫ r in a..R, (r ^ 2 - R ^ 2) * r ^ 6 * s6CapPoly (a / r) =
      ∫ r in a..R, poly r := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le haR] at hr
    have hr0 : r ≠ 0 := (lt_of_lt_of_le ha hr.1).ne'
    unfold s6CapPoly
    dsimp [poly]
    field_simp [hr0]
    ring
  rw [hcongr]
  let F : ℝ → ℝ := fun t =>
    (1 / 18 : ℝ) * t ^ 9 - (1 / 14 : ℝ) * R ^ 2 * t ^ 7
    - (15 / 128 : ℝ) * a * t ^ 8 + (5 / 32 : ℝ) * a * R ^ 2 * t ^ 6
    + (5 / 48 : ℝ) * a ^ 3 * t ^ 6 - (5 / 32 : ℝ) * a ^ 3 * R ^ 2 * t ^ 4
    - (3 / 64 : ℝ) * a ^ 5 * t ^ 4 + (3 / 32 : ℝ) * a ^ 5 * R ^ 2 * t ^ 2
  have hderiv : ∀ r ∈ Set.uIcc a R, HasDerivAt F (poly r) r := by
    intro r _
    have d1 := (hasDerivAt_pow 9 r).const_mul (1 / 18 : ℝ)
    have d2 := (hasDerivAt_pow 7 r).const_mul ((1 / 14 : ℝ) * R ^ 2)
    have d3 := (hasDerivAt_pow 8 r).const_mul ((15 / 128 : ℝ) * a)
    have d4 := (hasDerivAt_pow 6 r).const_mul ((5 / 32 : ℝ) * a * R ^ 2)
    have d5 := (hasDerivAt_pow 6 r).const_mul ((5 / 48 : ℝ) * a ^ 3)
    have d6 := (hasDerivAt_pow 4 r).const_mul ((5 / 32 : ℝ) * a ^ 3 * R ^ 2)
    have d7 := (hasDerivAt_pow 4 r).const_mul ((3 / 64 : ℝ) * a ^ 5)
    have d8 := (hasDerivAt_pow 2 r).const_mul ((3 / 32 : ℝ) * a ^ 5 * R ^ 2)
    convert ((((((d1.sub d2).sub d3).add d4).add d5).sub d6).sub d7).add d8 using 1
    dsimp [poly]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous poly).intervalIntegrable a R)]
  dsimp [F]; ring

private lemma integral_ite_ge_s6CapPoly (c a R0 : ℝ) (ha : 0 < a) (haR : a ≤ R0) :
    let g : ℝ → ℝ := fun r => if a ≤ r then c * ((r ^ 2 - R0 ^ 2) * r ^ 6 * s6CapPoly (a / r)) else 0
    IntervalIntegrable g volume 0 R0 ∧
    ∫ r in (0 : ℝ)..R0, g r = c * ∫ r in a..R0, (r ^ 2 - R0 ^ 2) * r ^ 6 * s6CapPoly (a / r) := by
  intro g
  have hzero_ae : ∀ᵐ r ∂(volume.restrict (Set.uIoc 0 a)), g r = 0 := by
    rw [Set.uIoc_of_le ha.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    simp [g, not_le.mpr hr.2]
  have h0a_int : IntervalIntegrable g volume 0 a :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_ae (hzero_ae.mono fun r hr => hr.symm)
  have h0a_val : ∫ r in (0 : ℝ)..a, g r = 0 := by
    have hcon : ∫ r in (0 : ℝ)..a, g r = ∫ _r in (0 : ℝ)..a, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc] at hzero_ae
      exact hzero_ae
    rw [hcon]; simp
  have hcont_aR : ContinuousOn (fun r : ℝ => c * ((r ^ 2 - R0 ^ 2) * r ^ 6 * s6CapPoly (a / r)))
      (Set.uIcc a R0) := by
    rw [Set.uIcc_of_le haR]
    have hdiv : ContinuousOn (fun r : ℝ => a / r) (Set.Icc a R0) :=
      continuousOn_const.div continuousOn_id (fun r hr => (lt_of_lt_of_le ha hr.1).ne')
    have hcap : ContinuousOn (fun r : ℝ => s6CapPoly (a / r)) (Set.Icc a R0) := by
      unfold s6CapPoly
      exact continuousOn_const.mul
        (((continuousOn_const.sub (continuousOn_const.mul hdiv)).add
          (continuousOn_const.mul (hdiv.pow 3))).sub
          (continuousOn_const.mul (hdiv.pow 5)))
    exact continuousOn_const.mul
      ((((continuousOn_id.pow 2).sub continuousOn_const).mul (continuousOn_id.pow 6)).mul hcap)
  have haR_eq : ∀ r ∈ Set.uIcc a R0,
      g r = c * ((r ^ 2 - R0 ^ 2) * r ^ 6 * s6CapPoly (a / r)) := by
    intro r hr
    rw [Set.uIcc_of_le haR] at hr
    simp [g, hr.1]
  have haR_int : IntervalIntegrable g volume a R0 := by
    refine hcont_aR.intervalIntegrable.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    exact (haR_eq r (Set.Ioc_subset_Icc_self hr)).symm
  refine ⟨h0a_int.trans haR_int, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h0a_int haR_int, h0a_val, zero_add,
      intervalIntegral.integral_congr haR_eq, intervalIntegral.integral_const_mul]

private lemma e7Dual_numeric_lb {I2 : ℝ}
    (hbt : (8 : ℝ) * (1119 / 1000 : ℝ) ^ 2 +
      ((16 / 15 : ℝ) * Real.pi ^ 3) *
        ((-107284105804783105989829103481 / 3500000000000000000000000000 : ℝ) +
         (-9006858226236337003023687 / 6400000000000000000000000 : ℝ) * Real.sqrt 3 +
         (597552111834714332331418647 / 25600000000000000000000000 : ℝ) * Real.sqrt 2) ≤ I2) :
    (72747945969 / 1000000000000 : ℝ) < I2 / (56 * (8 : ℝ) ^ (2 / (7 : ℝ))) := by
  have hs3_hi : Real.sqrt 3 < (173205080756888 / 100000000000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2_lo : (141421356237309 / 100000000000000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hpi_hi : Real.pi < (3141592653589794 / 1000000000000000 : ℝ) := by
    have h := Real.pi_lt_d20
    linarith
  have hpi3_hi : Real.pi ^ 3 < (3141592653589794 / 1000000000000000 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by norm_num)
  set exprLo : ℝ :=
    (-107284105804783105989829103481 / 3500000000000000000000000000 : ℝ) +
    (-9006858226236337003023687 / 6400000000000000000000000 : ℝ) *
      (173205080756888 / 100000000000000 : ℝ) +
    (597552111834714332331418647 / 25600000000000000000000000 : ℝ) *
      (141421356237309 / 100000000000000 : ℝ)
  have hexpr_lb :
      exprLo <
      (-107284105804783105989829103481 / 3500000000000000000000000000 : ℝ) +
      (-9006858226236337003023687 / 6400000000000000000000000 : ℝ) * Real.sqrt 3 +
      (597552111834714332331418647 / 25600000000000000000000000 : ℝ) * Real.sqrt 2 := by
    dsimp [exprLo]; nlinarith
  have hexprLo_neg : exprLo < 0 := by norm_num [exprLo]
  have hS6_pos : (0 : ℝ) < (16 / 15 : ℝ) * Real.pi ^ 3 := by positivity
  have hS6_hi : (16 / 15 : ℝ) * Real.pi ^ 3 <
      (16 / 15 : ℝ) * (3141592653589794 / 1000000000000000 : ℝ) ^ 3 := by
    nlinarith
  have hI2_lb :
      (8 : ℝ) * (1119 / 1000 : ℝ) ^ 2 +
        ((16 / 15 : ℝ) * (3141592653589794 / 1000000000000000 : ℝ) ^ 3) * exprLo < I2 := by
    have hstep1 := mul_lt_mul_of_pos_left hexpr_lb hS6_pos
    have hstep2 := mul_lt_mul_of_neg_right hS6_hi hexprLo_neg
    linarith
  have hr64_hi : (8 : ℝ) ^ (2 / (7 : ℝ)) < (181144732852782 / 100000000000000 : ℝ) := by
    have hpow : ((8 : ℝ) ^ (2 / (7 : ℝ))) ^ 7 = 64 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]
      norm_num
    have hgt : (64 : ℝ) < (181144732852782 / 100000000000000 : ℝ) ^ 7 := by norm_num
    by_contra hnot
    push Not at hnot
    have hle := pow_le_pow_left₀ (by norm_num) hnot 7
    linarith
  have hden_pos : 0 < 56 * (8 : ℝ) ^ (2 / (7 : ℝ)) := by positivity
  rw [lt_div_iff₀ hden_pos]
  have hnum_check :
      (72747945969 / 1000000000000 : ℝ) * (56 * (181144732852782 / 100000000000000 : ℝ)) <
        (8 : ℝ) * (1119 / 1000 : ℝ) ^ 2 +
        ((16 / 15 : ℝ) * (3141592653589794 / 1000000000000000 : ℝ) ^ 3) * exprLo := by
    norm_num [exprLo]
  have hscale :
      (72747945969 / 1000000000000 : ℝ) * (56 * (8 : ℝ) ^ (2 / (7 : ℝ))) <
        (72747945969 / 1000000000000 : ℝ) * (56 * (181144732852782 / 100000000000000 : ℝ)) := by
    nlinarith
  linarith

/-- Certified closed-form lower bound on `G(E_7^*)` for EVERY basis `b` whose Gram matrix
    equals `e7DualGram`: `72747945969 / 10^12 < G b` (`> 0.072747945969`). -/
theorem e7Dual_G_lb
    (b : Module.Basis (Fin 7) ℝ (E 7))
    (hA : gram b = e7DualGram.map (Int.cast : ℤ → ℝ)) :
    (72747945969 / 1000000000000 : ℝ) < G b := by
  -- 1. Covolume of `b` equals `8`
  have hcov_pos : 0 < covol b := covol_pos b
  have hcov_sq : covol b ^ 2 = 64 := by
    rw [covol_sq_eq_det_gram, hA, ← Int.cast_det, e7DualGram_det]; norm_num
  have hcov : covol b = 8 := by nlinarith
  have hvolV : (volume (voronoi b)).toReal = 8 := by
    rw [volume_voronoi b, hcov]
  -- 2. Construct the 56 minimal lattice vectors `v i ∈ lattice b` and unit directions `u i`
  let v : Fin 56 → E 7 := fun i => ∑ k : Fin 7, (e7DualMinCoords i k : ℝ) • b k
  let u : Fin 56 → E 7 := fun i => (1 / Real.sqrt 3) • v i
  have hv_mem : ∀ i : Fin 56, v i ∈ lattice b := by
    intro i
    dsimp [v]
    refine Submodule.sum_mem (lattice b) fun k _ => ?_
    have hb : b k ∈ lattice b := Submodule.subset_span (Set.mem_range_self k)
    rw [Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem (lattice b) _ hb
  have hv_inner : ∀ i j : Fin 56, ⟪v i, v j⟫ = (e7DualQForm (e7DualMinCoords i) (e7DualMinCoords j) : ℝ) := by
    intro i j
    dsimp [v, e7DualQForm]
    rw [sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
    push_cast
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    have hab : ⟪b a, b c⟫ = (e7DualGram a c : ℝ) := by
      have := congrFun (congrFun hA a) c
      simpa [gram] using this
    rw [hab]; ring
  obtain ⟨hnorm56, hpairs_trich, hcard_p1, hcard_m1, hcard_m3⟩ := e7Dual_shell56_inner_products
  have hv_norm_sq : ∀ i : Fin 56, ‖v i‖ ^ 2 = 3 := by
    intro i
    rw [← real_inner_self_eq_norm_sq, hv_inner, hnorm56 i]; norm_num
  have hu_norm : ∀ i : Fin 56, ‖u i‖ = 1 := by
    intro i
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hvn : ‖v i‖ = Real.sqrt 3 := by
      rw [← Real.sqrt_sq (norm_nonneg (v i)), hv_norm_sq i]
    rw [hvn]
    exact one_div_mul_cancel (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hu_inner : ∀ i j : Fin 56,
      ⟪u i, u j⟫ = (e7DualQForm (e7DualMinCoords i) (e7DualMinCoords j) : ℝ) / 3 := by
    intro i j
    dsimp [u]
    rw [inner_smul_left, inner_smul_right, conj_trivial, hv_inner]
    have hs3 : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = 1 / 3 := by
      rw [one_div_mul_one_div, ← sq, Real.sq_sqrt (by norm_num)]
    rw [← mul_assoc, hs3, one_div_mul_eq_div]
  -- 3. Spherical survival upper bound at every radius `r ∈ (0, R0)`
  let R0 : ℝ := 1119 / 1000
  let H : ℝ := Real.sqrt 3 / 2
  let rPair : ℝ := 3 * Real.sqrt 2 / 4
  have hR0_pos : 0 < R0 := by norm_num [R0]
  have hH_pos : 0 < H := by positivity
  have hrPair_pos : 0 < rPair := by positivity
  have hH_lt_rPair : H < rPair := by
    dsimp [H, rPair]
    have hsq : (Real.sqrt 3 / 2) ^ 2 < (3 * Real.sqrt 2 / 4) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hrPair_lt_R0 : rPair < R0 := by
    dsimp [rPair, R0]
    have hsq : (3 * Real.sqrt 2 / 4) ^ 2 < (1119 / 1000 : ℝ) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hR0_lt_32 : R0 < 3 / 2 := by norm_num [R0]
  let S6 : ℝ := (16 / 15 : ℝ) * Real.pi ^ 3
  let f_ub : ℝ → ℝ := fun r =>
    S6 * (1 - (if H ≤ r then 56 * s6CapPoly (H / r) else 0) +
              (if rPair ≤ r then 756 * s6CapPoly (rPair / r) else 0))
  have hf_bound : ∀ r ∈ Set.Ioo (0 : ℝ) R0,
      (volume.toSphere {ω : Metric.sphere (0 : E 7) 1 | r • (ω : E 7) ∈ voronoi b}).toReal ≤ f_ub r := by
    intro r ⟨hr0, hrR⟩
    let slice : Set (Metric.sphere (0 : E 7) 1) := {ω | r • (ω : E 7) ∈ voronoi b}
    have hslice_meas : MeasurableSet slice :=
      (measurableSet_voronoi b).preimage ((continuous_const_smul r).comp continuous_subtype_val).measurable
    by_cases hHr : H ≤ r
    · -- For `H ≤ r < R0`, apply `dawson_sankoff_measure` at `k = 1` to the 56 open caps!
      let c : ℝ := H / r
      have hc0 : 0 ≤ c := by positivity
      have hc1 : c ≤ 1 := (div_le_one hr0).mpr hHr
      let Ecap : Fin 56 → Set (Metric.sphere (0 : E 7) 1) := fun i => openCap (u i) c
      let U : Set (Metric.sphere (0 : E 7) 1) := ⋃ i : Fin 56, Ecap i
      have hU_meas : MeasurableSet U := MeasurableSet.iUnion (fun i => measurableSet_openCap (u i) c)
      -- Every point in `slice` avoids every excluded cap `Ecap i`
      have hdisj : Disjoint slice U := by
        rw [Set.disjoint_left]
        intro ω hωS hωU
        simp only [U, Set.mem_iUnion, Ecap, openCap, Set.mem_ofPred_eq] at hωU
        obtain ⟨i, hi⟩ := hωU
        have hmem : r • (ω : E 7) ∈ voronoi b := hωS
        have hle := (mem_voronoi_iff b).mp hmem (v i) (hv_mem i)
        rw [hv_norm_sq i, inner_smul_left] at hle
        simp only [conj_trivial] at hle
        have hcu : ⟪(ω : E 7), u i⟫ = (1 / Real.sqrt 3) * ⟪(ω : E 7), v i⟫ := by
          dsimp [u]; rw [inner_smul_right]
        rw [hcu] at hi
        dsimp [c, H] at hi
        have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        have hmul : Real.sqrt 3 / 2 < (1 / Real.sqrt 3 * ⟪(ω : E 7), v i⟫) * r :=
          (div_lt_iff₀ hr0).mp hi
        have hmul2 : 3 / 2 < r * ⟪(ω : E 7), v i⟫ := by
          have hstep := mul_lt_mul_of_pos_left hmul hs3
          have h1 : Real.sqrt 3 * (Real.sqrt 3 / 2) = 3 / 2 := by
            rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]
          have h2 : Real.sqrt 3 * ((1 / Real.sqrt 3 * ⟪(ω : E 7), v i⟫) * r) = r * ⟪(ω : E 7), v i⟫ := by
            field_simp [hs3.ne']
          linarith
        linarith
      -- Therefore `toSphere slice + toSphere U ≤ toSphere univ = S6`
      have hsub_add :
          (volume.toSphere slice).toReal + (volume.toSphere U).toReal ≤ S6 := by
        have hle : volume.toSphere (slice ∪ U) ≤ volume.toSphere Set.univ :=
          measure_mono (Set.subset_univ _)
        rw [measure_union hdisj hU_meas] at hle
        have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hle
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), toSphere_univ_E7] at hreal
        exact hreal
      -- Apply `dawson_sankoff_measure` at `k = 1`
      have hds := dawson_sankoff_measure volume.toSphere Ecap
        (fun i => measurableSet_openCap (u i) c) 1 le_rfl
      have hds1 :
          (∑ i : Fin 56, (volume.toSphere (Ecap i)).toReal) -
          (∑ p ∈ (Finset.univ.filter (fun p : Fin 56 × Fin 56 => p.1 < p.2)),
            (volume.toSphere (Ecap p.1 ∩ Ecap p.2)).toReal) ≤
          (volume.toSphere U).toReal := by
        have hc1 : (2 : ℝ) / ((1 : ℝ) + 1) = 1 := by norm_num
        simp only [Nat.cast_one, hc1, one_mul] at hds
        exact hds
      -- Single-cap sum = 56 * S6 * s6CapPoly (H / r)
      have hS1 : (∑ i : Fin 56, (volume.toSphere (Ecap i)).toReal) = 56 * (S6 * s6CapPoly c) := by
        have hterm : ∀ i : Fin 56, (volume.toSphere (Ecap i)).toReal = S6 * s6CapPoly c :=
          fun i => s6_cap_fraction_poly (hu_norm i) hc0 hc1
        simp_rw [hterm]
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        norm_num
      -- Pairwise-cap sum ≤ if rPair ≤ r then 756 * S6 * s6CapPoly (rPair / r) else 0
      let pairs := Finset.univ.filter (fun p : Fin 56 × Fin 56 => p.1 < p.2)
      let pairsP1 := Finset.univ.filter (fun p : Fin 56 × Fin 56 =>
        p.1 < p.2 ∧ e7DualQForm (e7DualMinCoords p.1) (e7DualMinCoords p.2) = 1)
      have hsqrt_rel : Real.sqrt (3 / 2 : ℝ) * c = rPair / r := by
        dsimp [c, H, rPair]
        have h1 : Real.sqrt (3 / 2 : ℝ) * Real.sqrt 3 = 3 * Real.sqrt 2 / 2 := by
          have hsq : (Real.sqrt (3 / 2 : ℝ) * Real.sqrt 3) ^ 2 = (3 * Real.sqrt 2 / 2) ^ 2 := by
            rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num),
                Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
            norm_num
          exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
        calc Real.sqrt (3 / 2 : ℝ) * (Real.sqrt 3 / 2 / r)
            = (Real.sqrt (3 / 2 : ℝ) * Real.sqrt 3) / (2 * r) := by ring
          _ = (3 * Real.sqrt 2 / 2) / (2 * r) := by rw [h1]
          _ = 3 * Real.sqrt 2 / 4 / r := by ring
      have hc_gt_inv_s3 : 1 / Real.sqrt 3 ≤ c := by
        dsimp [c, H]
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) hr0]
        have hmul : Real.sqrt 3 / 2 * Real.sqrt 3 = 3 / 2 := by
          rw [div_mul_eq_mul_div, Real.mul_self_sqrt (by norm_num)]
        rw [hmul, one_mul]
        exact le_of_lt (lt_trans hrR hR0_lt_32)
      have hpair_zero_not_p1 : ∀ p ∈ pairs, p ∉ pairsP1 →
          (volume.toSphere (Ecap p.1 ∩ Ecap p.2)).toReal = 0 := by
        intro p hp hnot
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [pairsP1, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnot
        have hne1 := hnot hp
        rcases hpairs_trich p.1 p.2 hp with h1 | hm1 | hm3
        · exact absurd h1 hne1
        · have hip : ⟪u p.1, u p.2⟫ = -1 / 3 := by rw [hu_inner, hm1]; norm_num
          have hemp := (cap_disjoint_of_neg_inner (hu_norm p.1) (hu_norm p.2)).2 c hc_gt_inv_s3 hip
          simp [Ecap, hemp]
        · have hip : ⟪u p.1, u p.2⟫ = -1 := by rw [hu_inner, hm3]; norm_num
          have hc_pos : 0 < c := by positivity
          have hemp := (cap_disjoint_of_neg_inner (hu_norm p.1) (hu_norm p.2)).1 c hc_pos hip
          simp [Ecap, hemp]
      have hS2_eq :
          ∑ p ∈ pairs, (volume.toSphere (Ecap p.1 ∩ Ecap p.2)).toReal =
          ∑ p ∈ pairsP1, (volume.toSphere (Ecap p.1 ∩ Ecap p.2)).toReal := by
        symm
        refine Finset.sum_subset (fun p hp => by
          simp only [pairsP1, pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp.1) hpair_zero_not_p1
      have hS2_le :
          ∑ p ∈ pairsP1, (volume.toSphere (Ecap p.1 ∩ Ecap p.2)).toReal ≤
          if rPair ≤ r then 756 * (S6 * s6CapPoly (rPair / r)) else 0 := by
        by_cases hpr : rPair ≤ r
        · simp only [hpr, ↓reduceIte]
          have hterm_le : ∀ p ∈ pairsP1,
              (volume.toSphere (Ecap p.1 ∩ Ecap p.2)).toReal ≤ S6 * s6CapPoly (rPair / r) := by
            intro p hp
            simp only [pairsP1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            have hip : ⟪u p.1, u p.2⟫ = 1 / 3 := by rw [hu_inner, hp.2]; norm_num
            obtain ⟨hm_norm, hsub⟩ := cap_inter_subset_mid_cap (hu_norm p.1) (hu_norm p.2) hip c
            rw [hsqrt_rel] at hsub
            have hmono_m : (volume.toSphere (Ecap p.1 ∩ Ecap p.2)).toReal ≤
                (volume.toSphere (openCap (Real.sqrt (3 / 8 : ℝ) • (u p.1 + u p.2)) (rPair / r))).toReal :=
              ENNReal.toReal_mono (measure_ne_top volume.toSphere _) (measure_mono hsub)
            rw [s6_cap_fraction_poly hm_norm (by positivity) ((div_le_one hr0).mpr hpr)] at hmono_m
            exact hmono_m
          calc ∑ p ∈ pairsP1, (volume.toSphere (Ecap p.1 ∩ Ecap p.2)).toReal
              ≤ ∑ _p ∈ pairsP1, (S6 * s6CapPoly (rPair / r)) := Finset.sum_le_sum hterm_le
            _ = 756 * (S6 * s6CapPoly (rPair / r)) := by
                rw [Finset.sum_const, hcard_p1, nsmul_eq_mul]; norm_num
        · simp only [hpr, ↓reduceIte]
          have h1le : 1 ≤ rPair / r := (one_le_div hr0).mpr (le_of_not_ge hpr)
          have hterm0 : ∀ p ∈ pairsP1, (volume.toSphere (Ecap p.1 ∩ Ecap p.2)).toReal = 0 := by
            intro p hp
            simp only [pairsP1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            have hip : ⟪u p.1, u p.2⟫ = 1 / 3 := by rw [hu_inner, hp.2]; norm_num
            obtain ⟨hm_norm, hsub⟩ := cap_inter_subset_mid_cap (hu_norm p.1) (hu_norm p.2) hip c
            rw [hsqrt_rel, cap_empty_of_one_le hm_norm h1le, Set.subset_empty_iff] at hsub
            simp [Ecap, hsub]
          rw [Finset.sum_eq_zero hterm0]
      dsimp [f_ub]
      simp only [hHr, ↓reduceIte]
      split_ifs at hS2_le ⊢ <;> linarith
    · -- For `0 < r < H`, trivial bound `toSphere slice ≤ toSphere univ = S6`
      have hnotPair : ¬ (rPair ≤ r) := by linarith
      dsimp [f_ub]
      simp only [hHr, hnotPair, ↓reduceIte]
      have hle : (volume.toSphere slice).toReal ≤ (volume.toSphere Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top volume.toSphere _) (measure_mono (Set.subset_univ slice))
      rw [toSphere_univ_E7] at hle
      dsimp [S6, slice] at hle ⊢
      linarith
  -- 4. Compute exact closed-form integral `∫_0^{R0} (r^2 - R0^2) r^6 f_ub(r) dr`
  let g0 : ℝ → ℝ := fun r => (r ^ 2 - R0 ^ 2) * r ^ 6
  let g1 : ℝ → ℝ := fun r => if H ≤ r then 56 * ((r ^ 2 - R0 ^ 2) * r ^ 6 * s6CapPoly (H / r)) else 0
  let g2 : ℝ → ℝ := fun r => if rPair ≤ r then 756 * ((r ^ 2 - R0 ^ 2) * r ^ 6 * s6CapPoly (rPair / r)) else 0
  have hf_eq : (fun r => (r ^ 2 - R0 ^ 2) * r ^ 6 * f_ub r) =
      fun r => S6 * (g0 r - g1 r + g2 r) := by
    ext r
    dsimp [f_ub, g0, g1, g2]
    split_ifs <;> ring
  have hg0_int : IntervalIntegrable g0 volume 0 R0 :=
    (by fun_prop : Continuous g0).intervalIntegrable 0 R0
  obtain ⟨hg1_int, hg1_eval⟩ :=
    integral_ite_ge_s6CapPoly 56 H R0 hH_pos (le_trans hH_lt_rPair.le hrPair_lt_R0.le)
  obtain ⟨hg2_int, hg2_eval⟩ :=
    integral_ite_ge_s6CapPoly 756 rPair R0 hrPair_pos hrPair_lt_R0.le
  have hf_int : IntervalIntegrable (fun r => (r ^ 2 - R0 ^ 2) * r ^ 6 * f_ub r) volume 0 R0 := by
    rw [hf_eq]
    exact ((hg0_int.sub hg1_int).add hg2_int).const_mul S6
  have hbt := bathtub_radial_lb (voronoi b) (measurableSet_voronoi b) (isCompact_voronoi b).isBounded
    R0 hR0_pos f_ub hf_int hf_bound
  rw [hvolV, hf_eq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hg0_int.sub hg1_int) hg2_int,
      intervalIntegral.integral_sub hg0_int hg1_int,
      integral_bathtub_J0 R0, hg1_eval, hg2_eval,
      integral_bathtub_J1 hH_pos (le_trans hH_lt_rPair.le hrPair_lt_R0.le),
      integral_bathtub_J1 hrPair_pos hrPair_lt_R0.le] at hbt
  -- 5. Simplify algebraic coefficients of `1, √3, √2` and invoke `e7Dual_numeric_lb`
  have hH_sq : H ^ 2 = (3 / 4 : ℝ) := by
    dsimp [H]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hrP_sq : rPair ^ 2 = (9 / 8 : ℝ) := by
    dsimp [rPair]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hexpr_eq :
      (-2 / 63 : ℝ) * R0 ^ 9 -
        56 * ((-1 / 63 : ℝ) * R0 ^ 9 +
          H * ((5 / 128 : ℝ) * R0 ^ 8 - (5 / 96 : ℝ) * R0 ^ 6 * H ^ 2 +
               (3 / 64 : ℝ) * R0 ^ 4 * H ^ 4 - (5 / 224 : ℝ) * R0 ^ 2 * H ^ 6 +
               (5 / 1152 : ℝ) * H ^ 8)) +
        756 * ((-1 / 63 : ℝ) * R0 ^ 9 +
          rPair * ((5 / 128 : ℝ) * R0 ^ 8 - (5 / 96 : ℝ) * R0 ^ 6 * rPair ^ 2 +
                   (3 / 64 : ℝ) * R0 ^ 4 * rPair ^ 4 - (5 / 224 : ℝ) * R0 ^ 2 * rPair ^ 6 +
                   (5 / 1152 : ℝ) * rPair ^ 8)) =
      (-107284105804783105989829103481 / 3500000000000000000000000000 : ℝ) +
      (-9006858226236337003023687 / 6400000000000000000000000 : ℝ) * Real.sqrt 3 +
      (597552111834714332331418647 / 25600000000000000000000000 : ℝ) * Real.sqrt 2 := by
    have hH4 : H ^ 4 = (3 / 4 : ℝ) ^ 2 := by calc H ^ 4 = (H ^ 2) ^ 2 := by ring
      _ = (3 / 4 : ℝ) ^ 2 := by rw [hH_sq]
    have hH6 : H ^ 6 = (3 / 4 : ℝ) ^ 3 := by calc H ^ 6 = (H ^ 2) ^ 3 := by ring
      _ = (3 / 4 : ℝ) ^ 3 := by rw [hH_sq]
    have hH8 : H ^ 8 = (3 / 4 : ℝ) ^ 4 := by calc H ^ 8 = (H ^ 2) ^ 4 := by ring
      _ = (3 / 4 : ℝ) ^ 4 := by rw [hH_sq]
    have hP4 : rPair ^ 4 = (9 / 8 : ℝ) ^ 2 := by calc rPair ^ 4 = (rPair ^ 2) ^ 2 := by ring
      _ = (9 / 8 : ℝ) ^ 2 := by rw [hrP_sq]
    have hP6 : rPair ^ 6 = (9 / 8 : ℝ) ^ 3 := by calc rPair ^ 6 = (rPair ^ 2) ^ 3 := by ring
      _ = (9 / 8 : ℝ) ^ 3 := by rw [hrP_sq]
    have hP8 : rPair ^ 8 = (9 / 8 : ℝ) ^ 4 := by calc rPair ^ 8 = (rPair ^ 2) ^ 4 := by ring
      _ = (9 / 8 : ℝ) ^ 4 := by rw [hrP_sq]
    rw [hH_sq, hH4, hH6, hH8, hrP_sq, hP4, hP6, hP8]
    dsimp [R0, H, rPair]
    ring
  rw [hexpr_eq] at hbt
  have hG_eq : G b = secondMoment b / (56 * (8 : ℝ) ^ (2 / (7 : ℝ))) := by
    rw [G_eq_of_formula1 (formula1 b), hcov]
    push_cast; ring
  rw [hG_eq]
  exact e7Dual_numeric_lb hbt

-- ============================================================================
-- Small Measure/Continuity Helpers for Part II
-- ============================================================================

private lemma setIntegral_union_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} {f : α → ℝ} (hnull : μ (s ∩ t) = 0) (ht : MeasurableSet t)
    (h1 : IntegrableOn f s μ) (h2 : IntegrableOn f t μ) :
    ∫ x in s ∪ t, f x ∂μ = (∫ x in s, f x ∂μ) + ∫ x in t, f x ∂μ := by
  have hunion : s ∪ t = (s \ t) ∪ t := (Set.sdiff_union_self).symm
  have hae : (s \ t : Set α) =ᵐ[μ] s := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · have hempty : (s \ t) \ s = ∅ := Set.sdiff_eq_empty.mpr Set.sdiff_subset
      rw [hempty, measure_empty]
    · have hsub : s \ (s \ t) ⊆ s ∩ t := fun x hx => ⟨hx.1, by_contra fun hnt => hx.2 ⟨hx.1, hnt⟩⟩
      exact measure_mono_null hsub hnull
  rw [hunion, setIntegral_union disjoint_sdiff_self_left ht (h1.mono_set Set.sdiff_subset) h2,
      Measure.restrict_congr_set hae]

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a t)
    have h2 : Continuous (fun x => ∑ i ∈ t, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

private lemma continuous_finset_prod' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a t)
    have h2 : Continuous (fun x => ∏ i ∈ t, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.prod_insert ha]
    exact h1.mul h2

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have h2 : Integrable (fun x => ∑ i ∈ t, f i x) μ :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have h2 : Integrable (fun x => ∑ i ∈ t, f i x) μ :=
      integrable_finset_sum' t fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma e7_sum_ofLp {ι : Type*} (s : Finset ι) (u : ι → E 7) (i : Fin 7) :
    (∑ k ∈ s, u k).ofLp i = ∑ k ∈ s, (u k).ofLp i := by
  simp [Finset.sum_apply]

-- ============================================================================
-- Part II.1: Exact D_7 Lattice, D_7^+ Non-Lattice Packing, & Volume = 1
-- ============================================================================

/-- Lower-triangular row generator matrix for the `D_7` root lattice (`det = 2`):
    row `0` is `(2, 0, ..., 0)` and row `k` (`k ≥ 1`) is `e_0 + e_k`. -/
def d7Mat : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then (2 : ℝ)
    else if j = 0 ∨ j = i then (1 : ℝ)
    else 0

private lemma d7Mat_isLowerTriangular : d7Mat.IsLowerTriangular := by
  intro i j hij
  have hlt : i < j := OrderDual.toDual_lt_toDual.mp hij
  have hj0 : j ≠ 0 := by intro h; subst h; exact absurd hlt (Fin.not_lt_zero i)
  have hji : j ≠ i := ne_of_gt hlt
  simp [d7Mat, hj0, hji]

lemma d7Mat_det : d7Mat.det = 2 := by
  rw [Matrix.det_of_isLowerTriangular d7Mat d7Mat_isLowerTriangular]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, d7Mat, Matrix.of_apply]
  norm_num

/-- Explicit basis of the `D_7` lattice in `E 7`. -/
def d7Basis : Module.Basis (Fin 7) ℝ (E 7) :=
  let hu : IsUnit d7Matᵀ.det := by
    rw [Matrix.det_transpose, d7Mat_det]; norm_num
  (Pi.basisFun ℝ (Fin 7)).map
    ((LinearEquiv.ofBijective (Matrix.toLin' d7Matᵀ)
      (Function.bijective_iff_has_inverse.mpr
        ⟨Matrix.toLin' d7Matᵀ⁻¹,
         fun x => by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu],
         fun x => by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu]⟩)).trans
      (WithLp.linearEquiv 2 ℝ (Fin 7 → ℝ)).symm)

private lemma d7Basis_apply (i j : Fin 7) : d7Basis i j = d7Mat i j := by
  simp only [d7Basis, Module.Basis.map_apply, LinearEquiv.trans_apply, Pi.basisFun_apply,
    LinearEquiv.ofBijective_apply, Matrix.toLin'_apply, WithLp.linearEquiv_symm_apply]
  change (Matrix.mulVec d7Matᵀ (Pi.single i 1)) j = d7Mat i j
  simp [Matrix.mulVec_single]

lemma gram_d7Basis : gram d7Basis = d7Mat * d7Matᵀ := by
  ext i j
  simp only [gram, Matrix.of_apply, PiLp.inner_apply, d7Basis_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma covol_d7Basis : covol d7Basis = 2 := by
  have hsq : covol d7Basis ^ 2 = 4 := by
    rw [covol_sq_eq_det_gram d7Basis, gram_d7Basis, Matrix.det_mul, Matrix.det_transpose, d7Mat_det]
    norm_num
  have hpos := covol_pos d7Basis
  nlinarith

/-- Exact integer-even-sum characterization of `lattice d7Basis`. -/
lemma mem_lattice_d7Basis_iff (x : E 7) :
    x ∈ lattice d7Basis ↔ ∃ z : Fin 7 → ℤ, (∀ i : Fin 7, x i = (z i : ℝ)) ∧ Even (∑ i : Fin 7, z i) := by
  constructor
  · intro hx
    let S : Submodule ℤ (E 7) :=
      { carrier := {y | ∃ z : Fin 7 → ℤ, (∀ i, y i = (z i : ℝ)) ∧ Even (∑ i, z i)}
        zero_mem' := ⟨0, fun _ => by simp, by simp⟩
        add_mem' := by
          rintro a b ⟨za, hza, hea⟩ ⟨zb, hzb, heb⟩
          refine ⟨za + zb, fun i => by simp [hza i, hzb i], ?_⟩
          simp only [Pi.add_apply, Finset.sum_add_distrib]
          exact hea.add heb
        smul_mem' := by
          rintro c a ⟨za, hza, hea⟩
          refine ⟨fun i => c * za i, fun i => by simp [hza i], ?_⟩
          rw [← Finset.mul_sum]
          exact hea.mul_left c }
    have hsub : lattice d7Basis ≤ S := by
      rw [lattice, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      by_cases hk : k = 0
      · subst hk
        refine ⟨fun i => if i = 0 then 2 else 0, fun i => ?_, ?_⟩
        · by_cases hi : i = 0 <;> simp [d7Basis_apply, d7Mat, hi]
        · simp
      · refine ⟨fun i => if i = 0 ∨ i = k then 1 else 0, fun i => ?_, ?_⟩
        · by_cases hi0 : i = 0
          · subst hi0; simp [d7Basis_apply, d7Mat, hk]
          · by_cases hik : i = k
            · subst hik; simp [d7Basis_apply, d7Mat, hk]
            · simp [d7Basis_apply, d7Mat, hk, hi0, hik]
        · have hcard : (∑ i : Fin 7, if i = 0 ∨ i = k then (1 : ℤ) else 0) = 2 := by
            have : (fun i : Fin 7 => if i = 0 ∨ i = k then (1 : ℤ) else 0) =
                fun i => (if i = 0 then 1 else 0) + (if i = k then 1 else 0) := by
              ext i
              by_cases hi0 : i = 0
              · subst hi0; simp [Ne.symm hk]
              · by_cases hik : i = k <;> simp [hi0, hik, hk]
            rw [this, Finset.sum_add_distrib]
            simp
          rw [hcard]; exact ⟨1, by ring⟩
    exact hsub hx
  · rintro ⟨z, hz, ⟨m, hm⟩⟩
    let c : Fin 7 → ℤ := fun k =>
      if k = 0 then m - ∑ j ∈ Finset.univ.erase (0 : Fin 7), z j else z k
    have hlin : (∑ k : Fin 7, c k • d7Basis k) = x := by
      ext i
      have hcoord : (∑ k : Fin 7, c k • d7Basis k).ofLp i = ∑ k : Fin 7, (c k : ℝ) * d7Mat k i := by
        rw [e7_sum_ofLp]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsmul : (c k • d7Basis k).ofLp i = (c k : ℝ) * (d7Basis k).ofLp i := by
          simp [zsmul_eq_mul]
        rw [hsmul, d7Basis_apply]
      rw [hcoord, hz i]
      by_cases hi0 : i = 0
      · subst hi0
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 7))]
        have h0 : d7Mat 0 0 = 2 := by simp [d7Mat]
        have hk1 : ∀ k ∈ Finset.univ.erase (0 : Fin 7), d7Mat k 0 = 1 := by
          intro k hk
          have hne : k ≠ 0 := (Finset.mem_erase.mp hk).1
          simp [d7Mat, hne]
        rw [h0, Finset.sum_congr rfl (fun k hk => by rw [hk1 k hk, mul_one])]
        have hc0 : c 0 = m - ∑ j ∈ Finset.univ.erase (0 : Fin 7), z j := by simp [c]
        have hck : ∀ k ∈ Finset.univ.erase (0 : Fin 7), c k = z k := by
          intro k hk; simp [c, (Finset.mem_erase.mp hk).1]
        have hsum_ck : ∑ k ∈ Finset.univ.erase (0 : Fin 7), (c k : ℝ) =
            ∑ k ∈ Finset.univ.erase (0 : Fin 7), (z k : ℝ) :=
          Finset.sum_congr rfl fun k hk => by rw [hck k hk]
        rw [hc0, hsum_ck]
        have hsum_z : z 0 + ∑ j ∈ Finset.univ.erase (0 : Fin 7), z j = m + m := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 7))]; exact hm
        have hsum_cast : (z 0 : ℝ) + ∑ j ∈ Finset.univ.erase (0 : Fin 7), (z j : ℝ) = (m : ℝ) + (m : ℝ) := by
          exact_mod_cast hsum_z
        push_cast
        linarith
      · rw [Finset.sum_eq_single i]
        · have hmi : d7Mat i i = 1 := by simp [d7Mat, hi0]
          simp [c, hi0, hmi]
        · intro k _ hki
          have hmki : d7Mat k i = 0 := by simp [d7Mat, hi0, Ne.symm hki]
          simp [hmki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [← hlin]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- The non-lattice half-integer coset shift `h = (1/2, ..., 1/2) ∈ E 7` of `D_7^+`. -/
def d7Half : E 7 := WithLp.toLp 2 (fun _ : Fin 7 => (1 / 2 : ℝ))

/-- The 7D periodic non-lattice packing `D_7^+ = D_7 ∪ (D_7 + (1/2, ..., 1/2))`. -/
def d7PlusSet : Set (E 7) :=
  {p : E 7 | p ∈ lattice d7Basis ∨ p - d7Half ∈ lattice d7Basis}

/-- Voronoi cell of the origin in `D_7^+`. -/
def voronoiD7Plus : Set (E 7) :=
  {x : E 7 | ∀ p ∈ d7PlusSet, ‖x‖ ≤ ‖x - p‖}

/-- Normalized second moment `G(D_7^+)` (unit average covolume `2 / 2 = 1`, `n = 7`). -/
def G_d7Plus : ℝ := (∫ x in voronoiD7Plus, ‖x‖ ^ 2) / 7

/-- Periodic fundamental-domain `Metric.infDist` normalized second moment of `D_7^+`
    over `ZSpan.fundamentalDomain d7Basis` (`m = 2` cosets per `D_7` cell, average cell volume
    `covol d7Basis / 2 = 1`), matching the `Defs.G` lattice NSM convention. -/
def G_d7Plus_periodic : ℝ :=
  (∫ x in ZSpan.fundamentalDomain d7Basis, Metric.infDist x d7PlusSet ^ 2) /
    (7 * covol d7Basis * (covol d7Basis / 2) ^ (2 / (7 : ℝ)))

/-- Isometric involution `τ(x) = d7Half - x` exchanging the two cosets of `D_7^+`. -/
private def d7Tau (x : E 7) : E 7 := d7Half - x

private lemma d7Tau_invol (x : E 7) : d7Tau (d7Tau x) = x := by
  simp [d7Tau]

private lemma d7Tau_mem_d7PlusSet {p : E 7} (hp : p ∈ d7PlusSet) : d7Tau p ∈ d7PlusSet := by
  rcases hp with hL | hH
  · right
    have heq : d7Tau p - d7Half = -p := by simp [d7Tau]
    rw [heq]
    exact (lattice d7Basis).neg_mem hL
  · left
    have heq : d7Tau p = -(p - d7Half) := by simp [d7Tau]
    rw [heq]
    exact (lattice d7Basis).neg_mem hH

private lemma d7PlusSet_add_lattice {z p : E 7} (hz : z ∈ lattice d7Basis) (hp : p ∈ d7PlusSet) :
    z + p ∈ d7PlusSet := by
  rcases hp with hL | hH
  · left; exact (lattice d7Basis).add_mem hz hL
  · right
    have heq : z + p - d7Half = z + (p - d7Half) := by abel
    rw [heq]; exact (lattice d7Basis).add_mem hz hH

private lemma d7Half_not_mem_lattice : d7Half ∉ lattice d7Basis := by
  intro h
  rw [mem_lattice_d7Basis_iff] at h
  obtain ⟨z, hz, _⟩ := h
  have h0 : ((z 0 : ℤ) : ℝ) = (1 / 2 : ℝ) := by
    have := hz 0; simpa [d7Half] using this.symm
  have h2 : (2 : ℝ) * (z 0 : ℝ) = 1 := by linarith
  have h2z : (2 : ℤ) * z 0 = 1 := by exact_mod_cast h2
  omega

/-- `D_7^+` is strictly a periodic *non-lattice* packing (it is not an additive subgroup of `ℝ^7`
    since `d7Half ∈ d7PlusSet` while `d7Half + d7Half = (1, 1, 1, 1, 1, 1, 1) ∉ d7PlusSet`). -/
theorem d7PlusSet_not_lattice :
    ¬ ∃ b : Module.Basis (Fin 7) ℝ (E 7), (lattice b : Set (E 7)) = d7PlusSet := by
  rintro ⟨b, hb⟩
  have hmem : d7Half ∈ d7PlusSet := Or.inr (by simp [(lattice d7Basis).zero_mem])
  have hmemL : d7Half ∈ lattice b := by
    change d7Half ∈ (lattice b : Set (E 7))
    rw [hb]; exact hmem
  have h2L : d7Half + d7Half ∈ (lattice b : Set (E 7)) := (lattice b).add_mem hmemL hmemL
  rw [hb] at h2L
  rcases h2L with hD7 | hShift
  · rw [mem_lattice_d7Basis_iff] at hD7
    obtain ⟨z, hz, ⟨m, hm⟩⟩ := hD7
    have hzi : ∀ i : Fin 7, z i = 1 := fun i => by
      have h1 : ((z i : ℤ) : ℝ) = (1 : ℝ) := by
        have := hz i
        simp only [PiLp.add_apply, d7Half] at this
        linarith
      exact_mod_cast h1
    have hsum : ∑ i : Fin 7, z i = 7 := by
      simp [hzi]
    omega
  · rw [mem_lattice_d7Basis_iff] at hShift
    obtain ⟨z, hz, _⟩ := hShift
    have h0 : ((z 0 : ℤ) : ℝ) = (1 / 2 : ℝ) := by
      have := hz 0
      simp only [PiLp.sub_apply, PiLp.add_apply, d7Half] at this
      linarith
    have h2 : (2 : ℝ) * (z 0 : ℝ) = 1 := by linarith
    have h2z : (2 : ℤ) * z 0 = 1 := by exact_mod_cast h2
    omega

private lemma isClosed_d7PlusSet : IsClosed d7PlusSet := by
  have heq : d7PlusSet = (lattice d7Basis : Set (E 7)) ∪
      ((fun x : E 7 => x - d7Half) ⁻¹' (lattice d7Basis : Set (E 7))) := rfl
  rw [heq]
  exact (isClosed_lattice d7Basis).union
    ((isClosed_lattice d7Basis).preimage (continuous_id.sub continuous_const))

private lemma isClosed_voronoiD7Plus : IsClosed voronoiD7Plus := by
  have heq : voronoiD7Plus = ⋂ p ∈ d7PlusSet, {x : E 7 | ‖x‖ ≤ ‖x - p‖} := by
    ext x; simp [voronoiD7Plus]
  rw [heq]
  exact isClosed_biInter fun p _ =>
    isClosed_le continuous_norm (continuous_id.sub continuous_const).norm

private lemma measurableSet_voronoiD7Plus : MeasurableSet voronoiD7Plus :=
  isClosed_voronoiD7Plus.measurableSet

private lemma mem_d7Tau_image_voronoiD7Plus {y : E 7} :
    y ∈ d7Tau '' voronoiD7Plus ↔ ∀ q ∈ d7PlusSet, ‖y - d7Half‖ ≤ ‖y - q‖ := by
  constructor
  · rintro ⟨x, hx, rfl⟩ q hq
    have h1 := hx (d7Tau q) (d7Tau_mem_d7PlusSet hq)
    have hL : ‖d7Tau x - d7Half‖ = ‖x‖ := by
      have : d7Tau x - d7Half = -x := by simp [d7Tau]
      rw [this, norm_neg]
    have hR : ‖d7Tau x - q‖ = ‖x - d7Tau q‖ := by
      have : d7Tau x - q = -(x - d7Tau q) := by simp [d7Tau]; abel
      rw [this, norm_neg]
    rw [hL, hR]; exact h1
  · intro hy
    refine ⟨d7Tau y, ?_, d7Tau_invol y⟩
    intro p hp
    have h1 := hy (d7Tau p) (d7Tau_mem_d7PlusSet hp)
    have hL : ‖d7Tau y‖ = ‖y - d7Half‖ := by
      have : d7Tau y = -(y - d7Half) := by simp [d7Tau]
      rw [this, norm_neg]
    have hR : ‖d7Tau y - p‖ = ‖y - d7Tau p‖ := by
      have : d7Tau y - p = -(y - d7Tau p) := by simp [d7Tau]; abel
      rw [this, norm_neg]
    rw [hL, hR]; exact h1

private lemma measurePreserving_d7Tau : MeasurePreserving d7Tau volume volume := by
  have heq : d7Tau = (fun y : E 7 => d7Half + y) ∘ (fun x : E 7 => -x) := by
    ext x; simp [d7Tau, sub_eq_add_neg]
  rw [heq]
  exact (measurePreserving_add_left volume d7Half).comp (Measure.measurePreserving_neg volume)

private lemma volume_eq_dist_hyperplane {a b : E 7} (hab : a ≠ b) :
    volume {x : E 7 | ‖x - a‖ = ‖x - b‖} = 0 := by
  have hz : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine measure_mono_null ?_ (volume_hyperplane hz ((‖b‖ ^ 2 - ‖a‖ ^ 2) / 2))
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  have hsq : ‖x - a‖ ^ 2 = ‖x - b‖ ^ 2 := by rw [hx]
  rw [norm_sub_sq_real, norm_sub_sq_real] at hsq
  rw [inner_sub_right]
  linarith

private lemma isAddFundamentalDomain_d7PlusUnion :
    IsAddFundamentalDomain (lattice d7Basis) (voronoiD7Plus ∪ d7Tau '' voronoiD7Plus) volume where
  nullMeasurableSet := by
    have hcl : IsClosed (d7Tau '' voronoiD7Plus) := by
      have heq : d7Tau '' voronoiD7Plus = d7Tau ⁻¹' voronoiD7Plus := by
        ext y; constructor
        · rintro ⟨x, hx, rfl⟩; simp [d7Tau_invol, hx]
        · intro hy; exact ⟨d7Tau y, hy, d7Tau_invol y⟩
      rw [heq]
      exact isClosed_voronoiD7Plus.preimage (continuous_const.sub continuous_id)
    exact (isClosed_voronoiD7Plus.union hcl).measurableSet.nullMeasurableSet
  ae_covers := Filter.Eventually.of_forall fun x => by
    have h0 : (0 : E 7) ∈ d7PlusSet := Or.inl (lattice d7Basis).zero_mem
    obtain ⟨p, hp, hd⟩ := isClosed_d7PlusSet.exists_infDist_eq_dist ⟨0, h0⟩ x
    have hmin : ∀ q ∈ d7PlusSet, ‖x - p‖ ≤ ‖x - q‖ := fun q hq => by
      rw [← dist_eq_norm, ← dist_eq_norm, ← hd]
      exact Metric.infDist_le_dist_of_mem hq
    rcases hp with hL | hH
    · refine ⟨⟨-p, (lattice d7Basis).neg_mem hL⟩, Or.inl ?_⟩
      rw [Submodule.vadd_def, vadd_eq_add, neg_add_eq_sub]
      intro q hq
      have h1 := hmin (p + q) (d7PlusSet_add_lattice hL hq)
      have heq : x - (p + q) = x - p - q := by abel
      rwa [heq] at h1
    · set z : E 7 := p - d7Half
      refine ⟨⟨-z, (lattice d7Basis).neg_mem hH⟩, Or.inr ?_⟩
      rw [Submodule.vadd_def, vadd_eq_add, neg_add_eq_sub, mem_d7Tau_image_voronoiD7Plus]
      intro q hq
      have h1 := hmin (z + q) (d7PlusSet_add_lattice hH hq)
      have heq1 : x - p = x - z - d7Half := by simp [z]; abel
      have heq2 : x - (z + q) = x - z - q := by abel
      rwa [heq1, heq2] at h1
  aedisjoint := by
    intro g g' hgg'
    let V0 := voronoiD7Plus
    let V1 := d7Tau '' voronoiD7Plus
    have hsub : (g +ᵥ (V0 ∪ V1)) ∩ (g' +ᵥ (V0 ∪ V1)) ⊆
        {x : E 7 | ‖x - (g : E 7)‖ = ‖x - (g' : E 7)‖} ∪
        {x : E 7 | ‖x - ((g : E 7) + d7Half)‖ = ‖x - ((g' : E 7) + d7Half)‖} ∪
        {x : E 7 | ‖x - (g : E 7)‖ = ‖x - ((g' : E 7) + d7Half)‖} ∪
        {x : E 7 | ‖x - ((g : E 7) + d7Half)‖ = ‖x - (g' : E 7)‖} := by
      rintro x ⟨hx, hx'⟩
      simp only [Set.mem_vadd_set, Submodule.vadd_def, vadd_eq_add] at hx hx'
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨u', hu', hu'e⟩ := hx'
      have hx0 : ∀ a : E 7, a ∈ V0 → ∀ q ∈ d7PlusSet, ‖a‖ ≤ ‖a - q‖ := fun _ ha => ha
      have hx1 : ∀ a : E 7, a ∈ V1 → ∀ q ∈ d7PlusSet, ‖a - d7Half‖ ≤ ‖a - q‖ :=
        fun _ ha => mem_d7Tau_image_voronoiD7Plus.mp ha
      have hu'_eq : (g : E 7) + u - (g' : E 7) = u' := by
        rw [← hu'e]; abel
      rcases hu with hu0 | hu1 <;> rcases hu' with hu'0 | hu'1
      · left; left; left
        simp only [Set.mem_ofPred_eq]
        have h1 : ‖u‖ ≤ ‖u - ((g' : E 7) - g)‖ :=
          hx0 u hu0 _ (Or.inl ((lattice d7Basis).sub_mem g'.2 g.2))
        have h2 : ‖u'‖ ≤ ‖u' - ((g : E 7) - g')‖ :=
          hx0 u' hu'0 _ (Or.inl ((lattice d7Basis).sub_mem g.2 g'.2))
        have e1 : (g : E 7) + u - g = u := by abel
        have e2 : (g : E 7) + u - g' = u' := hu'_eq
        have e3 : u - ((g' : E 7) - g) = u' := by rw [← hu'_eq]; abel
        have e4 : u' - ((g : E 7) - g') = u := by rw [← hu'_eq]; abel
        rw [e1, e2]; rw [e3] at h1; rw [e4] at h2
        exact le_antisymm h1 h2
      · left; right
        simp only [Set.mem_ofPred_eq]
        have hmem1 : ((g' : E 7) - g) + d7Half ∈ d7PlusSet := by
          right; have : ((g' : E 7) - g) + d7Half - d7Half = (g' : E 7) - g := by abel
          rw [this]; exact (lattice d7Basis).sub_mem g'.2 g.2
        have h1 : ‖u‖ ≤ ‖u - (((g' : E 7) - g) + d7Half)‖ := hx0 u hu0 _ hmem1
        have h2 : ‖u' - d7Half‖ ≤ ‖u' - ((g : E 7) - g')‖ :=
          hx1 u' hu'1 _ (Or.inl ((lattice d7Basis).sub_mem g.2 g'.2))
        have e1 : (g : E 7) + u - g = u := by abel
        have e2 : (g : E 7) + u - ((g' : E 7) + d7Half) = u' - d7Half := by rw [← hu'_eq]; abel
        have e3 : u - (((g' : E 7) - g) + d7Half) = u' - d7Half := by rw [← hu'_eq]; abel
        have e4 : u' - ((g : E 7) - g') = u := by rw [← hu'_eq]; abel
        rw [e1, e2]; rw [e3] at h1; rw [e4] at h2
        exact le_antisymm h1 h2
      · right
        simp only [Set.mem_ofPred_eq]
        have h1 : ‖u - d7Half‖ ≤ ‖u - ((g' : E 7) - g)‖ :=
          hx1 u hu1 _ (Or.inl ((lattice d7Basis).sub_mem g'.2 g.2))
        have hmem2 : ((g : E 7) - g') + d7Half ∈ d7PlusSet := by
          right; have : ((g : E 7) - g') + d7Half - d7Half = (g : E 7) - g' := by abel
          rw [this]; exact (lattice d7Basis).sub_mem g.2 g'.2
        have h2 : ‖u'‖ ≤ ‖u' - (((g : E 7) - g') + d7Half)‖ := hx0 u' hu'0 _ hmem2
        have e1 : (g : E 7) + u - ((g : E 7) + d7Half) = u - d7Half := by abel
        have e2 : (g : E 7) + u - g' = u' := hu'_eq
        have e3 : u - ((g' : E 7) - g) = u' := by rw [← hu'_eq]; abel
        have e4 : u' - (((g : E 7) - g') + d7Half) = u - d7Half := by rw [← hu'_eq]; abel
        rw [e1, e2]; rw [e3] at h1; rw [e4] at h2
        exact le_antisymm h1 h2
      · left; left; right
        simp only [Set.mem_ofPred_eq]
        have hmem1 : ((g' : E 7) - g) + d7Half ∈ d7PlusSet := by
          right; have : ((g' : E 7) - g) + d7Half - d7Half = (g' : E 7) - g := by abel
          rw [this]; exact (lattice d7Basis).sub_mem g'.2 g.2
        have hmem2 : ((g : E 7) - g') + d7Half ∈ d7PlusSet := by
          right; have : ((g : E 7) - g') + d7Half - d7Half = (g : E 7) - g' := by abel
          rw [this]; exact (lattice d7Basis).sub_mem g.2 g'.2
        have h1 : ‖u - d7Half‖ ≤ ‖u - (((g' : E 7) - g) + d7Half)‖ := hx1 u hu1 _ hmem1
        have h2 : ‖u' - d7Half‖ ≤ ‖u' - (((g : E 7) - g') + d7Half)‖ := hx1 u' hu'1 _ hmem2
        have e1 : (g : E 7) + u - ((g : E 7) + d7Half) = u - d7Half := by abel
        have e2 : (g : E 7) + u - ((g' : E 7) + d7Half) = u' - d7Half := by rw [← hu'_eq]; abel
        have e3 : u - (((g' : E 7) - g) + d7Half) = u' - d7Half := by rw [← hu'_eq]; abel
        have e4 : u' - (((g : E 7) - g') + d7Half) = u - d7Half := by rw [← hu'_eq]; abel
        rw [e1, e2]; rw [e3] at h1; rw [e4] at h2
        exact le_antisymm h1 h2
    have hne1 : (g : E 7) ≠ (g' : E 7) := fun h => hgg' (Subtype.ext h)
    have hne2 : (g : E 7) + d7Half ≠ (g' : E 7) + d7Half := fun h => hne1 (add_right_cancel h)
    have hne3 : (g : E 7) ≠ (g' : E 7) + d7Half := by
      intro h
      have hmem : d7Half ∈ lattice d7Basis := by
        have heq : d7Half = (g : E 7) - g' := by rw [h]; abel
        rw [heq]; exact (lattice d7Basis).sub_mem g.2 g'.2
      exact d7Half_not_mem_lattice hmem
    have hne4 : (g : E 7) + d7Half ≠ (g' : E 7) := by
      intro h
      have hmem : d7Half ∈ lattice d7Basis := by
        have heq : d7Half = (g' : E 7) - g := by rw [← h]; abel
        rw [heq]; exact (lattice d7Basis).sub_mem g'.2 g.2
      exact d7Half_not_mem_lattice hmem
    refine measure_mono_null hsub ?_
    refine measure_union_null (measure_union_null (measure_union_null ?_ ?_) ?_) ?_
    · exact volume_eq_dist_hyperplane hne1
    · exact volume_eq_dist_hyperplane hne2
    · exact volume_eq_dist_hyperplane hne3
    · exact volume_eq_dist_hyperplane hne4

/-- Exact Voronoi cell volume of `D_7^+`: `vol(V(D_7^+)) = 1`. -/
theorem d7Plus_exact_volume : (volume voronoiD7Plus).toReal = 1 := by
  have : VAddInvariantMeasure (lattice d7Basis) (E 7) volume :=
    ⟨fun c s _ => by
      have : (fun x : E 7 => c +ᵥ x) = fun x => (c : E 7) + x := by
        ext x; rw [Submodule.vadd_def, vadd_eq_add]
      rw [this]; exact measure_preimage_add _ _ _⟩
  have : Countable (lattice d7Basis) := by
    refine Function.Injective.countable
      (f := fun x : lattice d7Basis => (fun i : Fin 7 => Int.floor (x.1 i))) ?_
    intro a b hab
    apply Subtype.ext
    ext i
    obtain ⟨za, hza, _⟩ := (mem_lattice_d7Basis_iff a.1).mp a.2
    obtain ⟨zb, hzb, _⟩ := (mem_lattice_d7Basis_iff b.1).mp b.2
    have h1 := congrFun hab i
    simp only [hza, hzb, Int.floor_intCast] at h1
    rw [hza, hzb, h1]
  have hfd_eq : volume (voronoiD7Plus ∪ d7Tau '' voronoiD7Plus) =
      volume (ZSpan.fundamentalDomain d7Basis) :=
    isAddFundamentalDomain_d7PlusUnion.measure_eq
      (ZSpan.isAddFundamentalDomain d7Basis volume : IsAddFundamentalDomain (lattice d7Basis) _ _)
  have hvol_tau : volume (d7Tau '' voronoiD7Plus) = volume voronoiD7Plus := by
    have heq : d7Tau '' voronoiD7Plus = d7Tau ⁻¹' voronoiD7Plus := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; simp [d7Tau_invol, hx]
      · intro hy; exact ⟨d7Tau y, hy, d7Tau_invol y⟩
    rw [heq]
    exact measurePreserving_d7Tau.measure_preimage measurableSet_voronoiD7Plus.nullMeasurableSet
  have hinter_zero : volume (voronoiD7Plus ∩ d7Tau '' voronoiD7Plus) = 0 := by
    have hne : (0 : E 7) ≠ d7Half := fun h => by
      have h0 := congrArg (fun v : E 7 => v 0) h
      simp [d7Half] at h0
    refine measure_mono_null ?_ (volume_eq_dist_hyperplane hne)
    rintro x ⟨hx0, hx1⟩
    simp only [Set.mem_ofPred_eq, sub_zero]
    have h1 := hx0 d7Half (Or.inr (by simp [(lattice d7Basis).zero_mem]))
    have h2 := mem_d7Tau_image_voronoiD7Plus.mp hx1 0 (Or.inl (lattice d7Basis).zero_mem)
    rw [sub_zero] at h2
    exact le_antisymm h1 h2
  have hmeas_tau : MeasurableSet (d7Tau '' voronoiD7Plus) := by
    have heq : d7Tau '' voronoiD7Plus = d7Tau ⁻¹' voronoiD7Plus := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; simp [d7Tau_invol, hx]
      · intro hy; exact ⟨d7Tau y, hy, d7Tau_invol y⟩
    rw [heq]
    exact measurableSet_voronoiD7Plus.preimage (continuous_const.sub continuous_id).measurable
  have hunion_vol : volume (voronoiD7Plus ∪ d7Tau '' voronoiD7Plus) =
      volume voronoiD7Plus + volume (d7Tau '' voronoiD7Plus) := by
    have h := measure_union_add_inter (μ := volume) voronoiD7Plus hmeas_tau
    rw [hinter_zero, add_zero] at h
    exact h
  have hlt_top : volume (ZSpan.fundamentalDomain d7Basis) ≠ ⊤ :=
    (Bornology.IsBounded.measure_lt_top (ZSpan.fundamentalDomain_isBounded d7Basis)).ne
  have hv_lt_top : volume voronoiD7Plus ≠ ⊤ := by
    intro htop
    rw [hunion_vol, hvol_tau, htop] at hfd_eq
    exact hlt_top (by simpa using hfd_eq.symm)
  have hreal : (volume voronoiD7Plus).toReal + (volume voronoiD7Plus).toReal = covol d7Basis := by
    rw [covol, ← hfd_eq, hunion_vol, hvol_tau, ENNReal.toReal_add hv_lt_top hv_lt_top]
  rw [covol_d7Basis] at hreal
  linarith

-- ============================================================================
-- Part II.2: Minimal-Facet Polytope & Exact 322,560-Fold Symmetry Decomposition
-- ============================================================================

/-- Minimal-facet outer polytope of `V(D_7^+)` defined by the `84` `D_7` norm-2 vectors
    `±e_i ± e_j` (`|x_i| + |x_j| ≤ 1`) and the `64` even-sign half-integer vectors
    `(±1/2, ..., ±1/2)` (`∑ ±x_i ≤ 7/4`). -/
def d7PlusPoly : Set (E 7) :=
  {x : E 7 |
    (∀ i j : Fin 7, i ≠ j → |x i| + |x j| ≤ 1) ∧
    (∀ s : Fin 7 → Bool, Even (Finset.univ.filter (fun i => s i = true)).card →
      (∑ i : Fin 7, if s i then -x i else x i) ≤ (7 / 4 : ℝ))}

lemma voronoiD7Plus_subset_poly : voronoiD7Plus ⊆ d7PlusPoly := by
  intro x hx
  refine ⟨?_, ?_⟩
  · intro i j hij
    -- Choose signs matching `x i` and `x j`
    let si : ℤ := if 0 ≤ x i then 1 else -1
    let sj : ℤ := if 0 ≤ x j then 1 else -1
    let z : Fin 7 → ℤ := fun k => if k = i then si else if k = j then sj else 0
    let p : E 7 := WithLp.toLp 2 (fun k => (z k : ℝ))
    have hp_mem : p ∈ d7PlusSet := by
      left
      rw [mem_lattice_d7Basis_iff]
      refine ⟨z, fun k => rfl, ?_⟩
      have hsum : ∑ k : Fin 7, z k = si + sj := by
        have hsplit : z = (fun k => if k = i then si else 0) + (fun k => if k = j then sj else 0) := by
          ext k
          by_cases hki : k = i
          · subst hki; simp [z, hij]
          · by_cases hkj : k = j <;> simp [z, hki, hkj, Ne.symm hij]
        rw [hsplit]
        simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum]
      dsimp [si, sj]
      split_ifs <;> decide
    have hle := hx p hp_mem
    have hsq : ‖x‖ ^ 2 ≤ ‖x - p‖ ^ 2 := by gcongr
    rw [norm_sub_sq_real] at hsq
    have hp_sq : ‖p‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ k : Fin 7, ‖p k‖ ^ 2 = if k = i ∨ k = j then (1 : ℝ) else 0 := by
        intro k
        by_cases hki : k = i
        · subst hki
          simp only [p, z, ↓reduceIte, true_or]
          dsimp [si]; split_ifs <;> norm_num
        · by_cases hkj : k = j
          · subst hkj
            simp only [p, z, hki, ↓reduceIte, or_true]
            dsimp [sj]; split_ifs <;> norm_num
          · simp [p, z, hki, hkj]
      simp_rw [hterm]
      have hsplit : (fun k : Fin 7 => if k = i ∨ k = j then (1 : ℝ) else 0) =
          fun k => (if k = i then (1 : ℝ) else 0) + (if k = j then (1 : ℝ) else 0) := by
        ext k
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j <;> simp [hki, hkj, Ne.symm hij]
      rw [hsplit, Finset.sum_add_distrib]
      simp; norm_num
    have hip : ⟪x, p⟫ = |x i| + |x j| := by
      rw [PiLp.inner_apply]
      have hterm : ∀ k : Fin 7, p k * x k =
          (if k = i then |x i| else 0) + (if k = j then |x j| else 0) := by
        intro k
        dsimp [p, z, si, sj]
        by_cases hki : k = i
        · subst hki
          simp only [↓reduceIte, hij, add_zero]
          split_ifs with h
          · simp [abs_of_nonneg h]
          · push Not at h; simp [abs_of_neg h]
        · by_cases hkj : k = j
          · subst hkj
            simp only [hki, ↓reduceIte, zero_add]
            split_ifs with h
            · simp [abs_of_nonneg h]
            · push Not at h; simp [abs_of_neg h]
          · simp [hki, hkj]
      simp_rw [show ∀ k : Fin 7, inner ℝ (x k) (p k) = p k * x k by intro k; simp [mul_comm]]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp
    linarith
  · intro s hs
    let p : E 7 := WithLp.toLp 2 (fun i : Fin 7 => if s i then (-1 / 2 : ℝ) else (1 / 2 : ℝ))
    have hp_mem : p ∈ d7PlusSet := by
      right
      rw [mem_lattice_d7Basis_iff]
      refine ⟨fun i => if s i then -1 else 0, fun i => ?_, ?_⟩
      · change p i - d7Half i = _
        dsimp [p, d7Half]
        cases s i <;> norm_num
      · have hsum : (∑ i : Fin 7, if s i then (-1 : ℤ) else 0) =
            -((Finset.univ.filter (fun i : Fin 7 => s i = true)).card : ℤ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          cases s i <;> simp
        rw [hsum]
        rcases hs with ⟨m, hm⟩
        exact ⟨-(m : ℤ), by omega⟩
    have hle := hx p hp_mem
    have hsq : ‖x‖ ^ 2 ≤ ‖x - p‖ ^ 2 := by gcongr
    rw [norm_sub_sq_real] at hsq
    have hp_sq : ‖p‖ ^ 2 = 7 / 4 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin 7, ‖p i‖ ^ 2 = (1 / 4 : ℝ) := by
        intro i; dsimp [p]; cases s i <;> norm_num
      simp_rw [hterm]
      norm_num
    have hip : 2 * ⟪x, p⟫ = ∑ i : Fin 7, if s i then -x i else x i := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [p]
      cases s i
      · simp only [Bool.false_eq_true, ↓reduceIte, conj_trivial]; ring
      · simp only [↓reduceIte, conj_trivial]; ring
    linarith

/-- Fundamental simplex cone `S_0 = {x | x_0 ≥ x_1 ≥ ... ≥ x_6 ≥ 0, x_0 + x_1 ≤ 1}` of `D_7`. -/
def d7S0 : Set (E 7) :=
  {x : E 7 | x 0 + x 1 ≤ 1 ∧ 0 ≤ x 6 ∧ ∀ i : Fin 6, x i.succ ≤ x i.castSucc}

/-- Positive-branch fundamental polytope `C^+ = S_0 ∩ {∑ x_i ≤ 7/4}`. -/
def d7CPlus : Set (E 7) :=
  {x : E 7 | x ∈ d7S0 ∧ (∑ i : Fin 7, x i) ≤ (7 / 4 : ℝ)}

/-- Negative-branch fundamental polytope `C^- = S_0 ∩ {x_0+...+x_5 - x_6 ≤ 7/4}`. -/
def d7CMinus : Set (E 7) :=
  {x : E 7 | x ∈ d7S0 ∧ x 0 + x 1 + x 2 + x 3 + x 4 + x 5 - x 6 ≤ (7 / 4 : ℝ)}

/-- Linear isometry flipping the last coordinate `x_6 ↦ -x_6`. -/
def flipLastIso : E 7 ≃ₗᵢ[ℝ] E 7 where
  toFun x := WithLp.toLp 2 (fun i : Fin 7 => if i = 6 then -x i else x i)
  invFun x := WithLp.toLp 2 (fun i : Fin 7 => if i = 6 then -x i else x i)
  map_add' x y := by
    ext i; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' r x := by
    ext i; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> ring
  left_inv x := by
    ext i; dsimp only; split_ifs <;> simp
  right_inv x := by
    ext i; dsimp only; split_ifs <;> simp
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 (fun i : Fin 7 => if i = 6 then -x i else x i)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only; split_ifs <;> simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Even-weight sign patterns on `Fin 7` (`|EvenSign7| = 2^6 = 64`). -/
abbrev EvenSign7 := {s : Fin 7 → Bool // Even (Finset.univ.filter (fun i => s i = true)).card}

/-- Symmetry group of `D_7^+` (`|D7Aut| = 7! * 2^6 = 322,560`). -/
abbrev D7Aut := Equiv.Perm (Fin 7) × EvenSign7

private lemma card_evenSign7 : Fintype.card EvenSign7 = 64 := by
  decide

private lemma card_d7Aut : Fintype.card D7Aut = 322560 := by
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, card_evenSign7]
  norm_num

/-- Orthogonal signed-permutation action of `g = (σ, s) ∈ D7Aut` on `E 7`:
    `(d7AutIso g x) i = (if s i then -1 else 1) * x (σ i)`. -/
def d7AutIso (g : D7Aut) : E 7 ≃ₗᵢ[ℝ] E 7 where
  toFun x := WithLp.toLp 2 (fun i : Fin 7 => if g.2.1 i then -x (g.1 i) else x (g.1 i))
  invFun y := WithLp.toLp 2 (fun j : Fin 7 => if g.2.1 (g.1.symm j) then -y (g.1.symm j) else y (g.1.symm j))
  map_add' x y := by
    ext i; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' r x := by
    ext i; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> ring
  left_inv x := by
    ext j
    simp only [Equiv.apply_symm_apply]
    cases g.2.1 (g.1.symm j) <;> simp
  right_inv y := by
    ext i
    simp only [Equiv.symm_apply_apply]
    cases g.2.1 i <;> simp
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 (fun i : Fin 7 => if g.2.1 i then -x (g.1 i) else x (g.1 i))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin 7, ‖if g.2.1 i then -x (g.1 i) else x (g.1 i)‖ ^ 2 = ‖x (g.1 i)‖ ^ 2 := by
        intro i; cases g.2.1 i <;> simp
      simp_rw [hterm]
      exact Equiv.sum_comp g.1 (fun j => ‖x j‖ ^ 2)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma even_card_xor {s t : Fin 7 → Bool}
    (hs : Even (Finset.univ.filter (fun i => s i = true)).card)
    (ht : Even (Finset.univ.filter (fun i => t i = true)).card) :
    Even (Finset.univ.filter (fun i => xor (t i) (s i) = true)).card := by
  let A := Finset.univ.filter (fun i : Fin 7 => t i = true)
  let B := Finset.univ.filter (fun i : Fin 7 => s i = true)
  have hcard : (Finset.univ.filter (fun i : Fin 7 => xor (t i) (s i) = true)).card +
      2 * (A ∩ B).card = A.card + B.card := by
    have hsum : ∀ i : Fin 7,
        (if xor (t i) (s i) = true then (1 : ℕ) else 0) +
        2 * (if t i = true ∧ s i = true then 1 else 0) =
        (if t i = true then 1 else 0) + (if s i = true then 1 else 0) := by
      intro i; cases t i <;> cases s i <;> decide
    have htot := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 7))) rfl (fun i _ => hsum i)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at htot
    have h1 : (∑ i : Fin 7, if xor (t i) (s i) = true then (1 : ℕ) else 0) =
        (Finset.univ.filter (fun i : Fin 7 => xor (t i) (s i) = true)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have h2 : (∑ i : Fin 7, if t i = true ∧ s i = true then (1 : ℕ) else 0) = (A ∩ B).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      congr 1; ext i; simp [A, B]
    have h3 : (∑ i : Fin 7, if t i = true then (1 : ℕ) else 0) = A.card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have h4 : (∑ i : Fin 7, if s i = true then (1 : ℕ) else 0) = B.card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    omega
  rcases hs with ⟨b, hb⟩
  rcases ht with ⟨a, ha⟩
  change B.card = b + b at hb
  change A.card = a + a at ha
  exact ⟨a + b - (A ∩ B).card, by omega⟩

private lemma d7AutIso_preserves_poly (g : D7Aut) {x : E 7} :
    d7AutIso g x ∈ d7PlusPoly ↔ x ∈ d7PlusPoly := by
  have hfwd : ∀ (h : D7Aut) (y : E 7), y ∈ d7PlusPoly → d7AutIso h y ∈ d7PlusPoly := by
    intro h y ⟨hpair, hhalf⟩
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hne : h.1 i ≠ h.1 j := fun eq => hij (h.1.injective eq)
      have ha : |(d7AutIso h y) i| = |y (h.1 i)| := by
        change |if h.2.1 i then -y (h.1 i) else y (h.1 i)| = _; cases h.2.1 i <;> simp
      have hb : |(d7AutIso h y) j| = |y (h.1 j)| := by
        change |if h.2.1 j then -y (h.1 j) else y (h.1 j)| = _; cases h.2.1 j <;> simp
      rw [ha, hb]
      exact hpair (h.1 i) (h.1 j) hne
    · intro t ht
      let u : Fin 7 → Bool := fun j => xor (t (h.1.symm j)) (h.2.1 (h.1.symm j))
      have hu_even : Even (Finset.univ.filter (fun j : Fin 7 => u j = true)).card := by
        have hcard_eq : (Finset.univ.filter (fun j : Fin 7 => u j = true)).card =
            (Finset.univ.filter (fun i : Fin 7 => xor (t i) (h.2.1 i) = true)).card := by
          refine Finset.card_bij (fun j _ => h.1.symm j) ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, u] at hj ⊢; exact hj
          · intro a _ b _ eq; exact h.1.symm.injective eq
          · intro i hi
            refine ⟨h.1 i, ?_, Equiv.symm_apply_apply h.1 i⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, u, Equiv.symm_apply_apply] at hi ⊢
            exact hi
        rw [hcard_eq]
        exact even_card_xor h.2.2 ht
      have hsum_eq : (∑ i : Fin 7, if t i then -(d7AutIso h y) i else (d7AutIso h y) i) =
          ∑ j : Fin 7, if u j then -y j else y j := by
        rw [← Equiv.sum_comp h.1 (fun j => if u j then -y j else y j)]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (if t i then -(if h.2.1 i then -y (h.1 i) else y (h.1 i))
                else (if h.2.1 i then -y (h.1 i) else y (h.1 i))) = _
        dsimp [u]
        simp only [Equiv.symm_apply_apply]
        cases t i <;> cases h.2.1 i <;> simp
      rw [hsum_eq]
      exact hhalf u hu_even
  constructor
  · intro hx
    let sInv : EvenSign7 := ⟨fun j => g.2.1 (g.1.symm j), by
      have hcard : (Finset.univ.filter (fun j : Fin 7 => g.2.1 (g.1.symm j) = true)).card =
          (Finset.univ.filter (fun i : Fin 7 => g.2.1 i = true)).card := by
        refine Finset.card_bij (fun j _ => g.1.symm j) ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
        · intro a _ b _ eq; exact g.1.symm.injective eq
        · intro i hi
          refine ⟨g.1 i, ?_, Equiv.symm_apply_apply g.1 i⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hi ⊢
          exact hi
      rw [hcard]; exact g.2.2⟩
    have hback : d7AutIso (g.1.symm, sInv) (d7AutIso g x) = x := by
      ext j
      change (if g.2.1 (g.1.symm j) then -(if g.2.1 (g.1.symm j) then -x (g.1 (g.1.symm j)) else x (g.1 (g.1.symm j)))
              else (if g.2.1 (g.1.symm j) then -x (g.1 (g.1.symm j)) else x (g.1 (g.1.symm j)))) = x j
      simp only [Equiv.apply_symm_apply]
      cases g.2.1 (g.1.symm j) <;> simp
    rw [← hback]
    exact hfwd (g.1.symm, sInv) (d7AutIso g x) hx
  · exact hfwd g x

private lemma d7S0_anti {x : E 7} (hx : x ∈ d7S0) : Antitone (fun i : Fin 7 => x i) := by
  intro a b hab
  have hstep : ∀ k : ℕ, (hk : k + 1 < 7) → x ⟨k + 1, hk⟩ ≤ x ⟨k, by omega⟩ := fun k hk =>
    hx.2.2 ⟨k, by omega⟩
  have hle : ∀ d : ℕ, ∀ i : ℕ, (hi : i + d < 7) → x ⟨i + d, hi⟩ ≤ x ⟨i, by omega⟩ := by
    intro d
    induction d with
    | zero => intro i _; exact le_rfl
    | succ m ih =>
      intro i hi
      exact le_trans (hstep (i + m) hi) (ih i (by omega))
  have hdiff : a.val + (b.val - a.val) = b.val := Nat.add_sub_of_le hab
  have hb : b = ⟨a.val + (b.val - a.val), by omega⟩ := Fin.ext hdiff.symm
  rw [hb]
  exact hle (b.val - a.val) a.val (by omega)

private lemma d7S0_nonneg {x : E 7} (hx : x ∈ d7S0) (i : Fin 7) : 0 ≤ x i :=
  le_trans hx.2.1 (d7S0_anti hx (Fin.le_last i))

private lemma d7CPlus_eq_inter : d7CPlus = d7PlusPoly ∩ d7S0 := by
  ext x
  constructor
  · rintro ⟨hxS0, hsum⟩
    refine ⟨⟨?_, ?_⟩, hxS0⟩
    · intro i j hij
      rw [abs_of_nonneg (d7S0_nonneg hxS0 i), abs_of_nonneg (d7S0_nonneg hxS0 j)]
      have hanti := d7S0_anti hxS0
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hi0 : x i ≤ x 0 := hanti (Fin.zero_le i)
        have hj1 : x j ≤ x 1 := hanti (by change (1 : ℕ) ≤ j.val; have : i.val < j.val := hlt; omega)
        linarith [hxS0.1]
      · have hj0 : x j ≤ x 0 := hanti (Fin.zero_le j)
        have hi1 : x i ≤ x 1 := hanti (by change (1 : ℕ) ≤ i.val; have : j.val < i.val := hgt; omega)
        linarith [hxS0.1]
    · intro s _
      calc (∑ i : Fin 7, if s i then -x i else x i)
          ≤ ∑ i : Fin 7, x i := Finset.sum_le_sum fun i _ => by
            cases s i
            · exact le_rfl
            · simp [d7S0_nonneg hxS0 i]
        _ ≤ 7 / 4 := hsum
  · rintro ⟨⟨_, hhalf⟩, hxS0⟩
    refine ⟨hxS0, ?_⟩
    have h0 := hhalf (fun _ => false) (by simp)
    simpa using h0

private lemma flipLast_d7CMinus_eq_inter :
    flipLastIso '' d7CMinus = d7PlusPoly ∩ (flipLastIso '' d7S0) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hxS0, hsum⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, ⟨x, hxS0, rfl⟩⟩
    · intro i j hij
      have habs : ∀ k : Fin 7, |(flipLastIso x) k| = x k := fun k => by
        change |if k = 6 then -x k else x k| = x k
        split_ifs <;> simp [abs_of_nonneg (d7S0_nonneg hxS0 k)]
      rw [habs i, habs j]
      have hanti := d7S0_anti hxS0
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hi0 : x i ≤ x 0 := hanti (Fin.zero_le i)
        have hj1 : x j ≤ x 1 := hanti (by change (1 : ℕ) ≤ j.val; have : i.val < j.val := hlt; omega)
        linarith [hxS0.1]
      · have hj0 : x j ≤ x 0 := hanti (Fin.zero_le j)
        have hi1 : x i ≤ x 1 := hanti (by change (1 : ℕ) ≤ i.val; have : j.val < i.val := hgt; omega)
        linarith [hxS0.1]
    · intro s hs
      have hanti := d7S0_anti hxS0
      have hnn := d7S0_nonneg hxS0
      have hexpand : ∀ z : Fin 7 → ℝ, (∑ i : Fin 7, z i) =
          z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6 := fun z => by
        simp [Fin.sum_univ_succ]; ring
      let f : Fin 7 → ℝ := fun i => if s i then -(flipLastIso x) i else (flipLastIso x) i
      change ∑ i : Fin 7, f i ≤ 7 / 4
      by_cases hs6 : s 6 = false
      · have hf6 : f 6 = -x 6 := by simp [f, hs6, flipLastIso]
        have hf_le : ∀ i : Fin 7, i ≠ 6 → f i ≤ x i := fun i hi => by
          dsimp [f, flipLastIso]
          simp only [hi, ↓reduceIte]
          cases s i
          · exact le_rfl
          · simp; linarith [hnn i]
        rw [hexpand f, hf6]
        have h0 := hf_le 0 (by decide); have h1 := hf_le 1 (by decide)
        have h2 := hf_le 2 (by decide); have h3 := hf_le 3 (by decide)
        have h4 := hf_le 4 (by decide); have h5 := hf_le 5 (by decide)
        linarith
      · have hs6t : s 6 = true := Bool.eq_true_of_not_eq_false hs6
        have hexists : ∃ k : Fin 7, k ≠ 6 ∧ s k = true := by
          by_contra hall
          push Not at hall
          have hfilt : Finset.univ.filter (fun i : Fin 7 => s i = true) = {6} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hsi
              by_contra hne
              exact absurd hsi (hall i hne)
            · rintro rfl; exact hs6t
          rw [hfilt, Finset.card_singleton] at hs
          rcases hs with ⟨m, hm⟩
          omega
        obtain ⟨k, hk6, hsk⟩ := hexists
        have hf6 : f 6 = x 6 := by simp [f, hs6t, flipLastIso]
        have hfk : f k = -x k := by simp [f, hk6, hsk, flipLastIso]
        have hf_le : ∀ i : Fin 7, i ≠ 6 → f i ≤ x i := fun i hi => by
          dsimp [f, flipLastIso]
          simp only [hi, ↓reduceIte]
          cases s i
          · exact le_rfl
          · simp; linarith [hnn i]
        have hxk_ge : x 6 ≤ x k := hanti (Fin.le_last k)
        have hbound : ∑ i : Fin 7, f i ≤ x 0 + x 1 + x 2 + x 3 + x 4 + x 5 - x 6 := by
          have hsum_cmp : ∑ i ∈ Finset.univ.erase (6 : Fin 7), f i ≤
              (∑ i ∈ Finset.univ.erase (6 : Fin 7), x i) - 2 * x k := by
            have hk_mem : k ∈ Finset.univ.erase (6 : Fin 7) := Finset.mem_erase.mpr ⟨hk6, Finset.mem_univ k⟩
            rw [← Finset.add_sum_erase _ f hk_mem, ← Finset.add_sum_erase _ (fun i => x i) hk_mem, hfk]
            have hrest : ∑ i ∈ (Finset.univ.erase (6 : Fin 7)).erase k, f i ≤
                ∑ i ∈ (Finset.univ.erase (6 : Fin 7)).erase k, x i :=
              Finset.sum_le_sum fun i hi => hf_le i (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
            linarith
          have hfull : (∑ i : Fin 7, f i) = f 6 + ∑ i ∈ Finset.univ.erase (6 : Fin 7), f i :=
            (Finset.add_sum_erase _ f (Finset.mem_univ (6 : Fin 7))).symm
          have hfullx : (∑ i : Fin 7, x i) = x 6 + ∑ i ∈ Finset.univ.erase (6 : Fin 7), x i :=
            (Finset.add_sum_erase _ (fun i => x i) (Finset.mem_univ (6 : Fin 7))).symm
          have hxsum := hexpand (fun i => x i)
          linarith
        linarith
  · rintro ⟨⟨_, hhalf⟩, ⟨x, hxS0, rfl⟩⟩
    refine ⟨x, ⟨hxS0, ?_⟩, rfl⟩
    have h0 := hhalf (fun _ => false) (by simp)
    have heq : (∑ i : Fin 7, if (false : Bool) then -(flipLastIso x) i else (flipLastIso x) i) =
        x 0 + x 1 + x 2 + x 3 + x 4 + x 5 - x 6 := by
      simp [Fin.sum_univ_succ, flipLastIso]; ring
    linarith

private lemma d7PlusPoly_eq_iUnion :
    d7PlusPoly = ⋃ g : D7Aut, d7AutIso g '' (d7CPlus ∪ flipLastIso '' d7CMinus) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_union]
  constructor
  · intro hx
    -- Sort `|x|` in non-increasing order via `Tuple.sort` (using `OrderDual` for decreasing order)
    let σ : Equiv.Perm (Fin 7) := Tuple.sort (fun i : Fin 7 => OrderDual.toDual |x i|)
    have hanti_abs : Antitone (fun i : Fin 7 => |x (σ i)|) := by
      intro a b hab
      exact OrderDual.ofDual_le_ofDual.mp (Tuple.monotone_sort (fun i : Fin 7 => OrderDual.toDual |x i|) hab)
    -- Choose signs on `0..5` to make coordinates `≥ 0`, and set `s 6` to make weight even
    let sPre : Fin 7 → Bool := fun i => decide (x (σ i) < 0)
    let oddPrefix : Bool := decide (Odd (Finset.univ.filter (fun i : Fin 7 => i ≠ 6 ∧ sPre i = true)).card)
    let s : Fin 7 → Bool := fun i => if i = 6 then oddPrefix else sPre i
    have hs_even : Even (Finset.univ.filter (fun i : Fin 7 => s i = true)).card := by
      let A := Finset.univ.filter (fun i : Fin 7 => i ≠ 6 ∧ sPre i = true)
      have hfilt : Finset.univ.filter (fun i : Fin 7 => s i = true) =
          if oddPrefix = true then insert (6 : Fin 7) A else A := by
        ext i
        by_cases hi : i = 6
        · subst hi
          by_cases ho : oddPrefix = true <;> simp [s, A, ho]
        · by_cases ho : oddPrefix = true <;> simp [s, A, hi, ho]
      rw [hfilt]
      have h6not : (6 : Fin 7) ∉ A := by simp [A]
      by_cases ho : oddPrefix = true
      · simp only [ho, ↓reduceIte, Finset.card_insert_of_notMem h6not]
        have hodd : Odd A.card := by simpa [oddPrefix, A] using ho
        rcases hodd with ⟨m, hm⟩
        exact ⟨m + 1, by omega⟩
      · simp only [ho]
        have hnotodd : ¬ Odd A.card := by simpa [oddPrefix, A] using ho
        exact Nat.not_odd_iff_even.mp hnotodd
    let g : D7Aut := (σ, ⟨s, hs_even⟩)
    let y : E 7 := d7AutIso g x
    have hy_poly : y ∈ d7PlusPoly := (d7AutIso_preserves_poly g).mpr hx
    have hy_abs : ∀ i : Fin 7, |y i| = |x (σ i)| := fun i => by
      change |if s i then -x (σ i) else x (σ i)| = |x (σ i)|
      cases s i <;> simp
    have hy_nn : ∀ i : Fin 7, i ≠ 6 → y i = |x (σ i)| := fun i hi => by
      change (if s i then -x (σ i) else x (σ i)) = |x (σ i)|
      simp only [s, hi, ↓reduceIte, sPre]
      by_cases hneg : x (σ i) < 0
      · simp [hneg, abs_of_neg hneg]
      · simp [hneg, abs_of_nonneg (not_lt.mp hneg)]
    have hy01 : y 0 + y 1 ≤ 1 := by
      rw [hy_nn 0 (by decide), hy_nn 1 (by decide)]
      have hne : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; exact absurd this (by decide)
      exact hx.1 (σ 0) (σ 1) hne
    -- Define `gInv` with `d7AutIso gInv y = x`
    let sInv : EvenSign7 := ⟨fun j => s (σ.symm j), by
      have hcard : (Finset.univ.filter (fun j : Fin 7 => s (σ.symm j) = true)).card =
          (Finset.univ.filter (fun i : Fin 7 => s i = true)).card := by
        refine Finset.card_bij (fun j _ => σ.symm j) ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
        · intro a _ b _ eq; exact σ.symm.injective eq
        · intro i hi
          refine ⟨σ i, ?_, Equiv.symm_apply_apply σ i⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hi ⊢
          exact hi
      rw [hcard]; exact hs_even⟩
    let gInv : D7Aut := (σ.symm, sInv)
    have hback : d7AutIso gInv y = x := by
      ext j
      change (if s (σ.symm j) then -(if s (σ.symm j) then -x (σ (σ.symm j)) else x (σ (σ.symm j)))
              else (if s (σ.symm j) then -x (σ (σ.symm j)) else x (σ (σ.symm j)))) = x j
      simp only [Equiv.apply_symm_apply]
      cases s (σ.symm j) <;> simp
    refine ⟨gInv, y, ?_, hback⟩
    by_cases hy6 : 0 ≤ y 6
    · left
      rw [d7CPlus_eq_inter]
      refine ⟨hy_poly, hy01, hy6, ?_⟩
      intro i
      have hle_abs : |y i.succ| ≤ |y i.castSucc| := by
        rw [hy_abs, hy_abs]
        exact hanti_abs (Fin.castSucc_le_succ i)
      have h1 : |y i.castSucc| = y i.castSucc := by
        rw [hy_nn i.castSucc (by intro h; have := congrArg Fin.val h; dsimp at this; omega), abs_abs]
      have h2 : |y i.succ| = y i.succ := by
        by_cases h6 : i.succ = 6
        · rw [h6]; exact abs_of_nonneg hy6
        · rw [hy_nn i.succ h6, abs_abs]
      linarith
    · right
      change y ∈ flipLastIso '' d7CMinus
      rw [flipLast_d7CMinus_eq_inter]
      refine ⟨hy_poly, flipLastIso y, ?_, by ext i; simp [flipLastIso]; split_ifs <;> simp⟩
      have hy6_neg : y 6 < 0 := not_le.mp hy6
      have hfl_coord : ∀ i : Fin 7, (flipLastIso y) i = |x (σ i)| := fun i => by
        change (if i = 6 then -y i else y i) = |x (σ i)|
        by_cases hi : i = 6
        · subst hi; simp only [↓reduceIte, ← hy_abs 6, abs_of_neg hy6_neg]
        · simp only [hi, ↓reduceIte]; exact hy_nn i hi
      refine ⟨?_, ?_, ?_⟩
      · rw [hfl_coord 0, hfl_coord 1, ← hy_nn 0 (by decide), ← hy_nn 1 (by decide)]; exact hy01
      · rw [hfl_coord 6]; exact abs_nonneg _
      · intro i; rw [hfl_coord i.succ, hfl_coord i.castSucc]; exact hanti_abs (Fin.castSucc_le_succ i)
  · rintro ⟨g, y, hy, rfl⟩
    rw [d7AutIso_preserves_poly g]
    rcases hy with hyP | hyM
    · rw [d7CPlus_eq_inter] at hyP; exact hyP.1
    · change y ∈ flipLastIso '' d7CMinus at hyM
      rw [flipLast_d7CMinus_eq_inter] at hyM; exact hyM.1

private lemma d7PlusPoly_ae_disjoint :
    Pairwise (fun g g' : D7Aut =>
      volume ((d7AutIso g '' (d7CPlus ∪ flipLastIso '' d7CMinus)) ∩
              (d7AutIso g' '' (d7CPlus ∪ flipLastIso '' d7CMinus))) = 0) := by
  let bad : Set (E 7) :=
    (⋃ i : Fin 7, {x : E 7 | x i = 0}) ∪
    (⋃ p : Fin 7 × Fin 7, if p.1 ≠ p.2 then {x : E 7 | x p.1 = x p.2} ∪ {x : E 7 | x p.1 = -x p.2} else ∅)
  have hbad_zero : volume bad = 0 := by
    let stdE : Fin 7 → E 7 := fun i => WithLp.toLp 2 (fun k => if k = i then (1 : ℝ) else 0)
    have hinner_stdE : ∀ (x : E 7) (i : Fin 7), ⟪x, stdE i⟫ = x i := fun x i => by
      rw [PiLp.inner_apply, Finset.sum_eq_single i]
      · simp [stdE]
      · intro k _ hki; simp [stdE, hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    refine measure_union_null (measure_iUnion_null fun i => ?_) (measure_iUnion_null fun ⟨i, j⟩ => ?_)
    · have hei : stdE i ≠ 0 := by
        intro h; have := congrArg (fun v : E 7 => v i) h; simp [stdE] at this
      refine measure_mono_null ?_ (volume_hyperplane hei 0)
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [hinner_stdE, hx]
    · split_ifs with hij
      · refine measure_union_null ?_ ?_
        · let v : E 7 := stdE i - stdE j
          have hv : v ≠ 0 := by
            intro h; have := congrArg (fun w : E 7 => w i) h
            simp [v, stdE, hij] at this
          refine measure_mono_null ?_ (volume_hyperplane hv 0)
          intro x hx
          simp only [Set.mem_ofPred_eq] at hx ⊢
          rw [inner_sub_right, hinner_stdE, hinner_stdE, hx, sub_self]
        · let v : E 7 := stdE i + stdE j
          have hv : v ≠ 0 := by
            intro h; have := congrArg (fun w : E 7 => w i) h
            simp [v, stdE, hij] at this
          refine measure_mono_null ?_ (volume_hyperplane hv 0)
          intro x hx
          simp only [Set.mem_ofPred_eq] at hx ⊢
          rw [inner_add_right, hinner_stdE, hinner_stdE, hx]; ring
      · simp
  intro g g' hgg'
  refine measure_mono_null ?_ hbad_zero
  rintro x ⟨⟨y, hy, rfl⟩, ⟨y', hy', hEq⟩⟩
  by_contra hnotbad
  have hcoord_nz : ∀ i : Fin 7, (d7AutIso g y) i ≠ 0 := fun i h0 =>
    hnotbad (Or.inl (Set.mem_iUnion.mpr ⟨i, h0⟩))
  have hpair_ne : ∀ i j : Fin 7, i ≠ j → |(d7AutIso g y) i| ≠ |(d7AutIso g y) j| := by
    intro i j hij habs
    rcases abs_eq_abs.mp habs with hpos | hneg
    · exact hnotbad (Or.inr (Set.mem_iUnion.mpr ⟨(i, j), by simp [hij, hpos]⟩))
    · exact hnotbad (Or.inr (Set.mem_iUnion.mpr ⟨(i, j), by simp [hij, hneg]⟩))
  have hy_props : ∀ z : E 7, z ∈ d7CPlus ∪ flipLastIso '' d7CMinus →
      (∀ i : Fin 7, i ≠ 6 → 0 ≤ z i) ∧ Antitone (fun i : Fin 7 => |z i|) := by
    intro z hz
    rcases hz with hzP | ⟨w, hwM, rfl⟩
    · refine ⟨fun i _ => d7S0_nonneg hzP.1 i, fun a b hab => ?_⟩
      dsimp only
      rw [abs_of_nonneg (d7S0_nonneg hzP.1 a), abs_of_nonneg (d7S0_nonneg hzP.1 b)]
      exact d7S0_anti hzP.1 hab
    · refine ⟨fun i hi => ?_, fun a b hab => ?_⟩
      · change 0 ≤ if i = 6 then -w i else w i
        simp [hi, d7S0_nonneg hwM.1 i]
      · dsimp only
        have habs : ∀ k : Fin 7, |(flipLastIso w) k| = w k := fun k => by
          change |if k = 6 then -w k else w k| = w k
          split_ifs <;> simp [abs_of_nonneg (d7S0_nonneg hwM.1 k)]
        rw [habs a, habs b]; exact d7S0_anti hwM.1 hab
  obtain ⟨hy_pos, hy_anti⟩ := hy_props y hy
  obtain ⟨hy'_pos, hy'_anti⟩ := hy_props y' hy'
  -- Since `|y (g.1 i)| = |(d7AutIso g y) i| = |(d7AutIso g' y') i| = |y' (g'.1 i)|`,
  -- both `|y|` and `|y'|` are strictly decreasing with the same multiset of values, so `g.1 = g'.1`.
  have habs_eq : ∀ i : Fin 7, |y (g.1 i)| = |y' (g'.1 i)| := fun i => by
    have h1 := congrArg (fun v : E 7 => |v i|) hEq
    change |if g'.2.1 i then -y' (g'.1 i) else y' (g'.1 i)| =
           |if g.2.1 i then -y (g.1 i) else y (g.1 i)| at h1
    cases hg : g.2.1 i <;> cases hg' : g'.2.1 i <;> simp_all
  have hy_inj_abs : Function.Injective (fun k : Fin 7 => |y k|) := by
    intro a b hab
    by_contra hne
    have h1 := hpair_ne (g.1.symm a) (g.1.symm b) (fun h => hne (g.1.symm.injective h))
    have ha : |(d7AutIso g y) (g.1.symm a)| = |y a| := by
      change |if g.2.1 (g.1.symm a) then -y (g.1 (g.1.symm a)) else y (g.1 (g.1.symm a))| = |y a|
      simp only [Equiv.apply_symm_apply]; cases g.2.1 (g.1.symm a) <;> simp
    have hb : |(d7AutIso g y) (g.1.symm b)| = |y b| := by
      change |if g.2.1 (g.1.symm b) then -y (g.1 (g.1.symm b)) else y (g.1 (g.1.symm b))| = |y b|
      simp only [Equiv.apply_symm_apply]; cases g.2.1 (g.1.symm b) <;> simp
    rw [ha, hb] at h1
    exact h1 hab
  have hy_strict : StrictAnti (fun k : Fin 7 => |y k|) := fun a b hab =>
    lt_of_le_of_ne (hy_anti hab.le) (fun h => ne_of_lt hab (hy_inj_abs h).symm)
  have hy'_strict : StrictAnti (fun k : Fin 7 => |y' k|) := by
    intro a b hab
    refine lt_of_le_of_ne (hy'_anti hab.le) (fun h => ?_)
    have hne : a ≠ b := ne_of_lt hab
    have h1 := hpair_ne (g'.1.symm a) (g'.1.symm b) (fun eq => hne (g'.1.symm.injective eq))
    have ha : |(d7AutIso g y) (g'.1.symm a)| = |y' a| := by
      rw [← hEq]
      change |if g'.2.1 (g'.1.symm a) then -y' (g'.1 (g'.1.symm a)) else y' (g'.1 (g'.1.symm a))| = |y' a|
      simp only [Equiv.apply_symm_apply]; cases g'.2.1 (g'.1.symm a) <;> simp
    have hb : |(d7AutIso g y) (g'.1.symm b)| = |y' b| := by
      rw [← hEq]
      change |if g'.2.1 (g'.1.symm b) then -y' (g'.1 (g'.1.symm b)) else y' (g'.1 (g'.1.symm b))| = |y' b|
      simp only [Equiv.apply_symm_apply]; cases g'.2.1 (g'.1.symm b) <;> simp
    rw [ha, hb] at h1
    exact h1 h.symm
  -- Let `τ = g'.1 * g.1.symm`; `|y k| = |y' (τ k)|` for all `k`.
  let τ : Equiv.Perm (Fin 7) := g.1.symm.trans g'.1
  have hτ_eq : ∀ k : Fin 7, |y k| = |y' (τ k)| := fun k => by
    have := habs_eq (g.1.symm k)
    simpa [τ] using this
  have hτ_mono : StrictMono τ := by
    intro a b hab
    have hgt : |y' (τ b)| < |y' (τ a)| := by rw [← hτ_eq a, ← hτ_eq b]; exact hy_strict hab
    by_contra hnot
    have hle : τ b ≤ τ a := not_lt.mp hnot
    linarith [hy'_anti hle]
  have hτ_id : ∀ k : Fin 7, τ k = k := by
    have hge : ∀ k : Fin 7, k ≤ τ k := by
      intro k
      induction k using Fin.induction with
      | zero => exact Fin.zero_le _
      | succ i ih =>
        have hlt : τ i.castSucc < τ i.succ := hτ_mono Fin.castSucc_lt_succ
        exact Fin.le_def.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt))
    have hle : ∀ k : Fin 7, τ k ≤ k := by
      intro k
      by_contra hlt
      have hgt : k < τ k := not_le.mp hlt
      have hsum_gt : ∑ i : Fin 7, (i : ℕ) < ∑ i : Fin 7, (τ i : ℕ) :=
        Finset.sum_lt_sum (fun i _ => hge i) ⟨k, Finset.mem_univ k, hgt⟩
      have hsum_eq : ∑ i : Fin 7, (τ i : ℕ) = ∑ i : Fin 7, (i : ℕ) :=
        Equiv.sum_comp τ (fun i : Fin 7 => (i : ℕ))
      omega
    intro k; exact le_antisymm (hle k) (hge k)
  have hperm_eq : g.1 = g'.1 := by
    apply Equiv.ext
    intro i
    have := hτ_id (g.1 i)
    simpa [τ] using this.symm
  -- Now `g.1 = g'.1`; for every `i` with `g.1 i ≠ 6`, both `y (g.1 i) > 0` and `y' (g.1 i) > 0`,
  -- forcing `g.2.1 i = g'.2.1 i`. Parity forces equality at the unique index with `g.1 i = 6` too!
  have hsign_ne6 : ∀ i : Fin 7, g.1 i ≠ 6 → g.2.1 i = g'.2.1 i := by
    intro i hi6
    have hc := congrArg (fun v : E 7 => v i) hEq
    change (if g'.2.1 i then -y' (g'.1 i) else y' (g'.1 i)) =
           (if g.2.1 i then -y (g.1 i) else y (g.1 i)) at hc
    rw [← hperm_eq] at hc
    have hynz : y (g.1 i) ≠ 0 := by
      intro h0; apply hcoord_nz i
      change (if g.2.1 i then -y (g.1 i) else y (g.1 i)) = 0
      simp [h0]
    have hy'nz : y' (g.1 i) ≠ 0 := by
      intro h0; apply hcoord_nz i
      rw [← hEq]
      change (if g'.2.1 i then -y' (g'.1 i) else y' (g'.1 i)) = 0
      rw [← hperm_eq]; simp [h0]
    have hy_gt : 0 < y (g.1 i) := lt_of_le_of_ne (hy_pos (g.1 i) hi6) hynz.symm
    have hy'_gt : 0 < y' (g.1 i) := lt_of_le_of_ne (hy'_pos (g.1 i) hi6) hy'nz.symm
    cases hg1 : g.2.1 i <;> cases hg2 : g'.2.1 i
    · rfl
    · rw [hg1, hg2] at hc; simp at hc; linarith
    · rw [hg1, hg2] at hc; simp at hc; linarith
    · rfl
  have hsign_all : g.2.1 = g'.2.1 := by
    ext i
    by_cases hi : g.1 i = 6
    · have hex : ∀ j : Fin 7, j ≠ i → g.2.1 j = g'.2.1 j := fun j hj =>
        hsign_ne6 j (fun h6 => hj (g.1.injective (h6.trans hi.symm)))
      have hxor_even := even_card_xor g'.2.2 g.2.2
      by_contra hdiff
      have hfilt : Finset.univ.filter (fun j : Fin 7 => xor (g.2.1 j) (g'.2.1 j) = true) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hxj
          by_contra hji
          rw [hex j hji] at hxj
          cases g'.2.1 j <;> simp at hxj
        · rintro rfl
          cases h1 : g.2.1 j <;> cases h2 : g'.2.1 j <;> simp_all
      rw [hfilt, Finset.card_singleton] at hxor_even
      rcases hxor_even with ⟨m, hm⟩
      omega
    · exact hsign_ne6 i hi
  apply hgg'
  exact Prod.ext hperm_eq (Subtype.ext hsign_all)

private lemma d7PlusPoly_vol_and_i2 :
    (volume d7PlusPoly).toReal = 322560 * ((volume d7CPlus).toReal + (volume d7CMinus).toReal) ∧
    (∫ x in d7PlusPoly, ‖x‖ ^ 2) = 322560 * ((∫ x in d7CPlus, ‖x‖ ^ 2) + (∫ x in d7CMinus, ‖x‖ ^ 2)) := by
  let B : Set (E 7) := d7CPlus ∪ flipLastIso '' d7CMinus
  have hcont_coord : ∀ k : Fin 7, Continuous (fun x : E 7 => x k) :=
    fun k => PiLp.continuous_apply 2 (fun _ : Fin 7 => ℝ) k
  have hS0_cl : IsClosed d7S0 := by
    have h1 : IsClosed {x : E 7 | x 0 + x 1 ≤ 1} :=
      isClosed_le ((hcont_coord 0).add (hcont_coord 1)) continuous_const
    have h2 : IsClosed {x : E 7 | 0 ≤ x 6} := isClosed_le continuous_const (hcont_coord 6)
    have h3 : IsClosed {x : E 7 | ∀ i : Fin 6, x i.succ ≤ x i.castSucc} := by
      have : {x : E 7 | ∀ i : Fin 6, x i.succ ≤ x i.castSucc} =
          ⋂ i : Fin 6, {x : E 7 | x i.succ ≤ x i.castSucc} := by ext x; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le (hcont_coord i.succ) (hcont_coord i.castSucc)
    exact h1.inter (h2.inter h3)
  have hCPlus_cl : IsClosed d7CPlus :=
    hS0_cl.inter (isClosed_le (continuous_finset_sum' _ fun i _ => hcont_coord i) continuous_const)
  have hCMinus_cl : IsClosed d7CMinus :=
    hS0_cl.inter (isClosed_le
      (((((((hcont_coord 0).add (hcont_coord 1)).add (hcont_coord 2)).add
        (hcont_coord 3)).add (hcont_coord 4)).add (hcont_coord 5)).sub (hcont_coord 6))
      continuous_const)
  have hCPlus_bdd : Bornology.IsBounded d7CPlus := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : E 7)]
    refine ⟨7, fun x hx => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 7 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin 7, ‖x i‖ ^ 2
          ≤ ∑ _i : Fin 7, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            have h0 := d7S0_nonneg hx.1 i
            have h1 : x i ≤ 1 := by
              have ha := d7S0_anti hx.1 (Fin.zero_le i)
              have h01 := hx.1.1
              have hnn1 := d7S0_nonneg hx.1 1
              linarith
            rw [Real.norm_of_nonneg h0]; nlinarith
        _ ≤ 7 ^ 2 := by norm_num
    nlinarith [norm_nonneg x]
  have hCMinus_bdd : Bornology.IsBounded d7CMinus := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : E 7)]
    refine ⟨7, fun x hx => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 7 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin 7, ‖x i‖ ^ 2
          ≤ ∑ _i : Fin 7, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            have h0 := d7S0_nonneg hx.1 i
            have h1 : x i ≤ 1 := by
              have ha := d7S0_anti hx.1 (Fin.zero_le i)
              have h01 := hx.1.1
              have hnn1 := d7S0_nonneg hx.1 1
              linarith
            rw [Real.norm_of_nonneg h0]; nlinarith
        _ ≤ 7 ^ 2 := by norm_num
    nlinarith [norm_nonneg x]
  have hCPlus_cpt : IsCompact d7CPlus := Metric.isCompact_of_isClosed_isBounded hCPlus_cl hCPlus_bdd
  have hCMinus_cpt : IsCompact d7CMinus := Metric.isCompact_of_isClosed_isBounded hCMinus_cl hCMinus_bdd
  have hflip_cl : IsClosed (flipLastIso '' d7CMinus) :=
    (hCMinus_cpt.image flipLastIso.continuous).isClosed
  have hB_cpt : IsCompact B := hCPlus_cpt.union (hCMinus_cpt.image flipLastIso.continuous)
  have hB_meas : MeasurableSet B := hB_cpt.measurableSet
  have hPM_inter : volume (d7CPlus ∩ flipLastIso '' d7CMinus) = 0 := by
    let e6 : E 7 := WithLp.toLp 2 (fun k : Fin 7 => if k = 6 then (1 : ℝ) else 0)
    have he6 : e6 ≠ 0 := by
      intro h; have := congrArg (fun v : E 7 => v 6) h; simp [e6] at this
    refine measure_mono_null ?_ (volume_hyperplane he6 0)
    rintro x ⟨hxP, ⟨w, hwM, rfl⟩⟩
    simp only [Set.mem_ofPred_eq]
    have hge : 0 ≤ (flipLastIso w) 6 := d7S0_nonneg hxP.1 6
    have hw6 : 0 ≤ w 6 := d7S0_nonneg hwM.1 6
    have hfl6 : (flipLastIso w) 6 = -w 6 := by simp [flipLastIso]
    have h0 : (flipLastIso w) 6 = 0 := by linarith
    rw [PiLp.inner_apply, Finset.sum_eq_single (6 : Fin 7)]
    · simp [e6, h0]
    · intro k _ hk; simp [e6, hk]
    · intro h6; exact absurd (Finset.mem_univ (6 : Fin 7)) h6
  have hvol_flip : volume (flipLastIso '' d7CMinus) = volume d7CMinus := by
    have heq : flipLastIso '' d7CMinus = flipLastIso.symm ⁻¹' d7CMinus :=
      flipLastIso.toEquiv.image_eq_preimage_symm d7CMinus
    rw [heq]
    exact flipLastIso.symm.measurePreserving.measure_preimage hCMinus_cl.measurableSet.nullMeasurableSet
  have hi2_flip : (∫ x in flipLastIso '' d7CMinus, ‖x‖ ^ 2) = ∫ x in d7CMinus, ‖x‖ ^ 2 := by
    have hmp := flipLastIso.measurePreserving
    have hemb := flipLastIso.toHomeomorph.measurableEmbedding
    rw [hmp.setIntegral_image_emb hemb]
    refine setIntegral_congr_fun hCMinus_cl.measurableSet fun x _ => by simp [flipLastIso.norm_map]
  have hvol_B : (volume B).toReal = (volume d7CPlus).toReal + (volume d7CMinus).toReal := by
    have h := measure_union_add_inter (μ := volume) d7CPlus hflip_cl.measurableSet
    rw [hPM_inter, add_zero, hvol_flip] at h
    change (volume (d7CPlus ∪ flipLastIso '' d7CMinus)).toReal = _
    rw [h, ENNReal.toReal_add hCPlus_cpt.measure_lt_top.ne hCMinus_cpt.measure_lt_top.ne]
  have hi2_B : (∫ x in B, ‖x‖ ^ 2) = (∫ x in d7CPlus, ‖x‖ ^ 2) + (∫ x in d7CMinus, ‖x‖ ^ 2) := by
    have h1 : IntegrableOn (fun x : E 7 => ‖x‖ ^ 2) d7CPlus :=
      (continuous_norm.pow 2).continuousOn.integrableOn_compact hCPlus_cpt
    have h2 : IntegrableOn (fun x : E 7 => ‖x‖ ^ 2) (flipLastIso '' d7CMinus) :=
      (continuous_norm.pow 2).continuousOn.integrableOn_compact (hCMinus_cpt.image flipLastIso.continuous)
    rw [show B = d7CPlus ∪ flipLastIso '' d7CMinus from rfl,
        setIntegral_union_null hPM_inter hflip_cl.measurableSet h1 h2, hi2_flip]
  have hvol_g : ∀ g : D7Aut, volume (d7AutIso g '' B) = volume B := fun g => by
    have heq : d7AutIso g '' B = (d7AutIso g).symm ⁻¹' B :=
      (d7AutIso g).toEquiv.image_eq_preimage_symm B
    rw [heq]
    exact (d7AutIso g).symm.measurePreserving.measure_preimage hB_meas.nullMeasurableSet
  have hi2_g : ∀ g : D7Aut, (∫ x in d7AutIso g '' B, ‖x‖ ^ 2) = ∫ x in B, ‖x‖ ^ 2 := fun g => by
    rw [(d7AutIso g).measurePreserving.setIntegral_image_emb (d7AutIso g).toHomeomorph.measurableEmbedding]
    refine setIntegral_congr_fun hB_meas fun x _ => by simp [(d7AutIso g).norm_map]
  have hmeas_g : ∀ g : D7Aut, MeasurableSet (d7AutIso g '' B) := fun g =>
    (hB_cpt.image (d7AutIso g).continuous).measurableSet
  have hint_g : ∀ g : D7Aut, IntegrableOn (fun x : E 7 => ‖x‖ ^ 2) (d7AutIso g '' B) := fun g =>
    (continuous_norm.pow 2).continuousOn.integrableOn_compact (hB_cpt.image (d7AutIso g).continuous)
  -- Sum over `Finset.univ : Finset D7Aut` via finite induction
  have hsum_finset : ∀ s : Finset D7Aut,
      volume (⋃ g ∈ s, d7AutIso g '' B) = ∑ g ∈ s, volume (d7AutIso g '' B) ∧
      (∫ x in (⋃ g ∈ s, d7AutIso g '' B), ‖x‖ ^ 2) = ∑ g ∈ s, ∫ x in d7AutIso g '' B, ‖x‖ ^ 2 := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
      have hunion : (⋃ g ∈ insert a t, d7AutIso g '' B) =
          (d7AutIso a '' B) ∪ (⋃ g ∈ t, d7AutIso g '' B) := by
        ext x; simp
      have hdisj : volume ((d7AutIso a '' B) ∩ (⋃ g ∈ t, d7AutIso g '' B)) = 0 := by
        rw [Set.inter_iUnion₂]
        refine measure_biUnion_null_iff t.countable_toSet |>.mpr fun g hg => ?_
        have hne : a ≠ g := fun eq => ha (eq ▸ hg)
        exact d7PlusPoly_ae_disjoint hne
      have ht_meas : MeasurableSet (⋃ g ∈ t, d7AutIso g '' B) :=
        Finset.measurableSet_biUnion t fun g _ => hmeas_g g
      have ht_int : IntegrableOn (fun x : E 7 => ‖x‖ ^ 2) (⋃ g ∈ t, d7AutIso g '' B) :=
        integrableOn_finset_iUnion.mpr fun g _ => hint_g g
      rw [hunion, Finset.sum_insert ha, Finset.sum_insert ha]
      constructor
      · have h := measure_union_add_inter (μ := volume) (d7AutIso a '' B) ht_meas
        rw [hdisj, add_zero] at h
        rw [h, ih.1]
      · rw [setIntegral_union_null hdisj ht_meas (hint_g a) ht_int, ih.2]
  have hall := hsum_finset Finset.univ
  have heq_u : (⋃ g ∈ (Finset.univ : Finset D7Aut), d7AutIso g '' B) = d7PlusPoly := by
    rw [d7PlusPoly_eq_iUnion]; ext x; simp [B]
  rw [heq_u] at hall
  constructor
  · have hvol_eq : volume d7PlusPoly = (322560 : ℕ) • volume B := by
      rw [hall.1]
      simp_rw [hvol_g]
      rw [Finset.sum_const, Finset.card_univ, card_d7Aut]
    rw [hvol_eq, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, hvol_B]
    norm_num
  · rw [hall.2]
    simp_rw [hi2_g]
    rw [Finset.sum_const, Finset.card_univ, card_d7Aut, nsmul_eq_mul, hi2_B]
    norm_num

-- ============================================================================
-- Part II.3: Exact Dirichlet Moments on Δ_7 & Affine Simplex Integrals
-- ============================================================================

/-- Exact 1D Beta integral `∫_0^1 u^p (1 - u)^q du = p! q! / (p + q + 1)!`. -/
private lemma beta_integral_nat (p q : ℕ) :
    ∫ u in (0 : ℝ)..1, u ^ p * (1 - u) ^ q =
      ((Nat.factorial p : ℝ) * (Nat.factorial q : ℝ)) / ((Nat.factorial (p + q + 1) : ℝ)) := by
  induction p generalizing q with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => -(1 - t) ^ (q + 1) / ((q + 1 : ℕ) : ℝ)) ((1 - x) ^ q) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa [sub_eq_add_neg] using (hasDerivAt_id x).neg.const_add (1 : ℝ)
      have h2 := (h1.pow (q + 1)).neg.div_const ((q + 1 : ℕ) : ℝ)
      convert h2 using 1
      have hq0 : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel]
      field_simp [hq0]
    have hint : IntervalIntegrable (fun t : ℝ => (1 - t) ^ q) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ => (1 - t) ^ q).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [sub_self, zero_pow (Nat.succ_ne_zero q), neg_zero, zero_div, sub_zero, one_pow,
      Nat.factorial_succ, Nat.cast_mul]
    have hq0 : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hqf : ((Nat.factorial q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    field_simp [hq0, hqf]
    ring
  | succ p ih =>
    have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => t ^ (p + 1)) (((p + 1 : ℕ) : ℝ) * x ^ p) x := fun x _ => by
      simpa using hasDerivAt_pow (p + 1) x
    have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => -(1 - t) ^ (q + 1) / ((q + 1 : ℕ) : ℝ)) ((1 - x) ^ q) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa [sub_eq_add_neg] using (hasDerivAt_id x).neg.const_add (1 : ℝ)
      have h2 := (h1.pow (q + 1)).neg.div_const ((q + 1 : ℕ) : ℝ)
      convert h2 using 1
      have hq0 : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel]
      field_simp [hq0]
    have hu' : IntervalIntegrable (fun t : ℝ => ((p + 1 : ℕ) : ℝ) * t ^ p) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hv' : IntervalIntegrable (fun t : ℝ => (1 - t) ^ q) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv']
    simp only [sub_self, zero_pow (Nat.succ_ne_zero q), neg_zero, zero_div, mul_zero,
      zero_pow (Nat.succ_ne_zero p), zero_mul, sub_zero, zero_sub]
    have hlin : (fun t : ℝ => ((p + 1 : ℕ) : ℝ) * t ^ p * (-(1 - t) ^ (q + 1) / ((q + 1 : ℕ) : ℝ))) =
        fun t => -(((p + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ)) * (t ^ p * (1 - t) ^ (q + 1)) := by
      ext t; ring
    rw [hlin, intervalIntegral.integral_const_mul, ih (q + 1)]
    have hadd : p + (q + 1) + 1 = (p + 1) + q + 1 := by omega
    rw [hadd, Nat.factorial_succ p, Nat.factorial_succ q]
    push_cast
    have hq0 : ((q : ℝ) + 1) ≠ 0 := by positivity
    have hden : ((Nat.factorial (p + 1 + q + 1) : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hq0, hden]

/-- Standard `d`-dimensional simplex `Δ_d = {t : Fin d → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ t_i ≤ 1}`. -/
def stdSimplex (d : ℕ) : Set (Fin d → ℝ) :=
  {t | (∀ i : Fin d, 0 ≤ t i) ∧ (∑ i : Fin d, t i) ≤ 1}

private lemma isCompact_stdSimplex (d : ℕ) : IsCompact (stdSimplex d) := by
  have hcl : IsClosed (stdSimplex d) := by
    have h1 : IsClosed {t : Fin d → ℝ | ∀ i : Fin d, 0 ≤ t i} := by
      have : {t : Fin d → ℝ | ∀ i : Fin d, 0 ≤ t i} = ⋂ i : Fin d, {t | 0 ≤ t i} := by ext; simp
      rw [this]; exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {t : Fin d → ℝ | (∑ i : Fin d, t i) ≤ 1} :=
      isClosed_le (continuous_finset_sum' _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hbdd : Bornology.IsBounded (stdSimplex d) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)]
    refine ⟨1, fun t ht => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_of_nonneg (ht.1 i)]
    calc t i ≤ ∑ j : Fin d, t j := Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)
      _ ≤ 1 := ht.2
  exact Metric.isCompact_of_isClosed_isBounded hcl hbdd

private lemma measurableSet_stdSimplex (d : ℕ) : MeasurableSet (stdSimplex d) :=
  (isCompact_stdSimplex d).measurableSet

/-- Exact Dirichlet monomial integral on the standard `d`-simplex:
    `∫_{Δ_d} ∏ t_i^{a_i} = (∏ a_i!) / (d + ∑ a_i)!`. -/
private lemma integral_stdSimplex_monomial (d : ℕ) (a : Fin d → ℕ) :
    ∫ t in stdSimplex d, (∏ i : Fin d, t i ^ a i) =
      (∏ i : Fin d, ((a i)! : ℝ)) / (((d + ∑ i : Fin d, a i)! : ℝ)) := by
  induction d with
  | zero =>
    have huniv : stdSimplex 0 = Set.univ := by ext t; simp [stdSimplex]
    rw [huniv, Measure.restrict_univ]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, add_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, integral_const, smul_eq_mul, mul_one]
    change (volume (Set.univ : Set (Fin 0 → ℝ))).toReal = 1
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      have : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
      rw [this, volume_pi_pi]
      simp
    rw [hvol]; simp
  | succ d ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (0 : Fin (d + 1))
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    let f : (Fin (d + 1) → ℝ) → ℝ := fun t => ∏ i : Fin (d + 1), t i ^ a i
    let F : ℝ × (Fin d → ℝ) → ℝ :=
      (e.symm ⁻¹' stdSimplex (d + 1)).indicator (fun p => f (e.symm p))
    have hconv : ∫ t in stdSimplex (d + 1), f t = ∫ p : ℝ × (Fin d → ℝ), F p := by
      rw [← integral_indicator (measurableSet_stdSimplex (d + 1))]
      have hcomp := hmp.symm.integral_comp e.symm.measurableEmbedding
        ((stdSimplex (d + 1)).indicator f)
      rw [← hcomp]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      by_cases hp : e.symm p ∈ stdSimplex (d + 1) <;> simp [F, hp]
    have hF_int : Integrable F volume := by
      have hf_int : Integrable ((stdSimplex (d + 1)).indicator f) volume := by
        rw [integrable_indicator_iff (measurableSet_stdSimplex (d + 1))]
        have hcont : Continuous f :=
          continuous_finset_prod' _ fun i _ => (continuous_apply i).pow (a i)
        exact hcont.continuousOn.integrableOn_compact (isCompact_stdSimplex (d + 1))
      have hcomp_int := (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf_int
      refine hcomp_int.congr (Filter.Eventually.of_forall fun p => ?_)
      by_cases hp : e.symm p ∈ stdSimplex (d + 1) <;> simp [F, hp]
    have hprod_eq : ∫ p : ℝ × (Fin d → ℝ), F p = ∫ u : ℝ, ∫ y : Fin d → ℝ, F (u, y) := by
      have hvol : (volume : Measure (ℝ × (Fin d → ℝ))) = volume.prod volume := rfl
      rw [hvol] at hF_int ⊢
      exact integral_prod F hF_int
    let aTail : Fin d → ℕ := fun i => a i.succ
    let I_tail : ℝ := ∫ z in stdSimplex d, ∏ i : Fin d, z i ^ aTail i
    have hinner : ∀ u : ℝ, u ≠ 0 → u ≠ 1 →
        (∫ y : Fin d → ℝ, F (u, y)) =
          (Set.Ioo (0 : ℝ) 1).indicator
            (fun u => u ^ a 0 * (1 - u) ^ (d + ∑ i : Fin d, aTail i) * I_tail) u := by
      intro u hu0 hu1
      by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
      · simp only [Set.indicator_of_mem hu]
        set s : ℝ := 1 - u
        have hs : 0 < s := by dsimp [s]; linarith [hu.2]
        have hslice : ∀ y : Fin d → ℝ,
            F (u, y) = u ^ a 0 * (stdSimplex d).indicator
              (fun z => ∏ i : Fin d, (s * z i) ^ aTail i) (s⁻¹ • y) := by
          intro y
          have hmem : e.symm (u, y) ∈ stdSimplex (d + 1) ↔ s⁻¹ • y ∈ stdSimplex d := by
            have he0 : (e.symm (u, y)) 0 = u := by simp [e]
            have hes : ∀ i : Fin d, (e.symm (u, y)) i.succ = y i := fun i => by simp [e]
            simp only [stdSimplex, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.sum_univ_succ,
              he0, hes, Pi.smul_apply, smul_eq_mul]
            constructor
            · rintro ⟨⟨_, hy⟩, hsum⟩
              refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hs.le) (hy i), ?_⟩
              rw [← Finset.mul_sum, inv_mul_le_iff₀ hs, mul_one]
              dsimp [s]; linarith
            · rintro ⟨hy, hsum⟩
              refine ⟨⟨hu.1.le, fun i => ?_⟩, ?_⟩
              · have := hy i
                have h2 := mul_nonneg hs.le this
                rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at h2
              · rw [← Finset.mul_sum, inv_mul_le_iff₀ hs, mul_one] at hsum
                dsimp [s] at hsum; linarith
          by_cases h : e.symm (u, y) ∈ stdSimplex (d + 1)
          · have h' : s⁻¹ • y ∈ stdSimplex d := hmem.mp h
            have he0 : (e.symm (u, y)) 0 = u := by simp [e]
            have hes : ∀ i : Fin d, (e.symm (u, y)) i.succ = y i := fun i => by simp [e]
            have hpre : (u, y) ∈ e.symm ⁻¹' stdSimplex (d + 1) := h
            simp only [F, Set.indicator_of_mem hpre, Set.indicator_of_mem h', f, Fin.prod_univ_succ, he0, hes]
            congr 1
            refine Finset.prod_congr rfl fun i _ => ?_
            simp only [Pi.smul_apply, smul_eq_mul, aTail]
            rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
          · have h' : s⁻¹ • y ∉ stdSimplex d := fun hc => h (hmem.mpr hc)
            simp [F, h, h']
        simp_rw [hslice]
        rw [integral_const_mul,
            Measure.integral_comp_inv_smul_of_nonneg volume
              (fun z => (stdSimplex d).indicator (fun z => ∏ i : Fin d, (s * z i) ^ aTail i) z) hs.le,
            Module.finrank_fin_fun, smul_eq_mul,
            integral_indicator (measurableSet_stdSimplex d)]
        have hfactor : ∀ z : Fin d → ℝ,
            (∏ i : Fin d, (s * z i) ^ aTail i) = s ^ (∑ i : Fin d, aTail i) * ∏ i : Fin d, z i ^ aTail i := by
          intro z
          simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        simp_rw [hfactor]
        rw [integral_const_mul, pow_add]
        dsimp [I_tail]; ring
      · simp only [Set.indicator_of_notMem hu]
        have hnot : ∀ y : Fin d → ℝ, F (u, y) = 0 := by
          intro y
          have hmem : e.symm (u, y) ∉ stdSimplex (d + 1) := by
            intro h
            have hu_ge : 0 ≤ u := by have := h.1 0; simpa [e] using this
            have hu_le : u ≤ 1 := by
              have hsum := h.2
              rw [Fin.sum_univ_succ] at hsum
              have hrest : 0 ≤ ∑ i : Fin d, (e.symm (u, y)) i.succ :=
                Finset.sum_nonneg fun i _ => h.1 i.succ
              have he0 : (e.symm (u, y)) 0 = u := by simp [e]
              linarith
            exact hu ⟨lt_of_le_of_ne hu_ge hu0.symm, lt_of_le_of_ne hu_le hu1⟩
          simp [F, hmem]
        simp [hnot]
    have hae : (fun u : ℝ => ∫ y : Fin d → ℝ, F (u, y)) =ᵐ[volume]
        (Set.Ioo (0 : ℝ) 1).indicator
          (fun u => u ^ a 0 * (1 - u) ^ (d + ∑ i : Fin d, aTail i) * I_tail) := by
      have hnull : volume ({(0 : ℝ), 1} : Set ℝ) = 0 := by
        rw [Set.insert_eq]
        exact measure_union_null (measure_singleton 0) (measure_singleton 1)
      have hae_compl : ∀ᵐ u : ℝ ∂volume, u ∉ ({(0 : ℝ), 1} : Set ℝ) := by
        rw [ae_iff]
        have heq : {u : ℝ | ¬ u ∉ ({(0 : ℝ), 1} : Set ℝ)} = ({(0 : ℝ), 1} : Set ℝ) := by
          ext u; simp; tauto
        rw [heq]; exact hnull
      filter_upwards [hae_compl] with u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
      exact hinner u hu.1 hu.2
    rw [hconv, hprod_eq, integral_congr_ae hae, integral_indicator measurableSet_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_mul_const, beta_integral_nat (a 0) (d + ∑ i : Fin d, aTail i)]
    dsimp [I_tail]
    rw [ih aTail]
    have hprod_fact : (∏ i : Fin (d + 1), ((a i)! : ℝ)) = ((a 0)! : ℝ) * ∏ i : Fin d, ((aTail i)! : ℝ) := by
      rw [Fin.prod_univ_succ]
    have hsum_idx : a 0 + (d + ∑ i : Fin d, aTail i) + 1 = d + 1 + ∑ i : Fin (d + 1), a i := by
      rw [Fin.sum_univ_succ]; dsimp [aTail]; omega
    rw [hprod_fact, hsum_idx]
    have hmid : (((d + ∑ i : Fin d, aTail i)! : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hbot : (((d + 1 + ∑ i : Fin (d + 1), a i)! : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hmid, hbot]

private lemma volume_stdSimplex7 : (volume (stdSimplex 7)).toReal = (1 / 5040 : ℝ) := by
  have h := integral_stdSimplex_monomial 7 (fun _ => 0)
  simp only [pow_zero, Finset.prod_const_one, Nat.factorial_zero, Nat.cast_one, Finset.sum_const_zero,
    add_zero, integral_const, smul_eq_mul, mul_one] at h
  rw [Measure.real_def, Measure.restrict_apply_univ] at h
  rw [h]
  have h7f : ((7! : ℕ) : ℝ) = 5040 := by norm_num [Nat.factorial]
  rw [h7f]

private lemma integral_stdSimplex7_coord (k : Fin 7) :
    ∫ t in stdSimplex 7, t k = (1 / 40320 : ℝ) := by
  let a : Fin 7 → ℕ := fun i => if i = k then 1 else 0
  have h := integral_stdSimplex_monomial 7 a
  have hlhs : (fun t : Fin 7 → ℝ => ∏ i : Fin 7, t i ^ a i) = fun t => t k := by
    ext t
    rw [Finset.prod_eq_single k]
    · simp [a]
    · intro i _ hik; simp [a, hik]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hnum : (∏ i : Fin 7, ((a i)! : ℝ)) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    dsimp [a]; split_ifs <;> norm_num
  have hsum : ∑ i : Fin 7, a i = 1 := by
    simp [a]
  rw [hlhs, hnum, hsum] at h
  rw [h]
  have h8f : (((7 + 1)! : ℕ) : ℝ) = 40320 := by norm_num [Nat.factorial]
  rw [h8f]

private lemma integral_stdSimplex7_coord_mul (j k : Fin 7) :
    ∫ t in stdSimplex 7, t j * t k = if j = k then (2 / 362880 : ℝ) else (1 / 362880 : ℝ) := by
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    let a : Fin 7 → ℕ := fun i => if i = j then 2 else 0
    have h := integral_stdSimplex_monomial 7 a
    have hlhs : (fun t : Fin 7 → ℝ => ∏ i : Fin 7, t i ^ a i) = fun t => t j * t j := by
      ext t
      rw [Finset.prod_eq_single j]
      · simp [a, sq]
      · intro i _ hij; simp [a, hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hnum : (∏ i : Fin 7, ((a i)! : ℝ)) = 2 := by
      rw [Finset.prod_eq_single j]
      · simp [a]
      · intro i _ hij; simp [a, hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hsum : ∑ i : Fin 7, a i = 2 := by simp [a]
    rw [hlhs, hnum, hsum] at h
    rw [h]
    have h9f : (((7 + 2)! : ℕ) : ℝ) = 362880 := by norm_num [Nat.factorial]
    rw [h9f]
  · simp only [hjk, ↓reduceIte]
    let a : Fin 7 → ℕ := fun i => if i = j ∨ i = k then 1 else 0
    have h := integral_stdSimplex_monomial 7 a
    have hlhs : (fun t : Fin 7 → ℝ => ∏ i : Fin 7, t i ^ a i) = fun t => t j * t k := by
      ext t
      have hsplit : (Finset.univ : Finset (Fin 7)) = insert j (insert k ((Finset.univ.erase j).erase k)) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, and_true, true_iff]
        tauto
      have hj_not : j ∉ insert k ((Finset.univ.erase j).erase k) := by simp [hjk]
      have hk_not : k ∉ (Finset.univ.erase j).erase k := by simp
      rw [hsplit, Finset.prod_insert hj_not, Finset.prod_insert hk_not]
      have hrest : ∏ i ∈ (Finset.univ.erase j).erase k, t i ^ a i = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have h1 : i ≠ k := (Finset.mem_erase.mp hi).1
        have h2 : i ≠ j := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
        simp [a, h1, h2]
      rw [hrest, mul_one]
      simp [a]
    have hnum : (∏ i : Fin 7, ((a i)! : ℝ)) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      dsimp [a]; split_ifs <;> norm_num
    have hsum : ∑ i : Fin 7, a i = 2 := by
      have : a = (fun i => if i = j then 1 else 0) + (fun i => if i = k then 1 else 0) := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [a, hjk]
        · by_cases hik : i = k <;> simp [a, hij, hik, Ne.symm hjk]
      rw [this]; simp [Finset.sum_add_distrib]
    rw [hlhs, hnum, hsum] at h
    rw [h]
    have h9f : (((7 + 2)! : ℕ) : ℝ) = 362880 := by norm_num [Nat.factorial]
    rw [h9f]

/-- Barycentric weights `bary7 t : Fin 8 → ℝ` on `stdSimplex 7`. -/
def bary7 (t : Fin 7 → ℝ) : Fin 8 → ℝ :=
  Fin.cons (1 - ∑ k : Fin 7, t k) t

private lemma integral_bary7_mul (i j : Fin 8) :
    ∫ t in stdSimplex 7, bary7 t i * bary7 t j =
      if i = j then (2 / 362880 : ℝ) else (1 / 362880 : ℝ) := by
  have hint_const : IntegrableOn (fun _ : Fin 7 → ℝ => (1 : ℝ)) (stdSimplex 7) :=
    continuousOn_const.integrableOn_compact (isCompact_stdSimplex 7)
  have hint_c : ∀ k : Fin 7, IntegrableOn (fun t : Fin 7 → ℝ => t k) (stdSimplex 7) := fun k =>
    (continuous_apply k).continuousOn.integrableOn_compact (isCompact_stdSimplex 7)
  have hint_cc : ∀ a b : Fin 7, IntegrableOn (fun t : Fin 7 → ℝ => t a * t b) (stdSimplex 7) := fun a b =>
    ((continuous_apply a).mul (continuous_apply b)).continuousOn.integrableOn_compact (isCompact_stdSimplex 7)
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · -- `(0, 0)`
    simp only [↓reduceIte, bary7, Fin.cons_zero]
    have hexp : ∀ t : Fin 7 → ℝ, (1 - ∑ k : Fin 7, t k) * (1 - ∑ k : Fin 7, t k) =
        (1 : ℝ) - 2 * (∑ k : Fin 7, t k) + ∑ a : Fin 7, ∑ b : Fin 7, t a * t b := fun t => by
      rw [← Finset.sum_mul_sum]; ring
    simp_rw [hexp]
    have hint_s1 : IntegrableOn (fun t : Fin 7 → ℝ => 2 * ∑ k : Fin 7, t k) (stdSimplex 7) :=
      (integrable_finset_sum' _ fun k _ => hint_c k).const_mul 2
    have hint_s2 : IntegrableOn (fun t : Fin 7 → ℝ => ∑ a : Fin 7, ∑ b : Fin 7, t a * t b) (stdSimplex 7) :=
      integrable_finset_sum' _ fun a _ => integrable_finset_sum' _ fun b _ => hint_cc a b
    have hint_12 : IntegrableOn (fun t : Fin 7 → ℝ => (1 : ℝ) - 2 * ∑ k : Fin 7, t k) (stdSimplex 7) :=
      hint_const.sub hint_s1
    have hsplit_int :
        (∫ t in stdSimplex 7, ((1 : ℝ) - 2 * ∑ k : Fin 7, t k) + ∑ a : Fin 7, ∑ b : Fin 7, t a * t b) =
        (∫ t in stdSimplex 7, (1 : ℝ)) - (∫ t in stdSimplex 7, 2 * ∑ k : Fin 7, t k) +
        (∫ t in stdSimplex 7, ∑ a : Fin 7, ∑ b : Fin 7, t a * t b) := by
      rw [integral_add hint_12 hint_s2, integral_sub hint_const hint_s1]
    rw [hsplit_int,
        integral_const_mul, integral_finset_sum' _ fun k _ => hint_c k,
        integral_finset_sum' _ fun a _ => integrable_finset_sum' _ fun b _ => hint_cc a b]
    simp_rw [integral_finset_sum' _ fun b _ => hint_cc _ b,
             integral_stdSimplex7_coord, integral_stdSimplex7_coord_mul]
    have h1 : ∫ _t in stdSimplex 7, (1 : ℝ) = (1 / 5040 : ℝ) := by
      rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul, mul_one]
      exact volume_stdSimplex7
    rw [h1]
    simp [Fin.sum_univ_succ]
    norm_num
  · -- `(0, b.succ)`
    simp only [(Fin.succ_ne_zero b).symm, ↓reduceIte, bary7, Fin.cons_zero, Fin.cons_succ]
    have hexp : ∀ t : Fin 7 → ℝ, (1 - ∑ k : Fin 7, t k) * t b = t b - ∑ k : Fin 7, t k * t b := fun t => by
      rw [sub_mul, one_mul, Finset.sum_mul]
    simp_rw [hexp]
    rw [integral_sub (hint_c b) (integrable_finset_sum' _ fun k _ => hint_cc k b),
        integral_stdSimplex7_coord, integral_finset_sum' _ fun k _ => hint_cc k b]
    simp_rw [integral_stdSimplex7_coord_mul]
    fin_cases b <;> simp [Fin.sum_univ_succ] <;> norm_num
  · -- `(a.succ, 0)`
    simp only [Fin.succ_ne_zero, ↓reduceIte, bary7, Fin.cons_zero, Fin.cons_succ]
    have hexp : ∀ t : Fin 7 → ℝ, t a * (1 - ∑ k : Fin 7, t k) = t a - ∑ k : Fin 7, t a * t k := fun t => by
      rw [mul_sub, mul_one, Finset.mul_sum]
    simp_rw [hexp]
    rw [integral_sub (hint_c a) (integrable_finset_sum' _ fun k _ => hint_cc a k),
        integral_stdSimplex7_coord, integral_finset_sum' _ fun k _ => hint_cc a k]
    simp_rw [integral_stdSimplex7_coord_mul]
    fin_cases a <;> simp [Fin.sum_univ_succ] <;> norm_num
  · -- `(a.succ, b.succ)`
    simp only [Fin.succ_inj, bary7, Fin.cons_succ]
    exact integral_stdSimplex7_coord_mul a b

/-- Edge matrix `M` of an 8-vertex 7-simplex `v : Fin 8 → E 7`: column `k` is `v (k + 1) - v 0`. -/
def edgeMat7 (v : Fin 8 → E 7) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun r k => (v k.succ - v 0) r

/-- Affine parameterization of the 7-simplex spanned by `v : Fin 8 → E 7`. -/
def affineMap7 (v : Fin 8 → E 7) (t : Fin 7 → ℝ) : E 7 :=
  v 0 + ∑ k : Fin 7, t k • (v k.succ - v 0)

/-- The closed affine 7-simplex `T(v) = conv(v_0, ..., v_7)`. -/
def affineSimplex7 (v : Fin 8 → E 7) : Set (E 7) :=
  affineMap7 v '' stdSimplex 7

private lemma affineMap7_eq_bary (v : Fin 8 → E 7) (t : Fin 7 → ℝ) :
    affineMap7 v t = ∑ i : Fin 8, bary7 t i • v i := by
  rw [Fin.sum_univ_succ]
  simp only [bary7, Fin.cons_zero, Fin.cons_succ, affineMap7, sub_smul, one_smul,
    Finset.sum_smul, smul_sub, Finset.sum_sub_distrib]
  abel

private lemma affineMap7_eq_toLp (v : Fin 8 → E 7) (t : Fin 7 → ℝ) :
    affineMap7 v t = v 0 + WithLp.toLp 2 (Matrix.mulVec (edgeMat7 v) t) := by
  ext r
  simp only [affineMap7, PiLp.add_apply, Matrix.mulVec, dotProduct, edgeMat7, Matrix.of_apply]
  rw [e7_sum_ofLp]
  congr 1
  refine Finset.sum_congr rfl fun k _ => by
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring

private lemma affineMap7_injective {v : Fin 8 → E 7} (hdet : (edgeMat7 v).det ≠ 0) :
    Function.Injective (affineMap7 v) := by
  intro t1 t2 h
  rw [affineMap7_eq_toLp, affineMap7_eq_toLp] at h
  have h2 : Matrix.mulVec (edgeMat7 v) t1 = Matrix.mulVec (edgeMat7 v) t2 :=
    (WithLp.equiv 2 (Fin 7 → ℝ)).symm.injective (add_left_cancel h)
  have hu : IsUnit (edgeMat7 v).det := isUnit_iff_ne_zero.mpr hdet
  calc t1 = Matrix.mulVec ((edgeMat7 v)⁻¹ * edgeMat7 v) t1 := by rw [Matrix.nonsing_inv_mul _ hu]; simp
    _ = Matrix.mulVec (edgeMat7 v)⁻¹ (Matrix.mulVec (edgeMat7 v) t1) := by rw [Matrix.mulVec_mulVec]
    _ = Matrix.mulVec (edgeMat7 v)⁻¹ (Matrix.mulVec (edgeMat7 v) t2) := by rw [h2]
    _ = Matrix.mulVec ((edgeMat7 v)⁻¹ * edgeMat7 v) t2 := by rw [← Matrix.mulVec_mulVec]
    _ = t2 := by rw [Matrix.nonsing_inv_mul _ hu]; simp

private lemma integral_affineSimplex7 {v : Fin 8 → E 7} (hdet : (edgeMat7 v).det ≠ 0)
    (f : E 7 → ℝ) :
    ∫ x in affineSimplex7 v, f x =
      |(edgeMat7 v).det| * ∫ t in stdSimplex 7, f (affineMap7 v t) := by
  let L : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ) := (Matrix.toLin' (edgeMat7 v)).toContinuousLinearMap
  have hL_inj : Function.Injective L := by
    intro t1 t2 h
    have hu : IsUnit (edgeMat7 v).det := isUnit_iff_ne_zero.mpr hdet
    have hmv : Matrix.mulVec (edgeMat7 v) t1 = Matrix.mulVec (edgeMat7 v) t2 := h
    calc t1 = Matrix.mulVec ((edgeMat7 v)⁻¹ * edgeMat7 v) t1 := by rw [Matrix.nonsing_inv_mul _ hu]; simp
      _ = Matrix.mulVec (edgeMat7 v)⁻¹ (Matrix.mulVec (edgeMat7 v) t1) := by rw [Matrix.mulVec_mulVec]
      _ = Matrix.mulVec (edgeMat7 v)⁻¹ (Matrix.mulVec (edgeMat7 v) t2) := by rw [hmv]
      _ = Matrix.mulVec ((edgeMat7 v)⁻¹ * edgeMat7 v) t2 := by rw [← Matrix.mulVec_mulVec]
      _ = t2 := by rw [Matrix.nonsing_inv_mul _ hu]; simp
  let shiftToLp : (Fin 7 → ℝ) → E 7 := fun y => v 0 + WithLp.toLp 2 y
  have hmp_shift : MeasurePreserving shiftToLp volume volume :=
    (measurePreserving_add_left volume (v 0)).comp (PiLp.volume_preserving_toLp (Fin 7))
  have hemb_shift : MeasurableEmbedding shiftToLp :=
    (Homeomorph.addLeft (v 0)).measurableEmbedding.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 7 => ℝ)).symm.toHomeomorph.measurableEmbedding
  have himg_eq : affineSimplex7 v = shiftToLp '' (L '' stdSimplex 7) := by
    ext x
    simp only [affineSimplex7, Set.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨L t, ⟨t, ht, rfl⟩, (affineMap7_eq_toLp v t).symm⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, affineMap7_eq_toLp v t⟩
  rw [himg_eq, hmp_shift.setIntegral_image_emb hemb_shift,
      integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_stdSimplex 7)
        (fun t _ => L.hasFDerivAt.hasFDerivWithinAt) hL_inj.injOn]
  simp only [smul_eq_mul]
  rw [integral_const_mul]
  have hdetL : L.det = (edgeMat7 v).det := by
    change LinearMap.det (Matrix.toLin' (edgeMat7 v)) = (edgeMat7 v).det
    exact LinearMap.det_toLin' (edgeMat7 v)
  rw [hdetL]
  congr 1
  refine setIntegral_congr_fun (measurableSet_stdSimplex 7) fun t _ => ?_
  rw [affineMap7_eq_toLp]; rfl

private lemma volume_affineSimplex7 {v : Fin 8 → E 7} (hdet : (edgeMat7 v).det ≠ 0) :
    (volume (affineSimplex7 v)).toReal = |(edgeMat7 v).det| / 5040 := by
  have h := integral_affineSimplex7 hdet (fun _ => (1 : ℝ))
  simp only [integral_const, smul_eq_mul, mul_one] at h
  rw [Measure.real_def, Measure.restrict_apply_univ, Measure.real_def, Measure.restrict_apply_univ] at h
  rw [h, volume_stdSimplex7]
  ring

private lemma secondMoment_affineSimplex7 {v : Fin 8 → E 7} (hdet : (edgeMat7 v).det ≠ 0) :
    ∫ x in affineSimplex7 v, ‖x‖ ^ 2 =
      (|(edgeMat7 v).det| / 5040 / 72) * ((∑ i : Fin 8, ‖v i‖ ^ 2) + ‖∑ i : Fin 8, v i‖ ^ 2) := by
  rw [integral_affineSimplex7 hdet (fun x => ‖x‖ ^ 2)]
  have hexp : ∀ t : Fin 7 → ℝ, ‖affineMap7 v t‖ ^ 2 =
      ∑ i : Fin 8, ∑ j : Fin 8, (bary7 t i * bary7 t j) * ⟪v i, v j⟫ := fun t => by
    rw [affineMap7_eq_bary, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right]; simp [mul_assoc]
  simp_rw [hexp]
  have hint : ∀ i j : Fin 8,
      IntegrableOn (fun t : Fin 7 → ℝ => (bary7 t i * bary7 t j) * ⟪v i, v j⟫) (stdSimplex 7) := by
    intro i j
    have hc : Continuous (fun t : Fin 7 → ℝ => bary7 t i) := by
      refine Fin.cases ?_ (fun k => ?_) i
      · exact continuous_const.sub (continuous_finset_sum' Finset.univ fun k _ => continuous_apply k)
      · exact continuous_apply k
    have hc' : Continuous (fun t : Fin 7 → ℝ => bary7 t j) := by
      refine Fin.cases ?_ (fun k => ?_) j
      · exact continuous_const.sub (continuous_finset_sum' Finset.univ fun k _ => continuous_apply k)
      · exact continuous_apply k
    exact ((hc.mul hc').mul continuous_const).continuousOn.integrableOn_compact (isCompact_stdSimplex 7)
  rw [integral_finset_sum' _ fun i _ => integrable_finset_sum' _ fun j _ => hint i j]
  simp_rw [integral_finset_sum' _ fun j _ => hint _ j, integral_mul_const, integral_bary7_mul]
  have hsum_eq : (∑ i : Fin 8, ∑ j : Fin 8, (if i = j then (2 / 362880 : ℝ) else (1 / 362880 : ℝ)) * ⟪v i, v j⟫) =
      (1 / 362880 : ℝ) * ((∑ i : Fin 8, ‖v i‖ ^ 2) + ‖∑ i : Fin 8, v i‖ ^ 2) := by
    have hnorm_sum : ‖∑ i : Fin 8, v i‖ ^ 2 = ∑ i : Fin 8, ∑ j : Fin 8, ⟪v i, v j⟫ := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ => inner_sum _ _ _
    have hterm : ∀ i j : Fin 8,
        (if i = j then (2 / 362880 : ℝ) else (1 / 362880 : ℝ)) * ⟪v i, v j⟫ =
        (1 / 362880 : ℝ) * (if i = j then ‖v i‖ ^ 2 else 0) + (1 / 362880 : ℝ) * ⟪v i, v j⟫ := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdiag : ∑ i : Fin 8, ∑ j : Fin 8, (if i = j then ‖v i‖ ^ 2 else (0 : ℝ)) = ∑ i : Fin 8, ‖v i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hdiag, hnorm_sum]
    ring
  rw [hsum_eq]
  ring

-- ============================================================================
-- Part II.4: Determinant-Free Binary Edge-Bisection & Exact 70-Simplex Proof
-- ============================================================================

private lemma det_edgeMat7_update (v : Fin 8 → E 7) {i j : Fin 8} (hij : i ≠ j) (t : ℝ) :
    let w : E 7 := (1 - t) • v i + t • v j
    (edgeMat7 (Function.update v j w)).det = t * (edgeMat7 v).det := by
  dsimp only
  revert hij
  refine Fin.cases ?_ (fun jk => ?_) j
  · -- `j = 0`, so `i = im.succ`
    intro hij
    obtain ⟨im, him⟩ : ∃ im : Fin 7, i = im.succ := by
      revert hij
      refine Fin.cases ?_ (fun m _ => ⟨m, rfl⟩) i
      intro h; exact absurd rfl h
    subst him
    let w : E 7 := (1 - t) • v im.succ + t • v 0
    change (edgeMat7 (Function.update v 0 w)).det = t * (edgeMat7 v).det
    let B : Matrix (Fin 7) (Fin 7) ℝ :=
      Matrix.of fun r c => if r = im then (if c = im then t else -(1 - t)) else if c = r then 1 else 0
    have hmul : edgeMat7 (Function.update v 0 w) = edgeMat7 v * B := by
      ext r c
      simp only [edgeMat7, Matrix.of_apply, Matrix.mul_apply, Function.update_self,
        Function.update_of_ne (Fin.succ_ne_zero c)]
      have hw_diff : v c.succ - w = (v c.succ - v 0) - (1 - t) • (v im.succ - v 0) := by
        dsimp [w]; module
      rw [hw_diff]
      by_cases hcm : c = im
      · subst hcm
        rw [Finset.sum_eq_single c]
        · simp only [B, Matrix.of_apply, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        · intro k _ hkc; simp [B, hkc, Ne.symm hkc]
        · intro hc; exact absurd (Finset.mem_univ c) hc
      · have hsplit : ∑ k : Fin 7, (v k.succ - v 0) r * B k c =
            (v im.succ - v 0) r * B im c + (v c.succ - v 0) r * B c c := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ im),
              Finset.sum_eq_single c]
          · intro k hk hkc
            have hkm : k ≠ im := (Finset.mem_erase.mp hk).1
            simp [B, hkm, Ne.symm hkc]
          · intro hc; exfalso; exact hc (Finset.mem_erase.mpr ⟨hcm, Finset.mem_univ c⟩)
        rw [hsplit]
        simp only [B, Matrix.of_apply, ↓reduceIte, hcm, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul]
        ring
    have hdetB : B.det = t := by
      rw [Matrix.det_apply]
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 7))]
      · simp only [Equiv.Perm.sign_one, Equiv.Perm.coe_one, id_eq]
        rw [Finset.prod_eq_single im]
        · simp [B]
        · intro r _ hrm; simp [B, hrm]
        · intro hm; exact absurd (Finset.mem_univ im) hm
      · intro σ _ hσ1
        have hex : ∃ r : Fin 7, r ≠ im ∧ σ r ≠ r := by
          by_contra hall
          push Not at hall
          apply hσ1
          apply Equiv.ext; intro r
          by_cases hrm : r = im
          · subst hrm
            by_contra hne
            have h1 := hall (σ r) hne
            exact hne (σ.injective h1)
          · exact hall r hrm
        obtain ⟨r, hrm, hσr⟩ := hex
        have hzero : ∏ k : Fin 7, B (σ k) k = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm r)) ?_
          simp only [Equiv.apply_symm_apply]
          have hne : σ.symm r ≠ r := fun h => hσr (by simpa using congrArg σ h.symm)
          simp [B, hrm, hne]
        rw [hzero, smul_zero]
      · intro h1; exact absurd (Finset.mem_univ 1) h1
    rw [hmul, Matrix.det_mul, hdetB, mul_comm]
  · -- `j = jk.succ`
    intro hij
    let w : E 7 := (1 - t) • v i + t • v jk.succ
    change (edgeMat7 (Function.update v jk.succ w)).det = t * (edgeMat7 v).det
    let B : Matrix (Fin 7) (Fin 7) ℝ :=
      Matrix.of fun r c =>
        if c = jk then (if r = jk then t else if i = r.succ then 1 - t else 0)
        else if r = c then 1 else 0
    have hmul : edgeMat7 (Function.update v jk.succ w) = edgeMat7 v * B := by
      ext r c
      simp only [edgeMat7, Matrix.of_apply, Matrix.mul_apply,
        Function.update_of_ne (Fin.succ_ne_zero jk).symm]
      by_cases hck : c = jk
      · subst hck
        simp only [Function.update_self]
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨im, rfl⟩
        · -- `i = 0`
          have hw_diff : w - v 0 = t • (v c.succ - v 0) := by dsimp [w]; module
          rw [hw_diff, Finset.sum_eq_single c]
          · simp only [B, Matrix.of_apply, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]; ring
          · intro k _ hkc
            simp [B, hkc, (Fin.succ_ne_zero k).symm]
          · intro hc; exact absurd (Finset.mem_univ c) hc
        · -- `i = im.succ`, `im ≠ c`
          have himc : im ≠ c := fun h => hij (by rw [h])
          have hw_diff : w - v 0 = (1 - t) • (v im.succ - v 0) + t • (v c.succ - v 0) := by
            dsimp [w]; module
          rw [hw_diff]
          have hsplit : ∑ k : Fin 7, (v k.succ - v 0) r * B k c =
              (v im.succ - v 0) r * B im c + (v c.succ - v 0) r * B c c := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ im), Finset.sum_eq_single c]
            · intro k hk hkc
              have hkm : k ≠ im := (Finset.mem_erase.mp hk).1
              simp [B, hkc, Fin.succ_inj, Ne.symm hkm]
            · intro hc; exfalso; exact hc (Finset.mem_erase.mpr ⟨himc.symm, Finset.mem_univ c⟩)
          rw [hsplit]
          simp only [B, Matrix.of_apply, ↓reduceIte, himc, Fin.succ_inj, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul]
          ring
      · simp only [Function.update_of_ne (fun h => hck (Fin.succ_inj.mp h))]
        rw [Finset.sum_eq_single c]
        · simp [B, hck]
        · intro k _ hkc; simp [B, hck, hkc]
        · intro hc; exact absurd (Finset.mem_univ c) hc
    have hdetB : B.det = t := by
      rw [Matrix.det_apply]
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 7))]
      · simp only [Equiv.Perm.sign_one, Equiv.Perm.coe_one, id_eq]
        rw [Finset.prod_eq_single jk]
        · simp [B]
        · intro r _ hrk; simp [B, hrk]
        · intro hk; exact absurd (Finset.mem_univ jk) hk
      · intro σ _ hσ1
        have hex : ∃ c : Fin 7, c ≠ jk ∧ σ c ≠ c := by
          by_contra hall
          push Not at hall
          apply hσ1
          apply Equiv.ext; intro c
          by_cases hck : c = jk
          · subst hck
            by_contra hne
            have h1 := hall (σ c) hne
            exact hne (σ.injective h1)
          · exact hall c hck
        obtain ⟨c, hck, hσc⟩ := hex
        have hzero : ∏ k : Fin 7, B (σ k) k = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
          simp [B, hck, hσc]
        rw [hzero, smul_zero]
      · intro h1; exact absurd (Finset.mem_univ 1) h1
    rw [hmul, Matrix.det_mul, hdetB, mul_comm]

private lemma volume_affineMap7_hyperplane {v : Fin 8 → E 7} (hdet : (edgeMat7 v).det ≠ 0)
    (a : Fin 8 → ℝ) (ha : ∃ i j : Fin 8, a i ≠ a j) :
    volume (affineMap7 v '' {t ∈ stdSimplex 7 | (∑ k : Fin 8, a k * bary7 t k) = 0}) = 0 := by
  let shiftToLp : (Fin 7 → ℝ) → E 7 := fun y => v 0 + WithLp.toLp 2 y
  have hmp_shift : MeasurePreserving shiftToLp volume volume :=
    (measurePreserving_add_left volume (v 0)).comp (PiLp.volume_preserving_toLp (Fin 7))
  let L : (Fin 7 → ℝ) ≃L[ℝ] (Fin 7 → ℝ) :=
    (LinearEquiv.ofBijective (Matrix.toLin' (edgeMat7 v))
      (Function.bijective_iff_has_inverse.mpr
        ⟨Matrix.toLin' (edgeMat7 v)⁻¹,
         fun x => by
           have hu := isUnit_iff_ne_zero.mpr hdet
           simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu],
         fun x => by
           have hu := isUnit_iff_ne_zero.mpr hdet
           simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu]⟩)).toContinuousLinearEquiv
  let S : Set (Fin 7 → ℝ) := {t | (∑ k : Fin 8, a k * bary7 t k) = 0}
  have hS_null : volume S = 0 := by
    let c : Fin 7 → ℝ := fun k => a k.succ - a 0
    have hc_ne : c ≠ 0 := by
      intro h0
      obtain ⟨i, j, hij⟩ := ha
      have ha_eq : ∀ k : Fin 8, a k = a 0 := fun k => by
        refine Fin.cases rfl (fun m => ?_) k
        have := congrFun h0 m
        dsimp [c] at this; linarith
      exact hij ((ha_eq i).trans (ha_eq j).symm)
    let cE : E 7 := WithLp.toLp 2 c
    have hcE : cE ≠ 0 := fun h => hc_ne (by ext k; exact congrArg (fun u : E 7 => u k) h)
    have hpre : S = (WithLp.toLp 2) ⁻¹' {x : E 7 | ⟪x, cE⟫ = -a 0} := by
      ext t
      simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, PiLp.inner_apply, cE]
      rw [Fin.sum_univ_succ]
      simp only [bary7, Fin.cons_zero, Fin.cons_succ]
      have hdot : (∑ k : Fin 7, inner ℝ (t k) (c k)) = ∑ k : Fin 7, (a k.succ - a 0) * t k := by
        refine Finset.sum_congr rfl fun k _ => by simp [c, mul_comm]
      rw [hdot]
      have halg : a 0 * (1 - ∑ k : Fin 7, t k) + ∑ k : Fin 7, a k.succ * t k =
          a 0 + ∑ k : Fin 7, (a k.succ - a 0) * t k := by
        rw [mul_sub, mul_one, Finset.mul_sum]
        have : ∑ k : Fin 7, (a k.succ - a 0) * t k =
            (∑ k : Fin 7, a k.succ * t k) - ∑ k : Fin 7, a 0 * t k := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
        linarith
      rw [halg]
      constructor <;> intro h <;> linarith
    have hmeasH : MeasurableSet {x : E 7 | ⟪x, cE⟫ = -a 0} :=
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
    rw [hpre, (PiLp.volume_preserving_toLp (Fin 7)).measure_preimage hmeasH.nullMeasurableSet]
    exact volume_hyperplane hcE (-a 0)
  have hsub : affineMap7 v '' {t ∈ stdSimplex 7 | (∑ k : Fin 8, a k * bary7 t k) = 0} ⊆
      shiftToLp '' (L '' S) := by
    rintro _ ⟨t, ⟨_, htS⟩, rfl⟩
    exact ⟨L t, ⟨t, htS, rfl⟩, (affineMap7_eq_toLp v t).symm⟩
  refine measure_mono_null hsub ?_
  have hLS_null : volume (L '' S) = 0 := by
    rw [Measure.addHaar_image_continuousLinearEquiv, hS_null, mul_zero]
  have hmeas_S : MeasurableSet S :=
    (isClosed_eq (continuous_finset_sum' Finset.univ fun k _ => continuous_const.mul (by
      refine Fin.cases ?_ (fun m => continuous_apply m) k
      exact continuous_const.sub (continuous_finset_sum' Finset.univ fun m _ => continuous_apply m)))
      continuous_const).measurableSet
  have hmeas_LS : MeasurableSet (L '' S) := L.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hmeas_S
  have hshift_eq : volume (shiftToLp '' (L '' S)) = volume (L '' S) := by
    have hpre_eq : shiftToLp ⁻¹' (shiftToLp '' (L '' S)) = L '' S :=
      Set.preimage_image_eq _ (fun a b h => (WithLp.equiv 2 (Fin 7 → ℝ)).symm.injective (add_left_cancel h))
    have hm_img : MeasurableSet (shiftToLp '' (L '' S)) :=
      ((Homeomorph.addLeft (v 0)).measurableEmbedding.comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 7 => ℝ)).symm.toHomeomorph.measurableEmbedding).measurableSet_image.mpr hmeas_LS
    have h1 := hmp_shift.measure_preimage hm_img.nullMeasurableSet
    rw [hpre_eq] at h1
    exact h1.symm
  rw [hshift_eq, hLS_null]

/-- Determinant-free binary edge-bisection partition of an affine 7-simplex `T(v)` along
    an edge `(i, j)` at parameter `t ∈ (0, 1)`. -/
private lemma simplex_edge_bisect {v : Fin 8 → E 7} (hdet : (edgeMat7 v).det ≠ 0)
    {i j : Fin 8} (hij : i ≠ j) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let w : E 7 := (1 - t) • v i + t • v j
    let v1 := Function.update v j w
    let v2 := Function.update v i w
    (edgeMat7 v1).det = t * (edgeMat7 v).det ∧
    (edgeMat7 v2).det = (1 - t) * (edgeMat7 v).det ∧
    affineSimplex7 v = affineSimplex7 v1 ∪ affineSimplex7 v2 ∧
    volume (affineSimplex7 v1 ∩ affineSimplex7 v2) = 0 := by
  intro w v1 v2
  have hdet1 : (edgeMat7 v1).det = t * (edgeMat7 v).det := det_edgeMat7_update v hij t
  have hdet2 : (edgeMat7 v2).det = (1 - t) * (edgeMat7 v).det := by
    have hw_sym : w = (1 - (1 - t)) • v j + (1 - t) • v i := by dsimp [w]; module
    have hv2_eq : v2 = Function.update v i ((1 - (1 - t)) • v j + (1 - t) • v i) := by
      dsimp [v2]; rw [hw_sym]
    rw [hv2_eq]
    exact det_edgeMat7_update v hij.symm (1 - t)
  -- Helper: barycentric coordinates uniquely determine a point in `affineSimplex7 v`
  have hbary_sum : ∀ u : Fin 7 → ℝ, ∑ k : Fin 8, bary7 u k = 1 := fun u => by
    rw [Fin.sum_univ_succ]; simp [bary7]
  have hmem_simplex_iff : ∀ (u : Fin 8 → E 7) (x : E 7),
      x ∈ affineSimplex7 u ↔ ∃ c : Fin 8 → ℝ, (∀ k, 0 ≤ c k) ∧ (∑ k, c k = 1) ∧ ∑ k, c k • u k = x := by
    intro u x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨bary7 p, ?_, hbary_sum p, (affineMap7_eq_bary u p).symm⟩
      intro k
      refine Fin.cases ?_ (fun m => hp.1 m) k
      simp [bary7]; linarith [hp.2]
    · rintro ⟨c, hc0, hcsum, hcx⟩
      let p : Fin 7 → ℝ := fun m => c m.succ
      have hp : p ∈ stdSimplex 7 := by
        refine ⟨fun m => hc0 m.succ, ?_⟩
        have h0 := hc0 0
        rw [Fin.sum_univ_succ] at hcsum
        linarith
      refine ⟨p, hp, ?_⟩
      rw [affineMap7_eq_bary]
      have hb : bary7 p = c := by
        ext k
        refine Fin.cases ?_ (fun m => rfl) k
        simp only [bary7, Fin.cons_zero, p]
        rw [Fin.sum_univ_succ] at hcsum
        linarith
      rw [hb]; exact hcx
  -- Convert weights on `v1` (resp. `v2`) to weights on `v`
  have hv1_to_v : ∀ c : Fin 8 → ℝ,
      ∑ k : Fin 8, c k • v1 k =
        ∑ k : Fin 8, (if k = i then c i + (1 - t) * c j else if k = j then t * c j else c k) • v k := by
    intro c
    have hsplit : ∀ f : Fin 8 → E 7, ∑ k : Fin 8, f k =
        f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := fun f => by
      rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),
          ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      abel
    rw [hsplit, hsplit]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, c k • v1 k =
        ∑ k ∈ (Finset.univ.erase i).erase j,
          (if k = i then c i + (1 - t) * c j else if k = j then t * c j else c k) • v k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
      simp [v1, hki, hkj]
    rw [hrest]
    simp only [v1, Function.update_of_ne hij, Function.update_self, ↓reduceIte, hij.symm]
    dsimp [w]; module
  have hv2_to_v : ∀ c : Fin 8 → ℝ,
      ∑ k : Fin 8, c k • v2 k =
        ∑ k : Fin 8, (if k = i then (1 - t) * c i else if k = j then c j + t * c i else c k) • v k := by
    intro c
    have hsplit : ∀ f : Fin 8 → E 7, ∑ k : Fin 8, f k =
        f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := fun f => by
      rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),
          ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      abel
    rw [hsplit, hsplit]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, c k • v2 k =
        ∑ k ∈ (Finset.univ.erase i).erase j,
          (if k = i then (1 - t) * c i else if k = j then c j + t * c i else c k) • v k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
      simp [v2, hki, hkj]
    rw [hrest]
    simp only [v2, Function.update_self, Function.update_of_ne hij.symm, ↓reduceIte, hij.symm]
    dsimp [w]; module
  have hunion : affineSimplex7 v = affineSimplex7 v1 ∪ affineSimplex7 v2 := by
    ext x
    simp only [Set.mem_union, hmem_simplex_iff]
    constructor
    · rintro ⟨c, hc0, hcsum, rfl⟩
      by_cases hcmp : (1 - t) * c j ≤ t * c i
      · left
        let d : Fin 8 → ℝ := fun k =>
          if k = i then c i - ((1 - t) / t) * c j else if k = j then c j / t else c k
        refine ⟨d, ?_, ?_, ?_⟩
        · intro k
          dsimp [d]
          split_ifs
          · have h1 : ((1 - t) / t) * c j ≤ c i := by
              rw [div_mul_eq_mul_div, div_le_iff₀ ht0]; linarith
            linarith
          · exact div_nonneg (hc0 j) ht0.le
          · exact hc0 k
        · have hsplit : ∀ f : Fin 8 → ℝ, ∑ k : Fin 8, f k =
              f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := fun f => by
            rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),
                ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
            ring
          rw [hsplit d, ← hcsum, hsplit c]
          have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, d k =
              ∑ k ∈ (Finset.univ.erase i).erase j, c k := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
            simp [d, hki, hkj]
          rw [hrest]
          simp only [d, ↓reduceIte, hij.symm]
          field_simp [ht0.ne']; ring
        · rw [hv1_to_v d]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          by_cases hki : k = i
          · subst hki; simp only [d, ↓reduceIte, hij.symm]; field_simp [ht0.ne']; ring
          · by_cases hkj : k = j
            · subst hkj; simp only [d, ↓reduceIte, hki]; field_simp [ht0.ne']
            · simp [d, hki, hkj]
      · right
        have hcmp' : t * c i ≤ (1 - t) * c j := le_of_not_ge hcmp
        have h1mt : 0 < 1 - t := by linarith
        let d : Fin 8 → ℝ := fun k =>
          if k = i then c i / (1 - t) else if k = j then c j - (t / (1 - t)) * c i else c k
        refine ⟨d, ?_, ?_, ?_⟩
        · intro k
          dsimp [d]
          split_ifs
          · exact div_nonneg (hc0 i) h1mt.le
          · have h1 : (t / (1 - t)) * c i ≤ c j := by
              rw [div_mul_eq_mul_div, div_le_iff₀ h1mt]; linarith
            linarith
          · exact hc0 k
        · have hsplit : ∀ f : Fin 8 → ℝ, ∑ k : Fin 8, f k =
              f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := fun f => by
            rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),
                ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
            ring
          rw [hsplit d, ← hcsum, hsplit c]
          have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, d k =
              ∑ k ∈ (Finset.univ.erase i).erase j, c k := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
            simp [d, hki, hkj]
          rw [hrest]
          simp only [d, ↓reduceIte, hij.symm]
          field_simp [h1mt.ne']; ring
        · rw [hv2_to_v d]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          by_cases hki : k = i
          · subst hki; simp only [d, ↓reduceIte]; field_simp [h1mt.ne']
          · by_cases hkj : k = j
            · subst hkj; simp only [d, ↓reduceIte, hki]; field_simp [h1mt.ne']; ring
            · simp [d, hki, hkj]
    · rintro (⟨c, hc0, hcsum, rfl⟩ | ⟨c, hc0, hcsum, rfl⟩)
      · let d : Fin 8 → ℝ := fun k =>
          if k = i then c i + (1 - t) * c j else if k = j then t * c j else c k
        refine ⟨d, ?_, ?_, (hv1_to_v c).symm⟩
        · intro k; dsimp [d]; split_ifs
          · have := hc0 i; have := hc0 j; nlinarith
          · exact mul_nonneg ht0.le (hc0 j)
          · exact hc0 k
        · have hsplit : ∀ f : Fin 8 → ℝ, ∑ k : Fin 8, f k =
              f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := fun f => by
            rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),
                ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
            ring
          rw [hsplit d, ← hcsum, hsplit c]
          have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, d k =
              ∑ k ∈ (Finset.univ.erase i).erase j, c k := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
            simp [d, hki, hkj]
          rw [hrest]; simp only [d, ↓reduceIte, hij.symm]; ring
      · let d : Fin 8 → ℝ := fun k =>
          if k = i then (1 - t) * c i else if k = j then c j + t * c i else c k
        refine ⟨d, ?_, ?_, (hv2_to_v c).symm⟩
        · intro k; dsimp [d]; split_ifs
          · have := hc0 i; nlinarith
          · have := hc0 i; have := hc0 j; nlinarith
          · exact hc0 k
        · have hsplit : ∀ f : Fin 8 → ℝ, ∑ k : Fin 8, f k =
              f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := fun f => by
            rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),
                ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
            ring
          rw [hsplit d, ← hcsum, hsplit c]
          have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, d k =
              ∑ k ∈ (Finset.univ.erase i).erase j, c k := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
            simp [d, hki, hkj]
          rw [hrest]; simp only [d, ↓reduceIte, hij.symm]; ring
  have hinter : volume (affineSimplex7 v1 ∩ affineSimplex7 v2) = 0 := by
    let a : Fin 8 → ℝ := fun k => if k = i then t else if k = j then -(1 - t) else 0
    have ha_ne : ∃ p q : Fin 8, a p ≠ a q := ⟨i, j, by simp [a, hij.symm]; linarith⟩
    refine measure_mono_null ?_ (volume_affineMap7_hyperplane hdet a ha_ne)
    rintro x ⟨hx1, hx2⟩
    rw [hmem_simplex_iff] at hx1 hx2
    obtain ⟨c1, hc1_0, hc1_sum, h1⟩ := hx1
    obtain ⟨c2, hc2_0, hc2_sum, h2⟩ := hx2
    let d1 : Fin 8 → ℝ := fun k =>
      if k = i then c1 i + (1 - t) * c1 j else if k = j then t * c1 j else c1 k
    let d2 : Fin 8 → ℝ := fun k =>
      if k = i then (1 - t) * c2 i else if k = j then c2 j + t * c2 i else c2 k
    let p1 : Fin 7 → ℝ := fun m => d1 m.succ
    let p2 : Fin 7 → ℝ := fun m => d2 m.succ
    have hd1_sum : ∑ k : Fin 8, d1 k = 1 := by
      have hsplit : ∀ f : Fin 8 → ℝ, ∑ k : Fin 8, f k =
          f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := fun f => by
        rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),
            ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        ring
      rw [hsplit d1, ← hc1_sum, hsplit c1]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, d1 k =
          ∑ k ∈ (Finset.univ.erase i).erase j, c1 k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp [d1, (Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1]
      rw [hrest]; simp only [d1, ↓reduceIte, hij.symm]; ring
    have hd2_sum : ∑ k : Fin 8, d2 k = 1 := by
      have hsplit : ∀ f : Fin 8 → ℝ, ∑ k : Fin 8, f k =
          f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := fun f => by
        rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),
            ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        ring
      rw [hsplit d2, ← hc2_sum, hsplit c2]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, d2 k =
          ∑ k ∈ (Finset.univ.erase i).erase j, c2 k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp [d2, (Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1]
      rw [hrest]; simp only [d2, ↓reduceIte, hij.symm]; ring
    have hb1 : bary7 p1 = d1 := by
      ext k; refine Fin.cases ?_ (fun m => rfl) k
      simp only [bary7, Fin.cons_zero, p1]; rw [Fin.sum_univ_succ] at hd1_sum; linarith
    have hb2 : bary7 p2 = d2 := by
      ext k; refine Fin.cases ?_ (fun m => rfl) k
      simp only [bary7, Fin.cons_zero, p2]; rw [Fin.sum_univ_succ] at hd2_sum; linarith
    have ha1 : affineMap7 v p1 = x := by rw [affineMap7_eq_bary, hb1, ← hv1_to_v c1, h1]
    have ha2 : affineMap7 v p2 = x := by rw [affineMap7_eq_bary, hb2, ← hv2_to_v c2, h2]
    have hp_eq : p1 = p2 := affineMap7_injective hdet (ha1.trans ha2.symm)
    have hd_eq : d1 = d2 := by rw [← hb1, ← hb2, hp_eq]
    have hdi := congrFun hd_eq i
    have hdj := congrFun hd_eq j
    simp only [d1, d2, ↓reduceIte, hij.symm] at hdi hdj
    have hbal : t * d1 i - (1 - t) * d1 j = 0 := by
      have hge : 0 ≤ t * d1 i - (1 - t) * d1 j := by
        simp only [d1, ↓reduceIte, hij.symm]; have := hc1_0 i; nlinarith
      have hle : t * d2 i - (1 - t) * d2 j ≤ 0 := by
        simp only [d2, ↓reduceIte, hij.symm]; have := hc2_0 j; nlinarith
      rw [hd_eq] at hge
      rw [hd_eq]; linarith
    refine ⟨p1, ⟨?_, ?_⟩, ha1⟩
    · refine ⟨fun m => ?_, ?_⟩
      · change 0 ≤ d1 m.succ
        dsimp [d1]; split_ifs
        · have := hc1_0 i; have := hc1_0 j; nlinarith
        · exact mul_nonneg ht0.le (hc1_0 j)
        · exact hc1_0 m.succ
      · have h0 : 0 ≤ d1 0 := by
          dsimp [d1]; split_ifs
          · have := hc1_0 i; have := hc1_0 j; nlinarith
          · exact mul_nonneg ht0.le (hc1_0 j)
          · exact hc1_0 0
        rw [Fin.sum_univ_succ] at hd1_sum; linarith
    · rw [hb1]
      have hsplit : ∑ k : Fin 8, a k * d1 k =
          a i * d1 i + a j * d1 j + ∑ k ∈ (Finset.univ.erase i).erase j, a k * d1 k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        ring
      rw [hsplit]
      have hrest0 : ∑ k ∈ (Finset.univ.erase i).erase j, a k * d1 k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
        simp [a, hki, hkj]
      rw [hrest0, add_zero]
      simp only [a, ↓reduceIte, hij.symm]
      linarith
  exact ⟨hdet1, hdet2, hunion, hinter⟩

end

-- ============================================================================
-- Computable Exact-Rational 70-Simplex Binary Edge-Bisection Engine
-- ============================================================================

/-- Proof-free computable exact rational with `Nat.gcd` reduction for fast kernel `by decide`. -/
structure QPair where
  num : ℤ
  den : ℕ
  deriving DecidableEq

def QPair.mkNorm (n : ℤ) (d : ℕ) : QPair :=
  match n with
  | Int.ofNat 0 => ⟨0, 1⟩
  | _ =>
    let g := Nat.gcd n.natAbs d
    ⟨Int.ediv n (Int.ofNat g), Nat.div d g⟩

def QPair.zero : QPair := ⟨0, 1⟩
def QPair.one : QPair := ⟨1, 1⟩
def QPair.half : QPair := ⟨1, 2⟩
def QPair.neg (a : QPair) : QPair := ⟨Int.neg a.num, a.den⟩

def QPair.add (a b : QPair) : QPair :=
  QPair.mkNorm (Int.add (Int.mul a.num (Int.ofNat b.den)) (Int.mul b.num (Int.ofNat a.den)))
    (Nat.mul a.den b.den)

def QPair.sub (a b : QPair) : QPair :=
  QPair.mkNorm (Int.sub (Int.mul a.num (Int.ofNat b.den)) (Int.mul b.num (Int.ofNat a.den)))
    (Nat.mul a.den b.den)

def QPair.mul (a b : QPair) : QPair :=
  QPair.mkNorm (Int.mul a.num b.num) (Nat.mul a.den b.den)

def QPair.div (a b : QPair) : QPair :=
  match b.num with
  | Int.negSucc _ =>
    QPair.mkNorm (Int.mul (Int.neg a.num) (Int.ofNat b.den)) (Nat.mul a.den b.num.natAbs)
  | _ =>
    QPair.mkNorm (Int.mul a.num (Int.ofNat b.den)) (Nat.mul a.den b.num.natAbs)

def QPair.isPos (a : QPair) : Bool :=
  match a.num with
  | Int.ofNat (Nat.succ _) => true
  | _ => false

def QPair.isNeg (a : QPair) : Bool :=
  match a.num with
  | Int.negSucc _ => true
  | _ => false

/-- Computable 7D rational vector (strictly unboxed for fast kernel reduction). -/
structure V7Q where
  c0 : QPair
  c1 : QPair
  c2 : QPair
  c3 : QPair
  c4 : QPair
  c5 : QPair
  c6 : QPair
  deriving DecidableEq

/-- Computable 8-vertex 7-simplex over `QPair`. -/
structure S8Q where
  v0 : V7Q
  v1 : V7Q
  v2 : V7Q
  v3 : V7Q
  v4 : V7Q
  v5 : V7Q
  v6 : V7Q
  v7 : V7Q
  deriving DecidableEq

def V7Q.get (x : V7Q) (i : Fin 7) : QPair :=
  match i.val with
  | 0 => x.c0
  | 1 => x.c1
  | 2 => x.c2
  | 3 => x.c3
  | 4 => x.c4
  | 5 => x.c5
  | _ => x.c6

def V7Q.add (x y : V7Q) : V7Q :=
  ⟨x.c0.add y.c0, x.c1.add y.c1, x.c2.add y.c2, x.c3.add y.c3,
   x.c4.add y.c4, x.c5.add y.c5, x.c6.add y.c6⟩

def V7Q.lerp (t : QPair) (x y : V7Q) : V7Q :=
  let s := QPair.one.sub t
  ⟨(s.mul x.c0).add (t.mul y.c0), (s.mul x.c1).add (t.mul y.c1),
   (s.mul x.c2).add (t.mul y.c2), (s.mul x.c3).add (t.mul y.c3),
   (s.mul x.c4).add (t.mul y.c4), (s.mul x.c5).add (t.mul y.c5),
   (s.mul x.c6).add (t.mul y.c6)⟩

def V7Q.normSq (x : V7Q) : QPair :=
  ((((((x.c0.mul x.c0).add (x.c1.mul x.c1)).add (x.c2.mul x.c2)).add
    (x.c3.mul x.c3)).add (x.c4.mul x.c4)).add (x.c5.mul x.c5)).add (x.c6.mul x.c6)

def S8Q.get (s : S8Q) (k : Fin 8) : V7Q :=
  match k.val with
  | 0 => s.v0
  | 1 => s.v1
  | 2 => s.v2
  | 3 => s.v3
  | 4 => s.v4
  | 5 => s.v5
  | 6 => s.v6
  | _ => s.v7

def S8Q.set (s : S8Q) (k : Fin 8) (w : V7Q) : S8Q :=
  match k.val with
  | 0 => { s with v0 := w }
  | 1 => { s with v1 := w }
  | 2 => { s with v2 := w }
  | 3 => { s with v3 := w }
  | 4 => { s with v4 := w }
  | 5 => { s with v5 := w }
  | 6 => { s with v6 := w }
  | _ => { s with v7 := w }

def S8Q.simplexI2 (s : S8Q) (vol : QPair) : QPair :=
  let sumSq :=
    ((((((s.v0.normSq.add s.v1.normSq).add s.v2.normSq).add s.v3.normSq).add
      s.v4.normSq).add s.v5.normSq).add s.v6.normSq).add s.v7.normSq
  let vSum :=
    ((((((s.v0.add s.v1).add s.v2).add s.v3).add s.v4).add s.v5).add s.v6).add s.v7
  (vol.mul (sumSq.add vSum.normSq)).div ⟨72, 1⟩

def findFirstPos8 (f : Fin 8 → QPair) : Option (Fin 8) :=
  if (f 0).isPos then some 0
  else if (f 1).isPos then some 1
  else if (f 2).isPos then some 2
  else if (f 3).isPos then some 3
  else if (f 4).isPos then some 4
  else if (f 5).isPos then some 5
  else if (f 6).isPos then some 6
  else if (f 7).isPos then some 7
  else none

def findFirstNeg8 (f : Fin 8 → QPair) : Option (Fin 8) :=
  if (f 0).isNeg then some 0
  else if (f 1).isNeg then some 1
  else if (f 2).isNeg then some 2
  else if (f 3).isNeg then some 3
  else if (f 4).isNeg then some 4
  else if (f 5).isNeg then some 5
  else if (f 6).isNeg then some 6
  else if (f 7).isNeg then some 7
  else none

/-- Computable determinant-free binary edge-bisection over `QPair` returning `(ok, vol, I2)`. -/
def clipSimplexQ : ℕ → S8Q → QPair → (V7Q → QPair) → Bool × QPair × QPair
  | 0, _, _, _ => (false, QPair.zero, QPair.zero)
  | fuel + 1, s, vol, g =>
    let vals : Fin 8 → QPair := fun k => g (s.get k)
    match findFirstPos8 vals with
    | none => (true, vol, s.simplexI2 vol)
    | some j =>
      match findFirstNeg8 vals with
      | none => (true, QPair.zero, QPair.zero)
      | some i =>
        let gi := vals i
        let gj := vals j
        let t := gi.neg.div (gj.sub gi)
        let w := V7Q.lerp t (s.get i) (s.get j)
        let (ok1, v1, i1) := clipSimplexQ fuel (s.set j w) (vol.mul t) g
        let (ok2, v2, i2) := clipSimplexQ fuel (s.set i w) (vol.mul (QPair.one.sub t)) g
        (ok1 && ok2, v1.add v2, i1.add i2)

def s0VertsQ : S8Q :=
  let z := QPair.zero
  let o := QPair.one
  let h := QPair.half
  { v0 := ⟨z, z, z, z, z, z, z⟩
    v1 := ⟨o, z, z, z, z, z, z⟩
    v2 := ⟨h, h, z, z, z, z, z⟩
    v3 := ⟨h, h, h, z, z, z, z⟩
    v4 := ⟨h, h, h, h, z, z, z⟩
    v5 := ⟨h, h, h, h, h, z, z⟩
    v6 := ⟨h, h, h, h, h, h, z⟩
    v7 := ⟨h, h, h, h, h, h, h⟩ }

def gPlusQ (x : V7Q) : QPair :=
  ((((((x.c0.add x.c1).add x.c2).add x.c3).add x.c4).add x.c5).add x.c6).sub ⟨7, 4⟩

def gMinusQ (x : V7Q) : QPair :=
  ((((((x.c0.add x.c1).add x.c2).add x.c3).add x.c4).add x.c5).sub x.c6).sub ⟨7, 4⟩

set_option maxRecDepth 20000 in
private lemma clipPlusQ_eval :
    clipSimplexQ 8 s0VertsQ ⟨1, 322560⟩ gPlusQ =
      (true, ⟨797939, 594542592000⟩, ⟨45008247031, 68491306598400000⟩) := by
  decide

set_option maxRecDepth 20000 in
private lemma clipMinusQ_eval :
    clipSimplexQ 8 s0VertsQ ⟨1, 322560⟩ gMinusQ =
      (true, ⟨149323, 84934656000⟩, ⟨63100357769, 68491306598400000⟩) := by
  decide

abbrev QPair.Valid (a : QPair) : Prop := 0 < a.den

abbrev V7Q.Valid (x : V7Q) : Prop :=
  x.c0.Valid ∧ x.c1.Valid ∧ x.c2.Valid ∧ x.c3.Valid ∧ x.c4.Valid ∧ x.c5.Valid ∧ x.c6.Valid

abbrev S8Q.Valid (s : S8Q) : Prop :=
  s.v0.Valid ∧ s.v1.Valid ∧ s.v2.Valid ∧ s.v3.Valid ∧ s.v4.Valid ∧ s.v5.Valid ∧ s.v6.Valid ∧ s.v7.Valid

noncomputable section

def QPair.toReal (a : QPair) : ℝ := (a.num : ℝ) / (a.den : ℝ)

private lemma QPair.mkNorm_valid (n : ℤ) {d : ℕ} (hd : 0 < d) : (QPair.mkNorm n d).Valid := by
  cases n with
  | ofNat m =>
    cases m with
    | zero => show (0 : ℕ) < 1; omega
    | succ m =>
      show 0 < d / Nat.gcd (Int.ofNat (m + 1)).natAbs d
      exact Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ hd)
  | negSucc m =>
    show 0 < d / Nat.gcd (Int.negSucc m).natAbs d
    exact Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_right _ hd)

private lemma QPair.mkNorm_toReal (n : ℤ) {d : ℕ} (hd : 0 < d) :
    (QPair.mkNorm n d).toReal = (n : ℝ) / (d : ℝ) := by
  have hmain : ∀ m : ℤ,
      ((Int.ediv m (Int.ofNat (Nat.gcd m.natAbs d)) : ℤ) : ℝ) /
        ((Nat.div d (Nat.gcd m.natAbs d) : ℕ) : ℝ) = (m : ℝ) / (d : ℝ) := by
    intro m
    set g : ℕ := Nat.gcd m.natAbs d
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hd
    have hd_neR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hdg_dvd : g ∣ d := Nat.gcd_dvd_right _ _
    have hmg_dvd : (g : ℤ) ∣ m := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hdg_mul : ((d / g : ℕ) : ℝ) * (g : ℝ) = (d : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdg_dvd
    have hmg_mul : ((m / (g : ℤ) : ℤ) : ℝ) * (g : ℝ) = (m : ℝ) := by
      exact_mod_cast Int.ediv_mul_cancel hmg_dvd
    have hdg_neR : ((d / g : ℕ) : ℝ) ≠ 0 := by
      intro h; rw [h, zero_mul] at hdg_mul; exact hd_neR hdg_mul.symm
    change ((m / (g : ℤ) : ℤ) : ℝ) / ((d / g : ℕ) : ℝ) = (m : ℝ) / (d : ℝ)
    rw [div_eq_div_iff hdg_neR hd_neR]
    calc ((m / (g : ℤ) : ℤ) : ℝ) * (d : ℝ)
        = ((m / (g : ℤ) : ℤ) : ℝ) * (((d / g : ℕ) : ℝ) * (g : ℝ)) := by rw [hdg_mul]
      _ = (((m / (g : ℤ) : ℤ) : ℝ) * (g : ℝ)) * ((d / g : ℕ) : ℝ) := by ring
      _ = (m : ℝ) * ((d / g : ℕ) : ℝ) := by rw [hmg_mul]
  cases n with
  | ofNat k =>
    cases k with
    | zero =>
      change ((0 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = ((0 : ℤ) : ℝ) / (d : ℝ)
      simp
    | succ k => exact hmain (Int.ofNat (k + 1))
  | negSucc k => exact hmain (Int.negSucc k)

private lemma QPair.zero_valid : QPair.zero.Valid := by decide
private lemma QPair.one_valid : QPair.one.Valid := by decide
private lemma QPair.half_valid : QPair.half.Valid := by decide
private lemma QPair.neg_valid {a : QPair} (ha : a.Valid) : a.neg.Valid := ha
private lemma QPair.add_valid {a b : QPair} (ha : a.Valid) (hb : b.Valid) : (a.add b).Valid :=
  QPair.mkNorm_valid _ (Nat.mul_pos ha hb)
private lemma QPair.sub_valid {a b : QPair} (ha : a.Valid) (hb : b.Valid) : (a.sub b).Valid :=
  QPair.mkNorm_valid _ (Nat.mul_pos ha hb)
private lemma QPair.mul_valid {a b : QPair} (ha : a.Valid) (hb : b.Valid) : (a.mul b).Valid :=
  QPair.mkNorm_valid _ (Nat.mul_pos ha hb)
private lemma QPair.div_valid {a b : QPair} (ha : a.Valid) (hbnz : b.num ≠ 0) : (a.div b).Valid := by
  rcases b with ⟨bn, bd⟩
  dsimp only at hbnz
  cases bn with
  | ofNat n =>
    have hn : 0 < n := Nat.pos_of_ne_zero (fun h => hbnz (by subst h; rfl))
    exact QPair.mkNorm_valid _ (Nat.mul_pos ha hn)
  | negSucc n =>
    exact QPair.mkNorm_valid _ (Nat.mul_pos ha (Nat.succ_pos n))

private lemma QPair.zero_toReal : QPair.zero.toReal = 0 := by simp [QPair.zero, QPair.toReal]
private lemma QPair.one_toReal : QPair.one.toReal = 1 := by simp [QPair.one, QPair.toReal]
private lemma QPair.half_toReal : QPair.half.toReal = (1 / 2 : ℝ) := by
  simp [QPair.half, QPair.toReal]
private lemma QPair.neg_toReal (a : QPair) : a.neg.toReal = -a.toReal := by
  change ((-a.num : ℤ) : ℝ) / (a.den : ℝ) = -((a.num : ℝ) / (a.den : ℝ))
  push_cast; rw [neg_div]

private lemma QPair.add_toReal {a b : QPair} (ha : a.Valid) (hb : b.Valid) :
    (a.add b).toReal = a.toReal + b.toReal := by
  change (QPair.mkNorm (a.num * (b.den : ℤ) + b.num * (a.den : ℤ)) (a.den * b.den)).toReal = _
  rw [QPair.mkNorm_toReal _ (Nat.mul_pos ha hb)]
  unfold QPair.toReal
  have ha' : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb' : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  push_cast; field_simp

private lemma QPair.sub_toReal {a b : QPair} (ha : a.Valid) (hb : b.Valid) :
    (a.sub b).toReal = a.toReal - b.toReal := by
  change (QPair.mkNorm (a.num * (b.den : ℤ) - b.num * (a.den : ℤ)) (a.den * b.den)).toReal = _
  rw [QPair.mkNorm_toReal _ (Nat.mul_pos ha hb)]
  unfold QPair.toReal
  have ha' : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb' : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  push_cast; field_simp

private lemma QPair.mul_toReal {a b : QPair} (ha : a.Valid) (hb : b.Valid) :
    (a.mul b).toReal = a.toReal * b.toReal := by
  change (QPair.mkNorm (a.num * b.num) (a.den * b.den)).toReal = _
  rw [QPair.mkNorm_toReal _ (Nat.mul_pos ha hb)]
  unfold QPair.toReal
  push_cast; ring

private lemma QPair.div_toReal {a b : QPair} (ha : a.Valid) (hb : b.Valid) (hbnz : b.num ≠ 0) :
    (a.div b).toReal = a.toReal / b.toReal := by
  have ha' : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb' : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rcases b with ⟨bn, bd⟩
  dsimp only at hb hbnz hb'
  cases bn with
  | ofNat n =>
    have hn0 : n ≠ 0 := by intro h; subst h; exact hbnz rfl
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    change (QPair.mkNorm (a.num * (bd : ℤ)) (a.den * n)).toReal = _
    rw [QPair.mkNorm_toReal _ (Nat.mul_pos ha hn_pos)]
    unfold QPair.toReal
    change ((a.num * (bd : ℤ) : ℤ) : ℝ) / ((a.den * n : ℕ) : ℝ) =
        ((a.num : ℝ) / (a.den : ℝ)) / (((n : ℤ) : ℝ) / (bd : ℝ))
    push_cast; field_simp
  | negSucc n =>
    have hn_pos : 0 < n + 1 := Nat.succ_pos n
    have hnR : ((n : ℝ) + 1) ≠ 0 := by positivity
    change (QPair.mkNorm (-a.num * (bd : ℤ)) (a.den * (n + 1))).toReal = _
    rw [QPair.mkNorm_toReal _ (Nat.mul_pos ha hn_pos)]
    unfold QPair.toReal
    change ((-a.num * (bd : ℤ) : ℤ) : ℝ) / ((a.den * (n + 1) : ℕ) : ℝ) =
        ((a.num : ℝ) / (a.den : ℝ)) / (((Int.negSucc n : ℤ) : ℝ) / (bd : ℝ))
    have hneg : ((Int.negSucc n : ℤ) : ℝ) = -((n : ℝ) + 1) := by
      rw [Int.negSucc_eq]; push_cast; ring
    rw [hneg]
    push_cast; field_simp

private lemma QPair.isPos_eq_true (a : QPair) : a.isPos = true ↔ 0 < a.num := by
  rcases a with ⟨n, d⟩
  cases n with
  | ofNat m =>
    cases m with
    | zero => simp [QPair.isPos]
    | succ m =>
      simp only [QPair.isPos, true_iff]
      change (0 : ℤ) < ((m + 1 : ℕ) : ℤ)
      omega
  | negSucc m =>
    simp only [QPair.isPos, Bool.false_eq_true, false_iff, not_lt]
    exact le_of_lt (Int.negSucc_lt_zero m)

private lemma QPair.isNeg_eq_true (a : QPair) : a.isNeg = true ↔ a.num < 0 := by
  rcases a with ⟨n, d⟩
  cases n with
  | ofNat m =>
    simp only [QPair.isNeg, Bool.false_eq_true, false_iff, not_lt]
    exact Int.natCast_nonneg m
  | negSucc m =>
    simp only [QPair.isNeg, true_iff]
    exact Int.negSucc_lt_zero m

private lemma QPair.isPos_true_iff {a : QPair} (ha : a.Valid) :
    a.isPos = true ↔ 0 < a.toReal := by
  rw [QPair.isPos_eq_true]
  unfold QPair.toReal
  rw [div_pos_iff_of_pos_right (Nat.cast_pos.mpr ha)]
  exact Int.cast_pos.symm

private lemma QPair.isPos_false_iff {a : QPair} (ha : a.Valid) :
    a.isPos = false ↔ a.toReal ≤ 0 := by
  rw [Bool.eq_false_iff, ne_eq, QPair.isPos_eq_true, not_lt]
  unfold QPair.toReal
  rw [div_nonpos_iff]
  have hd : (0 : ℝ) < (a.den : ℝ) := Nat.cast_pos.mpr ha
  constructor
  · intro h; right; exact ⟨by exact_mod_cast h, hd.le⟩
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · exact_mod_cast h1

private lemma QPair.isNeg_true_iff {a : QPair} (ha : a.Valid) :
    a.isNeg = true ↔ a.toReal < 0 := by
  rw [QPair.isNeg_eq_true]
  unfold QPair.toReal
  rw [div_neg_iff]
  have hd : (0 : ℝ) < (a.den : ℝ) := Nat.cast_pos.mpr ha
  constructor
  · intro h; right; exact ⟨by exact_mod_cast h, hd⟩
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · exact_mod_cast h1

private lemma QPair.isNeg_false_iff {a : QPair} (ha : a.Valid) :
    a.isNeg = false ↔ 0 ≤ a.toReal := by
  rw [Bool.eq_false_iff, ne_eq, QPair.isNeg_eq_true, not_lt]
  unfold QPair.toReal
  rw [div_nonneg_iff]
  have hd : (0 : ℝ) < (a.den : ℝ) := Nat.cast_pos.mpr ha
  constructor
  · intro h; left; exact ⟨by exact_mod_cast h, hd.le⟩
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact_mod_cast h1
    · linarith

private lemma V7Q.Valid.add {x y : V7Q} (hx : x.Valid) (hy : y.Valid) : (x.add y).Valid :=
  ⟨QPair.add_valid hx.1 hy.1, QPair.add_valid hx.2.1 hy.2.1,
   QPair.add_valid hx.2.2.1 hy.2.2.1, QPair.add_valid hx.2.2.2.1 hy.2.2.2.1,
   QPair.add_valid hx.2.2.2.2.1 hy.2.2.2.2.1, QPair.add_valid hx.2.2.2.2.2.1 hy.2.2.2.2.2.1,
   QPair.add_valid hx.2.2.2.2.2.2 hy.2.2.2.2.2.2⟩

private lemma V7Q.Valid.lerp {t : QPair} {x y : V7Q} (ht : t.Valid) (hx : x.Valid) (hy : y.Valid) :
    (V7Q.lerp t x y).Valid := by
  have hs : (QPair.one.sub t).Valid := QPair.sub_valid QPair.one_valid ht
  exact ⟨QPair.add_valid (QPair.mul_valid hs hx.1) (QPair.mul_valid ht hy.1),
         QPair.add_valid (QPair.mul_valid hs hx.2.1) (QPair.mul_valid ht hy.2.1),
         QPair.add_valid (QPair.mul_valid hs hx.2.2.1) (QPair.mul_valid ht hy.2.2.1),
         QPair.add_valid (QPair.mul_valid hs hx.2.2.2.1) (QPair.mul_valid ht hy.2.2.2.1),
         QPair.add_valid (QPair.mul_valid hs hx.2.2.2.2.1) (QPair.mul_valid ht hy.2.2.2.2.1),
         QPair.add_valid (QPair.mul_valid hs hx.2.2.2.2.2.1) (QPair.mul_valid ht hy.2.2.2.2.2.1),
         QPair.add_valid (QPair.mul_valid hs hx.2.2.2.2.2.2) (QPair.mul_valid ht hy.2.2.2.2.2.2)⟩

private lemma V7Q.Valid.normSq {x : V7Q} (hx : x.Valid) : x.normSq.Valid :=
  QPair.add_valid (QPair.add_valid (QPair.add_valid (QPair.add_valid (QPair.add_valid
    (QPair.add_valid (QPair.mul_valid hx.1 hx.1) (QPair.mul_valid hx.2.1 hx.2.1))
    (QPair.mul_valid hx.2.2.1 hx.2.2.1)) (QPair.mul_valid hx.2.2.2.1 hx.2.2.2.1))
    (QPair.mul_valid hx.2.2.2.2.1 hx.2.2.2.2.1)) (QPair.mul_valid hx.2.2.2.2.2.1 hx.2.2.2.2.2.1))
    (QPair.mul_valid hx.2.2.2.2.2.2 hx.2.2.2.2.2.2)

private lemma S8Q.Valid.get {s : S8Q} (hs : s.Valid) (k : Fin 8) : (s.get k).Valid := by
  fin_cases k
  · exact hs.1
  · exact hs.2.1
  · exact hs.2.2.1
  · exact hs.2.2.2.1
  · exact hs.2.2.2.2.1
  · exact hs.2.2.2.2.2.1
  · exact hs.2.2.2.2.2.2.1
  · exact hs.2.2.2.2.2.2.2

private lemma S8Q.Valid.set {s : S8Q} {w : V7Q} (hs : s.Valid) (hw : w.Valid) (k : Fin 8) :
    (s.set k w).Valid := by
  fin_cases k
  · exact ⟨hw, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2⟩
  · exact ⟨hs.1, hw, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2⟩
  · exact ⟨hs.1, hs.2.1, hw, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2⟩
  · exact ⟨hs.1, hs.2.1, hs.2.2.1, hw, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2⟩
  · exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hw, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2⟩
  · exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hw, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2⟩
  · exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hw, hs.2.2.2.2.2.2.2⟩
  · exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hw⟩

def V7Q.toE7 (x : V7Q) : E 7 :=
  WithLp.toLp 2 (fun i : Fin 7 => (x.get i).toReal)

def S8Q.toE7 (s : S8Q) : Fin 8 → E 7 :=
  fun k => (s.get k).toE7

private lemma S8Q_get_set (s : S8Q) (k j : Fin 8) (w : V7Q) :
    (s.set k w).get j = if j = k then w else s.get j := by
  fin_cases k <;> fin_cases j <;> rfl

private lemma S8Q_toE7_set (s : S8Q) (k : Fin 8) (w : V7Q) :
    (s.set k w).toE7 = Function.update s.toE7 k w.toE7 := by
  funext j
  by_cases h : j = k
  · subst h; simp [S8Q.toE7, S8Q_get_set]
  · simp [S8Q.toE7, S8Q_get_set, h]

private lemma V7Q_toE7_lerp {t : QPair} {x y : V7Q}
    (ht : t.Valid) (hx : x.Valid) (hy : y.Valid) :
    (V7Q.lerp t x y).toE7 = (1 - t.toReal) • x.toE7 + t.toReal • y.toE7 := by
  have hs : (QPair.one.sub t).Valid := QPair.sub_valid QPair.one_valid ht
  ext i
  fin_cases i
  · simp only [V7Q.toE7, V7Q.lerp, V7Q.get, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.ofLp_toLp]
    rw [QPair.add_toReal (QPair.mul_valid hs hx.1) (QPair.mul_valid ht hy.1),
        QPair.mul_toReal hs hx.1, QPair.mul_toReal ht hy.1,
        QPair.sub_toReal QPair.one_valid ht, QPair.one_toReal]
  · simp only [V7Q.toE7, V7Q.lerp, V7Q.get, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.ofLp_toLp]
    rw [QPair.add_toReal (QPair.mul_valid hs hx.2.1) (QPair.mul_valid ht hy.2.1),
        QPair.mul_toReal hs hx.2.1, QPair.mul_toReal ht hy.2.1,
        QPair.sub_toReal QPair.one_valid ht, QPair.one_toReal]
  · simp only [V7Q.toE7, V7Q.lerp, V7Q.get, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.ofLp_toLp]
    rw [QPair.add_toReal (QPair.mul_valid hs hx.2.2.1) (QPair.mul_valid ht hy.2.2.1),
        QPair.mul_toReal hs hx.2.2.1, QPair.mul_toReal ht hy.2.2.1,
        QPair.sub_toReal QPair.one_valid ht, QPair.one_toReal]
  · change (((QPair.one.sub t).mul x.c3).add (t.mul y.c3)).toReal =
      (1 - t.toReal) * x.c3.toReal + t.toReal * y.c3.toReal
    rw [QPair.add_toReal (QPair.mul_valid hs hx.2.2.2.1) (QPair.mul_valid ht hy.2.2.2.1),
        QPair.mul_toReal hs hx.2.2.2.1, QPair.mul_toReal ht hy.2.2.2.1,
        QPair.sub_toReal QPair.one_valid ht, QPair.one_toReal]
  · change (((QPair.one.sub t).mul x.c4).add (t.mul y.c4)).toReal =
      (1 - t.toReal) * x.c4.toReal + t.toReal * y.c4.toReal
    rw [QPair.add_toReal (QPair.mul_valid hs hx.2.2.2.2.1) (QPair.mul_valid ht hy.2.2.2.2.1),
        QPair.mul_toReal hs hx.2.2.2.2.1, QPair.mul_toReal ht hy.2.2.2.2.1,
        QPair.sub_toReal QPair.one_valid ht, QPair.one_toReal]
  · change (((QPair.one.sub t).mul x.c5).add (t.mul y.c5)).toReal =
      (1 - t.toReal) * x.c5.toReal + t.toReal * y.c5.toReal
    rw [QPair.add_toReal (QPair.mul_valid hs hx.2.2.2.2.2.1) (QPair.mul_valid ht hy.2.2.2.2.2.1),
        QPair.mul_toReal hs hx.2.2.2.2.2.1, QPair.mul_toReal ht hy.2.2.2.2.2.1,
        QPair.sub_toReal QPair.one_valid ht, QPair.one_toReal]
  · change (((QPair.one.sub t).mul x.c6).add (t.mul y.c6)).toReal =
      (1 - t.toReal) * x.c6.toReal + t.toReal * y.c6.toReal
    rw [QPair.add_toReal (QPair.mul_valid hs hx.2.2.2.2.2.2) (QPair.mul_valid ht hy.2.2.2.2.2.2),
        QPair.mul_toReal hs hx.2.2.2.2.2.2, QPair.mul_toReal ht hy.2.2.2.2.2.2,
        QPair.sub_toReal QPair.one_valid ht, QPair.one_toReal]

private lemma V7Q_normSq_toReal {x : V7Q} (hx : x.Valid) : x.normSq.toReal = ‖x.toE7‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsum : ∑ i : Fin 7, ‖x.toE7 i‖ ^ 2 =
      x.c0.toReal ^ 2 + x.c1.toReal ^ 2 + x.c2.toReal ^ 2 + x.c3.toReal ^ 2 +
      x.c4.toReal ^ 2 + x.c5.toReal ^ 2 + x.c6.toReal ^ 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp only [V7Q.toE7, V7Q.get, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, add_zero]
    change x.c0.toReal ^ 2 + (x.c1.toReal ^ 2 + (x.c2.toReal ^ 2 + (x.c3.toReal ^ 2 +
      (x.c4.toReal ^ 2 + (x.c5.toReal ^ 2 + x.c6.toReal ^ 2))))) = _
    ring
  rw [hsum]
  unfold V7Q.normSq
  have h0 := QPair.mul_valid hx.1 hx.1
  have h1 := QPair.mul_valid hx.2.1 hx.2.1
  have h2 := QPair.mul_valid hx.2.2.1 hx.2.2.1
  have h3 := QPair.mul_valid hx.2.2.2.1 hx.2.2.2.1
  have h4 := QPair.mul_valid hx.2.2.2.2.1 hx.2.2.2.2.1
  have h5 := QPair.mul_valid hx.2.2.2.2.2.1 hx.2.2.2.2.2.1
  have h6 := QPair.mul_valid hx.2.2.2.2.2.2 hx.2.2.2.2.2.2
  rw [QPair.add_toReal (QPair.add_valid (QPair.add_valid (QPair.add_valid (QPair.add_valid
        (QPair.add_valid h0 h1) h2) h3) h4) h5) h6,
      QPair.add_toReal (QPair.add_valid (QPair.add_valid (QPair.add_valid
        (QPair.add_valid h0 h1) h2) h3) h4) h5,
      QPair.add_toReal (QPair.add_valid (QPair.add_valid (QPair.add_valid h0 h1) h2) h3) h4,
      QPair.add_toReal (QPair.add_valid (QPair.add_valid h0 h1) h2) h3,
      QPair.add_toReal (QPair.add_valid h0 h1) h2,
      QPair.add_toReal h0 h1,
      QPair.mul_toReal hx.1 hx.1, QPair.mul_toReal hx.2.1 hx.2.1,
      QPair.mul_toReal hx.2.2.1 hx.2.2.1, QPair.mul_toReal hx.2.2.2.1 hx.2.2.2.1,
      QPair.mul_toReal hx.2.2.2.2.1 hx.2.2.2.2.1, QPair.mul_toReal hx.2.2.2.2.2.1 hx.2.2.2.2.2.1,
      QPair.mul_toReal hx.2.2.2.2.2.2 hx.2.2.2.2.2.2]
  ring

private lemma V7Q_toE7_add {x y : V7Q} (hx : x.Valid) (hy : y.Valid) :
    (x.add y).toE7 = x.toE7 + y.toE7 := by
  ext i
  fin_cases i
  · change (x.c0.add y.c0).toReal = x.c0.toReal + y.c0.toReal
    exact QPair.add_toReal hx.1 hy.1
  · change (x.c1.add y.c1).toReal = x.c1.toReal + y.c1.toReal
    exact QPair.add_toReal hx.2.1 hy.2.1
  · change (x.c2.add y.c2).toReal = x.c2.toReal + y.c2.toReal
    exact QPair.add_toReal hx.2.2.1 hy.2.2.1
  · change (x.c3.add y.c3).toReal = x.c3.toReal + y.c3.toReal
    exact QPair.add_toReal hx.2.2.2.1 hy.2.2.2.1
  · change (x.c4.add y.c4).toReal = x.c4.toReal + y.c4.toReal
    exact QPair.add_toReal hx.2.2.2.2.1 hy.2.2.2.2.1
  · change (x.c5.add y.c5).toReal = x.c5.toReal + y.c5.toReal
    exact QPair.add_toReal hx.2.2.2.2.2.1 hy.2.2.2.2.2.1
  · change (x.c6.add y.c6).toReal = x.c6.toReal + y.c6.toReal
    exact QPair.add_toReal hx.2.2.2.2.2.2 hy.2.2.2.2.2.2

private lemma S8Q_simplexI2_toReal {s : S8Q} {vol : QPair} (hs : s.Valid) (hvol : vol.Valid) :
    (s.simplexI2 vol).toReal =
      (vol.toReal / 72) * ((∑ i : Fin 8, ‖s.toE7 i‖ ^ 2) + ‖∑ i : Fin 8, s.toE7 i‖ ^ 2) := by
  unfold S8Q.simplexI2
  dsimp only
  have hv01 := hs.1.add hs.2.1
  have hv02 := hv01.add hs.2.2.1
  have hv03 := hv02.add hs.2.2.2.1
  have hv04 := hv03.add hs.2.2.2.2.1
  have hv05 := hv04.add hs.2.2.2.2.2.1
  have hv06 := hv05.add hs.2.2.2.2.2.2.1
  have hv07 := hv06.add hs.2.2.2.2.2.2.2
  have hn0 := hs.1.normSq; have hn1 := hs.2.1.normSq
  have hn2 := hs.2.2.1.normSq; have hn3 := hs.2.2.2.1.normSq
  have hn4 := hs.2.2.2.2.1.normSq; have hn5 := hs.2.2.2.2.2.1.normSq
  have hn6 := hs.2.2.2.2.2.2.1.normSq; have hn7 := hs.2.2.2.2.2.2.2.normSq
  have hss_v :
      ((((((s.v0.normSq.add s.v1.normSq).add s.v2.normSq).add s.v3.normSq).add
        s.v4.normSq).add s.v5.normSq).add s.v6.normSq).add s.v7.normSq |>.Valid :=
    QPair.add_valid (QPair.add_valid (QPair.add_valid (QPair.add_valid (QPair.add_valid
      (QPair.add_valid (QPair.add_valid hn0 hn1) hn2) hn3) hn4) hn5) hn6) hn7
  have hvsum :
      (((((((s.v0.add s.v1).add s.v2).add s.v3).add s.v4).add s.v5).add s.v6).add s.v7).toE7 =
      ∑ i : Fin 8, s.toE7 i := by
    rw [V7Q_toE7_add hv06 hs.2.2.2.2.2.2.2, V7Q_toE7_add hv05 hs.2.2.2.2.2.2.1,
        V7Q_toE7_add hv04 hs.2.2.2.2.2.1, V7Q_toE7_add hv03 hs.2.2.2.2.1,
        V7Q_toE7_add hv02 hs.2.2.2.1, V7Q_toE7_add hv01 hs.2.2.1, V7Q_toE7_add hs.1 hs.2.1]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_zero, add_zero]
    change ((((((s.v0.toE7 + s.v1.toE7) + s.v2.toE7) + s.v3.toE7) + s.v4.toE7) +
      s.v5.toE7) + s.v6.toE7) + s.v7.toE7 =
      s.v0.toE7 + (s.v1.toE7 + (s.v2.toE7 + (s.v3.toE7 + (s.v4.toE7 +
        (s.v5.toE7 + (s.v6.toE7 + s.v7.toE7))))))
    abel
  have hsumsq :
      (((((((s.v0.normSq.add s.v1.normSq).add s.v2.normSq).add s.v3.normSq).add
        s.v4.normSq).add s.v5.normSq).add s.v6.normSq).add s.v7.normSq).toReal =
      ∑ i : Fin 8, ‖s.toE7 i‖ ^ 2 := by
    rw [QPair.add_toReal (QPair.add_valid (QPair.add_valid (QPair.add_valid (QPair.add_valid
          (QPair.add_valid (QPair.add_valid hn0 hn1) hn2) hn3) hn4) hn5) hn6) hn7,
        QPair.add_toReal (QPair.add_valid (QPair.add_valid (QPair.add_valid (QPair.add_valid
          (QPair.add_valid hn0 hn1) hn2) hn3) hn4) hn5) hn6,
        QPair.add_toReal (QPair.add_valid (QPair.add_valid (QPair.add_valid
          (QPair.add_valid hn0 hn1) hn2) hn3) hn4) hn5,
        QPair.add_toReal (QPair.add_valid (QPair.add_valid (QPair.add_valid hn0 hn1) hn2) hn3) hn4,
        QPair.add_toReal (QPair.add_valid (QPair.add_valid hn0 hn1) hn2) hn3,
        QPair.add_toReal (QPair.add_valid hn0 hn1) hn2,
        QPair.add_toReal hn0 hn1,
        V7Q_normSq_toReal hs.1, V7Q_normSq_toReal hs.2.1, V7Q_normSq_toReal hs.2.2.1,
        V7Q_normSq_toReal hs.2.2.2.1, V7Q_normSq_toReal hs.2.2.2.2.1,
        V7Q_normSq_toReal hs.2.2.2.2.2.1, V7Q_normSq_toReal hs.2.2.2.2.2.2.1,
        V7Q_normSq_toReal hs.2.2.2.2.2.2.2]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_zero, add_zero]
    change ((((((‖s.v0.toE7‖ ^ 2 + ‖s.v1.toE7‖ ^ 2) + ‖s.v2.toE7‖ ^ 2) + ‖s.v3.toE7‖ ^ 2) +
      ‖s.v4.toE7‖ ^ 2) + ‖s.v5.toE7‖ ^ 2) + ‖s.v6.toE7‖ ^ 2) + ‖s.v7.toE7‖ ^ 2 =
      ‖s.v0.toE7‖ ^ 2 + (‖s.v1.toE7‖ ^ 2 + (‖s.v2.toE7‖ ^ 2 + (‖s.v3.toE7‖ ^ 2 +
        (‖s.v4.toE7‖ ^ 2 + (‖s.v5.toE7‖ ^ 2 + (‖s.v6.toE7‖ ^ 2 + ‖s.v7.toE7‖ ^ 2))))))
    ring
  have h72v : (⟨72, 1⟩ : QPair).Valid := by decide
  have h72nz : (⟨72, 1⟩ : QPair).num ≠ 0 := by decide
  rw [QPair.div_toReal (QPair.mul_valid hvol (QPair.add_valid hss_v hv07.normSq)) h72v h72nz,
      QPair.mul_toReal hvol (QPair.add_valid hss_v hv07.normSq),
      QPair.add_toReal hss_v hv07.normSq,
      hsumsq, V7Q_normSq_toReal hv07, hvsum]
  change (vol.toReal * ((∑ i : Fin 8, ‖s.toE7 i‖ ^ 2) + ‖∑ i : Fin 8, s.toE7 i‖ ^ 2)) /
      ((72 : ℤ) / (1 : ℕ) : ℝ) = _
  push_cast
  ring

private lemma findFirstPos8_some {f : Fin 8 → QPair} {j : Fin 8} (h : findFirstPos8 f = some j) :
    (f j).isPos = true := by
  unfold findFirstPos8 at h
  split_ifs at h <;> cases h <;> assumption

private lemma findFirstPos8_none {f : Fin 8 → QPair} (h : findFirstPos8 f = none) :
    ∀ k : Fin 8, (f k).isPos = false := by
  unfold findFirstPos8 at h
  split_ifs at h
  intro k
  fin_cases k <;> simp_all

private lemma findFirstNeg8_some {f : Fin 8 → QPair} {i : Fin 8} (h : findFirstNeg8 f = some i) :
    (f i).isNeg = true := by
  unfold findFirstNeg8 at h
  split_ifs at h <;> cases h <;> assumption

private lemma findFirstNeg8_none {f : Fin 8 → QPair} (h : findFirstNeg8 f = none) :
    ∀ k : Fin 8, (f k).isNeg = false := by
  unfold findFirstNeg8 at h
  split_ifs at h
  intro k
  fin_cases k <;> simp_all

/-- Soundness of `clipSimplexQ`: whenever `clipSimplexQ fuel s volQ gQ` succeeds (`ok = true`),
    its rational outputs `(vOut, iOut)` are valid and equal the exact Lebesgue volume and second
    moment of `affineSimplex7 s.toE7 ∩ {x | ⟪a, x⟫ - b ≤ 0}`. -/
private lemma clipSimplexQ_sound (a : E 7) (b : ℝ) (gQ : V7Q → QPair)
    (hgV : ∀ x : V7Q, x.Valid → (gQ x).Valid)
    (hg : ∀ x : V7Q, x.Valid → (gQ x).toReal = ⟪a, x.toE7⟫ - b) :
    ∀ (fuel : ℕ) (s : S8Q) (volQ : QPair),
      s.Valid →
      volQ.Valid →
      (edgeMat7 s.toE7).det ≠ 0 →
      |(edgeMat7 s.toE7).det| / 5040 = volQ.toReal →
      (clipSimplexQ fuel s volQ gQ).1 = true →
      (clipSimplexQ fuel s volQ gQ).2.1.Valid ∧
      (clipSimplexQ fuel s volQ gQ).2.2.Valid ∧
      (volume (affineSimplex7 s.toE7 ∩ {x : E 7 | ⟪a, x⟫ - b ≤ 0})).toReal =
        (clipSimplexQ fuel s volQ gQ).2.1.toReal ∧
      (∫ x in affineSimplex7 s.toE7 ∩ {x : E 7 | ⟪a, x⟫ - b ≤ 0}, ‖x‖ ^ 2) =
        (clipSimplexQ fuel s volQ gQ).2.2.toReal := by
  let H : Set (E 7) := {x : E 7 | ⟪a, x⟫ - b ≤ 0}
  have hH_cl : IsClosed H :=
    isClosed_le ((continuous_const.inner continuous_id).sub continuous_const) continuous_const
  have haff_cpt : ∀ u : Fin 8 → E 7, IsCompact (affineSimplex7 u) := fun u => by
    have hc : Continuous (affineMap7 u) := by
      have heq : affineMap7 u = fun t => u 0 + WithLp.toLp 2 (Matrix.mulVec (edgeMat7 u) t) := by
        funext t; exact affineMap7_eq_toLp u t
      rw [heq]
      exact continuous_const.add
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 7 => ℝ)).symm.continuous.comp
          (Matrix.toLin' (edgeMat7 u)).continuous_of_finiteDimensional)
    exact (isCompact_stdSimplex 7).image hc
  intro fuel
  induction fuel with
  | zero => intro s volQ _ _ _ _ hok; simp [clipSimplexQ] at hok
  | succ fuel ih =>
    intro s volQ hs hvol_v hdet hvol hok
    unfold clipSimplexQ at hok ⊢
    dsimp only at hok ⊢
    cases hpos : findFirstPos8 (fun k => gQ (s.get k)) with
    | none =>
      dsimp only at hok ⊢
      have hall : ∀ k : Fin 8, ⟪a, s.toE7 k⟫ - b ≤ 0 := fun k => by
        have hfk_v : (gQ (s.get k)).Valid := hgV _ (hs.get k)
        have hle := (QPair.isPos_false_iff hfk_v).mp (findFirstPos8_none hpos k)
        rwa [hg _ (hs.get k)] at hle
      have hsub : affineSimplex7 s.toE7 ⊆ H := by
        rintro x ⟨t, ht, rfl⟩
        rw [affineMap7_eq_bary]
        show ⟪a, ∑ k : Fin 8, bary7 t k • s.toE7 k⟫ - b ≤ 0
        have hsum1 : ∑ k : Fin 8, bary7 t k = 1 := by rw [Fin.sum_univ_succ]; simp [bary7]
        have hbnn : ∀ k : Fin 8, 0 ≤ bary7 t k := fun k => by
          refine Fin.cases ?_ (fun m => ht.1 m) k
          simp [bary7]; linarith [ht.2]
        rw [inner_sum]
        have hcomb : (∑ k : Fin 8, ⟪a, bary7 t k • s.toE7 k⟫) - b =
            ∑ k : Fin 8, bary7 t k * (⟪a, s.toE7 k⟫ - b) := by
          simp_rw [inner_smul_right, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
        rw [hcomb]
        exact Finset.sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (hbnn k) (hall k)
      have hi2_v : (s.simplexI2 volQ).Valid := by
        unfold S8Q.simplexI2
        have hv07 := ((((((hs.1.add hs.2.1).add hs.2.2.1).add hs.2.2.2.1).add
          hs.2.2.2.2.1).add hs.2.2.2.2.2.1).add hs.2.2.2.2.2.2.1).add hs.2.2.2.2.2.2.2
        have hss_v := QPair.add_valid (QPair.add_valid (QPair.add_valid (QPair.add_valid
          (QPair.add_valid (QPair.add_valid (QPair.add_valid hs.1.normSq hs.2.1.normSq)
          hs.2.2.1.normSq) hs.2.2.2.1.normSq) hs.2.2.2.2.1.normSq) hs.2.2.2.2.2.1.normSq)
          hs.2.2.2.2.2.2.1.normSq) hs.2.2.2.2.2.2.2.normSq
        exact QPair.div_valid (QPair.mul_valid hvol_v (QPair.add_valid hss_v hv07.normSq)) (by decide)
      rw [Set.inter_eq_left.mpr hsub, volume_affineSimplex7 hdet, secondMoment_affineSimplex7 hdet,
          hvol, S8Q_simplexI2_toReal hs hvol_v]
      exact ⟨hvol_v, hi2_v, rfl, rfl⟩
    | some j =>
      rw [hpos] at hok
      dsimp only at hok ⊢
      have hgj_v : (gQ (s.get j)).Valid := hgV _ (hs.get j)
      have hj_posR : 0 < (gQ (s.get j)).toReal :=
        (QPair.isPos_true_iff hgj_v).mp (findFirstPos8_some hpos)
      have hj_pos : 0 < ⟪a, s.toE7 j⟫ - b := by rwa [hg _ (hs.get j)] at hj_posR
      cases hneg : findFirstNeg8 (fun k => gQ (s.get k)) with
      | none =>
        rw [hneg] at hok
        dsimp only at hok ⊢
        have hall : ∀ k : Fin 8, 0 ≤ ⟪a, s.toE7 k⟫ - b := fun k => by
          have hfk_v : (gQ (s.get k)).Valid := hgV _ (hs.get k)
          have hge := (QPair.isNeg_false_iff hfk_v).mp (findFirstNeg8_none hneg k)
          rwa [hg _ (hs.get k)] at hge
        let cj : Fin 8 → ℝ := fun k => if k = j then 1 else 0
        have hcj_ne : ∃ p q : Fin 8, cj p ≠ cj q := by
          obtain ⟨q, hqj⟩ : ∃ q : Fin 8, q ≠ j := by
            by_cases hj0 : j = 0
            · exact ⟨1, by subst hj0; decide⟩
            · exact ⟨0, Ne.symm hj0⟩
          exact ⟨j, q, by simp [cj, hqj]⟩
        have hnull : volume (affineSimplex7 s.toE7 ∩ H) = 0 := by
          refine measure_mono_null ?_ (volume_affineMap7_hyperplane hdet cj hcj_ne)
          rintro x ⟨⟨t, ht, rfl⟩, hxH⟩
          refine ⟨t, ⟨ht, ?_⟩, rfl⟩
          have hsum1 : ∑ k : Fin 8, bary7 t k = 1 := by rw [Fin.sum_univ_succ]; simp [bary7]
          have hbnn : ∀ k : Fin 8, 0 ≤ bary7 t k := fun k => by
            refine Fin.cases ?_ (fun m => ht.1 m) k
            simp [bary7]; linarith [ht.2]
          have hle0 : ∑ k : Fin 8, bary7 t k * (⟪a, s.toE7 k⟫ - b) ≤ 0 := by
            have hmem : ⟪a, affineMap7 s.toE7 t⟫ - b ≤ 0 := hxH
            rw [affineMap7_eq_bary, inner_sum] at hmem
            have hcomb : (∑ k : Fin 8, ⟪a, bary7 t k • s.toE7 k⟫) - b =
                ∑ k : Fin 8, bary7 t k * (⟪a, s.toE7 k⟫ - b) := by
              simp_rw [inner_smul_right, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
            linarith
          have hterm_le : bary7 t j * (⟪a, s.toE7 j⟫ - b) ≤ 0 := by
            have hle := Finset.single_le_sum
              (f := fun k : Fin 8 => bary7 t k * (⟪a, s.toE7 k⟫ - b))
              (fun k _ => mul_nonneg (hbnn k) (hall k)) (Finset.mem_univ j)
            linarith
          have hbj0 : bary7 t j = 0 := by
            have hnn := hbnn j
            by_contra hne
            have hpos_b : 0 < bary7 t j := lt_of_le_of_ne hnn (Ne.symm hne)
            exact not_lt.mpr hterm_le (mul_pos hpos_b hj_pos)
          rw [Finset.sum_eq_single j]
          · simp [cj, hbj0]
          · intro k _ hkj; simp [cj, hkj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        refine ⟨QPair.zero_valid, QPair.zero_valid, ?_, ?_⟩
        · rw [hnull, QPair.zero_toReal]; simp
        · rw [Measure.restrict_eq_zero.mpr hnull, QPair.zero_toReal]; simp
      | some i =>
        rw [hneg] at hok
        dsimp only at hok ⊢
        have hgi_v : (gQ (s.get i)).Valid := hgV _ (hs.get i)
        have hi_negR : (gQ (s.get i)).toReal < 0 :=
          (QPair.isNeg_true_iff hgi_v).mp (findFirstNeg8_some hneg)
        have hij : i ≠ j := by
          intro h; subst h; linarith
        set gi := gQ (s.get i)
        set gj := gQ (s.get j)
        have hdiff_v : (gj.sub gi).Valid := QPair.sub_valid hgj_v hgi_v
        have hdiff_posR : 0 < (gj.sub gi).toReal := by
          rw [QPair.sub_toReal hgj_v hgi_v]; linarith
        have hdiff_nz : (gj.sub gi).num ≠ 0 := by
          intro h0
          have hzr : (gj.sub gi).toReal = 0 := by simp [QPair.toReal, h0]
          linarith
        set tQ : QPair := gi.neg.div (gj.sub gi)
        have htQ_v : tQ.Valid := QPair.div_valid (QPair.neg_valid hgi_v) hdiff_nz
        have htR_eq : tQ.toReal = (-gi.toReal) / (gj.toReal - gi.toReal) := by
          rw [QPair.div_toReal (QPair.neg_valid hgi_v) hdiff_v hdiff_nz,
              QPair.neg_toReal, QPair.sub_toReal hgj_v hgi_v]
        have htR_pos : 0 < tQ.toReal := by
          rw [htR_eq]; exact div_pos (by linarith) (by linarith)
        have htR_lt1 : tQ.toReal < 1 := by
          rw [htR_eq, div_lt_one (by linarith)]; linarith
        set wQ : V7Q := V7Q.lerp tQ (s.get i) (s.get j)
        have hwQ_v : wQ.Valid := V7Q.Valid.lerp htQ_v (hs.get i) (hs.get j)
        have hok1 : (clipSimplexQ fuel (s.set j wQ) (volQ.mul tQ) gQ).1 = true := by
          simpa using (Bool.and_eq_true _ _).mp hok |>.1
        have hok2 : (clipSimplexQ fuel (s.set i wQ) (volQ.mul (QPair.one.sub tQ)) gQ).1 = true := by
          simpa using (Bool.and_eq_true _ _).mp hok |>.2
        obtain ⟨hdet1, hdet2, hunion, hinter⟩ :=
          simplex_edge_bisect hdet hij htR_pos htR_lt1
        have hwE : wQ.toE7 = (1 - tQ.toReal) • s.toE7 i + tQ.toReal • s.toE7 j :=
          V7Q_toE7_lerp htQ_v (hs.get i) (hs.get j)
        have hs1E : (s.set j wQ).toE7 = Function.update s.toE7 j ((1 - tQ.toReal) • s.toE7 i + tQ.toReal • s.toE7 j) := by
          rw [S8Q_toE7_set, hwE]
        have hs2E : (s.set i wQ).toE7 = Function.update s.toE7 i ((1 - tQ.toReal) • s.toE7 i + tQ.toReal • s.toE7 j) := by
          rw [S8Q_toE7_set, hwE]
        rw [← hs1E] at hdet1 hunion hinter
        rw [← hs2E] at hdet2 hunion hinter
        have hdet1_ne : (edgeMat7 (s.set j wQ).toE7).det ≠ 0 := by
          rw [hdet1]; exact mul_ne_zero htR_pos.ne' hdet
        have hdet2_ne : (edgeMat7 (s.set i wQ).toE7).det ≠ 0 := by
          rw [hdet2]; exact mul_ne_zero (by linarith) hdet
        have hvol1_v : (volQ.mul tQ).Valid := QPair.mul_valid hvol_v htQ_v
        have hvol2_v : (volQ.mul (QPair.one.sub tQ)).Valid :=
          QPair.mul_valid hvol_v (QPair.sub_valid QPair.one_valid htQ_v)
        have hvol1 : |(edgeMat7 (s.set j wQ).toE7).det| / 5040 = (volQ.mul tQ).toReal := by
          rw [hdet1, abs_mul, abs_of_pos htR_pos, QPair.mul_toReal hvol_v htQ_v, ← hvol]; ring
        have hvol2 : |(edgeMat7 (s.set i wQ).toE7).det| / 5040 = (volQ.mul (QPair.one.sub tQ)).toReal := by
          rw [hdet2, abs_mul, abs_of_pos (by linarith),
              QPair.mul_toReal hvol_v (QPair.sub_valid QPair.one_valid htQ_v),
              QPair.sub_toReal QPair.one_valid htQ_v, QPair.one_toReal, ← hvol]; ring
        obtain ⟨hv1_v, hi1_v, hv1, hi1⟩ :=
          ih (s.set j wQ) (volQ.mul tQ) (hs.set hwQ_v j) hvol1_v hdet1_ne hvol1 hok1
        obtain ⟨hv2_v, hi2_v, hv2, hi2⟩ :=
          ih (s.set i wQ) (volQ.mul (QPair.one.sub tQ)) (hs.set hwQ_v i) hvol2_v hdet2_ne hvol2 hok2
        let A1 := affineSimplex7 (s.set j wQ).toE7 ∩ H
        let A2 := affineSimplex7 (s.set i wQ).toE7 ∩ H
        have hA_union : affineSimplex7 s.toE7 ∩ H = A1 ∪ A2 := by
          rw [hunion, Set.union_inter_distrib_right]
        have hA_inter : volume (A1 ∩ A2) = 0 := by
          refine measure_mono_null ?_ hinter
          rintro x ⟨⟨hx1, _⟩, ⟨hx2, _⟩⟩; exact ⟨hx1, hx2⟩
        have hA1_cpt : IsCompact A1 := (haff_cpt _).inter_right hH_cl
        have hA2_cpt : IsCompact A2 := (haff_cpt _).inter_right hH_cl
        rw [hA_union]
        refine ⟨QPair.add_valid hv1_v hv2_v, QPair.add_valid hi1_v hi2_v, ?_, ?_⟩
        · rw [QPair.add_toReal hv1_v hv2_v]
          have h := measure_union_add_inter (μ := volume) A1 hA2_cpt.measurableSet
          rw [hA_inter, add_zero] at h
          rw [h, ENNReal.toReal_add hA1_cpt.measure_lt_top.ne hA2_cpt.measure_lt_top.ne, hv1, hv2]
        · rw [QPair.add_toReal hi1_v hi2_v]
          have hint1 : IntegrableOn (fun x : E 7 => ‖x‖ ^ 2) A1 :=
            (continuous_norm.pow 2).continuousOn.integrableOn_compact hA1_cpt
          have hint2 : IntegrableOn (fun x : E 7 => ‖x‖ ^ 2) A2 :=
            (continuous_norm.pow 2).continuousOn.integrableOn_compact hA2_cpt
          rw [setIntegral_union_null hA_inter hA2_cpt.measurableSet hint1 hint2, hi1, hi2]

private lemma edgeMat7_s0VertsQ_det : (edgeMat7 s0VertsQ.toE7).det = (1 / 64 : ℝ) := by
  have hut : (edgeMat7 s0VertsQ.toE7).IsUpperTriangular := by
    intro i j hij
    have hlt' : j.val < i.val := hij
    fin_cases i <;> fin_cases j <;> dsimp at hlt' <;>
      first | omega |
              (simp [edgeMat7, s0VertsQ, S8Q.toE7, S8Q.get, V7Q.toE7, V7Q.get,
                     QPair.zero, QPair.one, QPair.half, QPair.toReal])
  rw [Matrix.det_of_isUpperTriangular hut]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, edgeMat7, Matrix.of_apply,
    s0VertsQ, S8Q.toE7, S8Q.get, V7Q.toE7, V7Q.get, PiLp.sub_apply,
    QPair.zero, QPair.one, QPair.half, QPair.toReal]
  norm_num

private lemma affineSimplex7_s0VertsQ : affineSimplex7 s0VertsQ.toE7 = d7S0 := by
  have hc : ∀ (t : Fin 7 → ℝ) (r : Fin 7), affineMap7 s0VertsQ.toE7 t r =
      if r = 0 then t 0 + (1 / 2 : ℝ) * (t 1 + t 2 + t 3 + t 4 + t 5 + t 6)
      else if r = 1 then (1 / 2 : ℝ) * (t 1 + t 2 + t 3 + t 4 + t 5 + t 6)
      else if r = 2 then (1 / 2 : ℝ) * (t 2 + t 3 + t 4 + t 5 + t 6)
      else if r = 3 then (1 / 2 : ℝ) * (t 3 + t 4 + t 5 + t 6)
      else if r = 4 then (1 / 2 : ℝ) * (t 4 + t 5 + t 6)
      else if r = 5 then (1 / 2 : ℝ) * (t 5 + t 6)
      else (1 / 2 : ℝ) * t 6 := by
    intro t r
    fin_cases r <;>
      simp [affineMap7, Fin.sum_univ_succ, s0VertsQ, S8Q.toE7, S8Q.get, V7Q.toE7, V7Q.get,
            QPair.zero, QPair.one, QPair.half, QPair.toReal] <;>
      ring
  ext x
  simp only [affineSimplex7, Set.mem_image, stdSimplex, d7S0, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ⟨ht0, htsum⟩, rfl⟩
    have hsum_exp : t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 ≤ 1 := by
      simpa [Fin.sum_univ_succ, add_assoc] using htsum
    refine ⟨?_, ?_, ?_⟩
    · rw [hc t 0, hc t 1]; simp; linarith
    · rw [hc t 6]; simp; linarith [ht0 6]
    · intro i
      fin_cases i <;> rw [hc t _, hc t _] <;> simp <;>
        linarith [ht0 0, ht0 1, ht0 2, ht0 3, ht0 4, ht0 5]
  · rintro ⟨hx01, hx6, hdec⟩
    let t : Fin 7 → ℝ := ![x 0 - x 1, 2 * (x 1 - x 2), 2 * (x 2 - x 3),
                           2 * (x 3 - x 4), 2 * (x 4 - x 5), 2 * (x 5 - x 6), 2 * x 6]
    have h0 : x 1 ≤ x 0 := hdec 0
    have h1 : x 2 ≤ x 1 := hdec 1
    have h2 : x 3 ≤ x 2 := hdec 2
    have h3 : x 4 ≤ x 3 := hdec 3
    have h4 : x 5 ≤ x 4 := hdec 4
    have h5 : x 6 ≤ x 5 := hdec 5
    refine ⟨t, ⟨?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i
      · simp [t]; linarith
      · simp [t]; linarith
      · simp [t]; linarith
      · simp [t]; linarith
      · simp [t]; linarith
      · simp [t]; linarith
      · simp [t]; linarith
    · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, t, Matrix.cons_val_zero, Matrix.cons_val_succ]
      linarith
    · ext r
      fin_cases r <;> rw [hc t] <;> simp [t] <;> ring

/-- Exact normalized second moment of the 7D non-lattice periodic quantizer `D_7^+`:
    `G(D_7^+) = 178751 / 2457600 = 0.0727339680989583...`. -/
theorem d7Plus_exact_G : G_d7Plus = (178751 / 2457600 : ℝ) := by
  have hs0_v : s0VertsQ.Valid := by decide
  have hvol0_v : (⟨1, 322560⟩ : QPair).Valid := by decide
  have hdet_ne : (edgeMat7 s0VertsQ.toE7).det ≠ 0 := by
    rw [edgeMat7_s0VertsQ_det]; norm_num
  have hvol_s0 : |(edgeMat7 s0VertsQ.toE7).det| / 5040 = (⟨1, 322560⟩ : QPair).toReal := by
    rw [edgeMat7_s0VertsQ_det]; simp only [QPair.toReal]; norm_num
  have h74_v : (⟨7, 4⟩ : QPair).Valid := by decide
  have hsum7 : ∀ f : Fin 7 → ℝ, ∑ i : Fin 7, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := fun f => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6))))) = _
    ring
  -- 1. Certify `(vol, I2)` of `d7CPlus` via `clipSimplexQ_sound`
  let aPlus : E 7 := WithLp.toLp 2 (fun _ : Fin 7 => (1 : ℝ))
  have hgPlusV : ∀ x : V7Q, x.Valid → (gPlusQ x).Valid := fun x hx =>
    QPair.sub_valid (QPair.add_valid (QPair.add_valid (QPair.add_valid (QPair.add_valid
      (QPair.add_valid (QPair.add_valid hx.1 hx.2.1) hx.2.2.1) hx.2.2.2.1) hx.2.2.2.2.1)
      hx.2.2.2.2.2.1) hx.2.2.2.2.2.2) h74_v
  have hgPlus : ∀ x : V7Q, x.Valid → (gPlusQ x).toReal = ⟪aPlus, x.toE7⟫ - (7 / 4 : ℝ) := by
    intro x hx
    unfold gPlusQ
    have h01 := QPair.add_valid hx.1 hx.2.1
    have h02 := QPair.add_valid h01 hx.2.2.1
    have h03 := QPair.add_valid h02 hx.2.2.2.1
    have h04 := QPair.add_valid h03 hx.2.2.2.2.1
    have h05 := QPair.add_valid h04 hx.2.2.2.2.2.1
    have h06 := QPair.add_valid h05 hx.2.2.2.2.2.2
    rw [QPair.sub_toReal h06 h74_v, QPair.add_toReal h05 hx.2.2.2.2.2.2,
        QPair.add_toReal h04 hx.2.2.2.2.2.1, QPair.add_toReal h03 hx.2.2.2.2.1,
        QPair.add_toReal h02 hx.2.2.2.1, QPair.add_toReal h01 hx.2.2.1,
        QPair.add_toReal hx.1 hx.2.1]
    rw [PiLp.inner_apply, hsum7]
    simp only [aPlus, V7Q.toE7, V7Q.get, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial,
      mul_one]
    change (((((x.c0.toReal + x.c1.toReal) + x.c2.toReal) + x.c3.toReal) +
      x.c4.toReal) + x.c5.toReal) + x.c6.toReal - ((7 : ℤ) / (4 : ℕ) : ℝ) =
      x.c0.toReal + x.c1.toReal + x.c2.toReal + x.c3.toReal + x.c4.toReal +
        x.c5.toReal + x.c6.toReal - 7 / 4
    push_cast; ring
  have hCP_set : affineSimplex7 s0VertsQ.toE7 ∩ {x : E 7 | ⟪aPlus, x⟫ - (7 / 4 : ℝ) ≤ 0} = d7CPlus := by
    rw [affineSimplex7_s0VertsQ]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, d7CPlus, PiLp.inner_apply, aPlus,
      RCLike.inner_apply, conj_trivial, mul_one]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have hCP := clipSimplexQ_sound aPlus (7 / 4 : ℝ) gPlusQ hgPlusV hgPlus 8 s0VertsQ ⟨1, 322560⟩
    hs0_v hvol0_v hdet_ne hvol_s0 (by rw [clipPlusQ_eval])
  rw [hCP_set, clipPlusQ_eval] at hCP
  -- 2. Certify `(vol, I2)` of `d7CMinus` via `clipSimplexQ_sound`
  let aMinus : E 7 := WithLp.toLp 2 (fun i : Fin 7 => if i = 6 then (-1 : ℝ) else 1)
  have hgMinusV : ∀ x : V7Q, x.Valid → (gMinusQ x).Valid := fun x hx =>
    QPair.sub_valid (QPair.sub_valid (QPair.add_valid (QPair.add_valid (QPair.add_valid
      (QPair.add_valid (QPair.add_valid hx.1 hx.2.1) hx.2.2.1) hx.2.2.2.1) hx.2.2.2.2.1)
      hx.2.2.2.2.2.1) hx.2.2.2.2.2.2) h74_v
  have hgMinus : ∀ x : V7Q, x.Valid → (gMinusQ x).toReal = ⟪aMinus, x.toE7⟫ - (7 / 4 : ℝ) := by
    intro x hx
    unfold gMinusQ
    have h01 := QPair.add_valid hx.1 hx.2.1
    have h02 := QPair.add_valid h01 hx.2.2.1
    have h03 := QPair.add_valid h02 hx.2.2.2.1
    have h04 := QPair.add_valid h03 hx.2.2.2.2.1
    have h05 := QPair.add_valid h04 hx.2.2.2.2.2.1
    have h06 := QPair.sub_valid h05 hx.2.2.2.2.2.2
    rw [QPair.sub_toReal h06 h74_v, QPair.sub_toReal h05 hx.2.2.2.2.2.2,
        QPair.add_toReal h04 hx.2.2.2.2.2.1, QPair.add_toReal h03 hx.2.2.2.2.1,
        QPair.add_toReal h02 hx.2.2.2.1, QPair.add_toReal h01 hx.2.2.1,
        QPair.add_toReal hx.1 hx.2.1]
    rw [PiLp.inner_apply, hsum7]
    simp only [aMinus, V7Q.toE7, V7Q.get, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
    change (((((x.c0.toReal + x.c1.toReal) + x.c2.toReal) + x.c3.toReal) +
      x.c4.toReal) + x.c5.toReal) - x.c6.toReal - ((7 : ℤ) / (4 : ℕ) : ℝ) =
      x.c0.toReal * (if (0 : Fin 7) = 6 then (-1 : ℝ) else 1) +
      x.c1.toReal * (if (1 : Fin 7) = 6 then (-1 : ℝ) else 1) +
      x.c2.toReal * (if (2 : Fin 7) = 6 then (-1 : ℝ) else 1) +
      x.c3.toReal * (if (3 : Fin 7) = 6 then (-1 : ℝ) else 1) +
      x.c4.toReal * (if (4 : Fin 7) = 6 then (-1 : ℝ) else 1) +
      x.c5.toReal * (if (5 : Fin 7) = 6 then (-1 : ℝ) else 1) +
      x.c6.toReal * (if (6 : Fin 7) = 6 then (-1 : ℝ) else 1) - 7 / 4
    norm_num; ring
  have hCM_set : affineSimplex7 s0VertsQ.toE7 ∩ {x : E 7 | ⟪aMinus, x⟫ - (7 / 4 : ℝ) ≤ 0} = d7CMinus := by
    rw [affineSimplex7_s0VertsQ]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, d7CMinus, PiLp.inner_apply, aMinus,
      RCLike.inner_apply, conj_trivial]
    rw [hsum7]
    have hsimp :
        x 0 * (if (0 : Fin 7) = 6 then (-1 : ℝ) else 1) +
        x 1 * (if (1 : Fin 7) = 6 then (-1 : ℝ) else 1) +
        x 2 * (if (2 : Fin 7) = 6 then (-1 : ℝ) else 1) +
        x 3 * (if (3 : Fin 7) = 6 then (-1 : ℝ) else 1) +
        x 4 * (if (4 : Fin 7) = 6 then (-1 : ℝ) else 1) +
        x 5 * (if (5 : Fin 7) = 6 then (-1 : ℝ) else 1) +
        x 6 * (if (6 : Fin 7) = 6 then (-1 : ℝ) else 1) =
        x 0 + x 1 + x 2 + x 3 + x 4 + x 5 - x 6 := by
      norm_num; ring
    change x ∈ d7S0 ∧
        (x 0 * (if (0 : Fin 7) = 6 then (-1 : ℝ) else 1) +
         x 1 * (if (1 : Fin 7) = 6 then (-1 : ℝ) else 1) +
         x 2 * (if (2 : Fin 7) = 6 then (-1 : ℝ) else 1) +
         x 3 * (if (3 : Fin 7) = 6 then (-1 : ℝ) else 1) +
         x 4 * (if (4 : Fin 7) = 6 then (-1 : ℝ) else 1) +
         x 5 * (if (5 : Fin 7) = 6 then (-1 : ℝ) else 1) +
         x 6 * (if (6 : Fin 7) = 6 then (-1 : ℝ) else 1)) - 7 / 4 ≤ 0 ↔ _
    rw [hsimp]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have hCM := clipSimplexQ_sound aMinus (7 / 4 : ℝ) gMinusQ hgMinusV hgMinus 8 s0VertsQ ⟨1, 322560⟩
    hs0_v hvol0_v hdet_ne hvol_s0 (by rw [clipMinusQ_eval])
  rw [hCM_set, clipMinusQ_eval] at hCM
  -- 3. Combine via `d7PlusPoly_vol_and_i2`: `vol(d7PlusPoly) = 1 = vol(voronoiD7Plus)`
  obtain ⟨hvolP, hi2P⟩ := d7PlusPoly_vol_and_i2
  rw [hCP.2.2.1, hCM.2.2.1] at hvolP
  rw [hCP.2.2.2, hCM.2.2.2] at hi2P
  have hvolP_one : (volume d7PlusPoly).toReal = 1 := by
    rw [hvolP]; simp only [QPair.toReal]; norm_num
  have hi2P_val : (∫ x in d7PlusPoly, ‖x‖ ^ 2) = (1251257 / 2457600 : ℝ) := by
    rw [hi2P]; simp only [QPair.toReal]; norm_num
  -- 4. Since `voronoiD7Plus ⊆ d7PlusPoly` and both have finite volume `1`, they agree a.e.
  have hpoly_meas : MeasurableSet d7PlusPoly := by
    have hcont_coord : ∀ k : Fin 7, Continuous (fun x : E 7 => x k) :=
      fun k => PiLp.continuous_apply 2 (fun _ : Fin 7 => ℝ) k
    have hcl : IsClosed d7PlusPoly := by
      have h1 : IsClosed {x : E 7 | ∀ i j : Fin 7, i ≠ j → |x i| + |x j| ≤ 1} := by
        have : {x : E 7 | ∀ i j : Fin 7, i ≠ j → |x i| + |x j| ≤ 1} =
            ⋂ i : Fin 7, ⋂ j : Fin 7, ⋂ _ : i ≠ j, {x : E 7 | |x i| + |x j| ≤ 1} := by
          ext; simp
        rw [this]
        exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_le ((hcont_coord i).abs.add (hcont_coord j).abs) continuous_const
      have h2 : IsClosed {x : E 7 | ∀ s : Fin 7 → Bool, Even (Finset.univ.filter (fun i => s i = true)).card →
            (∑ i : Fin 7, if s i then -x i else x i) ≤ (7 / 4 : ℝ)} := by
        have : {x : E 7 | ∀ s : Fin 7 → Bool, Even (Finset.univ.filter (fun i => s i = true)).card →
              (∑ i : Fin 7, if s i then -x i else x i) ≤ (7 / 4 : ℝ)} =
            ⋂ s : Fin 7 → Bool, ⋂ _ : Even (Finset.univ.filter (fun i => s i = true)).card,
              {x : E 7 | (∑ i : Fin 7, if s i then -x i else x i) ≤ (7 / 4 : ℝ)} := by
          ext; simp
        rw [this]
        exact isClosed_iInter fun s => isClosed_iInter fun _ =>
          isClosed_le (continuous_finset_sum' _ fun i _ => by
            cases s i
            · exact hcont_coord i
            · exact (hcont_coord i).neg) continuous_const
      exact h1.inter h2
    exact hcl.measurableSet
  have hpoly_fin : volume d7PlusPoly ≠ ⊤ := by
    intro htop; rw [htop] at hvolP_one; norm_num at hvolP_one
  have hvor_fin : volume voronoiD7Plus ≠ ⊤ :=
    ne_top_of_le_ne_top hpoly_fin (measure_mono voronoiD7Plus_subset_poly)
  have hvol_eq : volume voronoiD7Plus = volume d7PlusPoly :=
    (ENNReal.toReal_eq_toReal_iff' hvor_fin hpoly_fin).mp (d7Plus_exact_volume.trans hvolP_one.symm)
  have hdiff_zero : volume (d7PlusPoly \ voronoiD7Plus) = 0 := by
    rw [measure_sdiff voronoiD7Plus_subset_poly measurableSet_voronoiD7Plus.nullMeasurableSet hvor_fin,
        hvol_eq, tsub_self]
  have hsub_empty : voronoiD7Plus \ d7PlusPoly = ∅ :=
    Set.sdiff_eq_empty.mpr voronoiD7Plus_subset_poly
  have hae_eq : (voronoiD7Plus : Set (E 7)) =ᵐ[volume] d7PlusPoly := by
    rw [ae_eq_set]
    exact ⟨by rw [hsub_empty, measure_empty], hdiff_zero⟩
  unfold G_d7Plus
  rw [Measure.restrict_congr_set hae_eq, hi2P_val]
  norm_num

/-- Equivalence of `G_d7Plus` with the `Metric.infDist` fundamental-domain normalized second moment
    `G_d7Plus_periodic` over `ZSpan.fundamentalDomain d7Basis` (averaging both cosets of `D_7^+`). -/
theorem G_d7Plus_eq_periodic_nsm : G_d7Plus_periodic = G_d7Plus := by
  have : VAddInvariantMeasure (Submodule.span ℤ (Set.range d7Basis)) (E 7) volume :=
    ⟨fun c s _ => by
      have : (fun x : E 7 => c +ᵥ x) = fun x => (c : E 7) + x := by
        ext x; rw [Submodule.vadd_def, vadd_eq_add]
      rw [this]; exact measure_preimage_add _ _ _⟩
  have hper : ∀ (g : lattice d7Basis) (x : E 7),
      Metric.infDist (g +ᵥ x) d7PlusSet ^ 2 = Metric.infDist x d7PlusSet ^ 2 := by
    have hle : ∀ (z : lattice d7Basis) (y : E 7),
        Metric.infDist (z +ᵥ y) d7PlusSet ≤ Metric.infDist y d7PlusSet := by
      intro z y
      have h0 : (0 : E 7) ∈ d7PlusSet := Or.inl (lattice d7Basis).zero_mem
      obtain ⟨p, hp, hd⟩ := isClosed_d7PlusSet.exists_infDist_eq_dist ⟨0, h0⟩ y
      rw [hd]
      have hmem : (z : E 7) + p ∈ d7PlusSet := d7PlusSet_add_lattice z.2 hp
      calc Metric.infDist (z +ᵥ y) d7PlusSet
          ≤ dist (z +ᵥ y) ((z : E 7) + p) := Metric.infDist_le_dist_of_mem hmem
        _ = dist y p := by
            rw [Submodule.vadd_def, vadd_eq_add, dist_add_left]
    intro g x
    have h1 := hle g x
    have h2 := hle (-g) (g +ᵥ x)
    rw [neg_vadd_vadd] at h2
    rw [le_antisymm h1 h2]
  have hfd_int :
      (∫ x in ZSpan.fundamentalDomain d7Basis, Metric.infDist x d7PlusSet ^ 2) =
      ∫ x in voronoiD7Plus ∪ d7Tau '' voronoiD7Plus, Metric.infDist x d7PlusSet ^ 2 :=
    (ZSpan.isAddFundamentalDomain d7Basis volume).setIntegral_eq
      isAddFundamentalDomain_d7PlusUnion hper
  have hinf_vor : ∀ x ∈ voronoiD7Plus, Metric.infDist x d7PlusSet ^ 2 = ‖x‖ ^ 2 := by
    intro x hx
    have h0 : (0 : E 7) ∈ d7PlusSet := Or.inl (lattice d7Basis).zero_mem
    have hle : Metric.infDist x d7PlusSet ≤ ‖x‖ := by
      simpa [dist_zero_right] using Metric.infDist_le_dist_of_mem (x := x) h0
    have hge : ‖x‖ ≤ Metric.infDist x d7PlusSet := by
      obtain ⟨p, hp, hd⟩ := isClosed_d7PlusSet.exists_infDist_eq_dist ⟨0, h0⟩ x
      rw [hd, dist_eq_norm]
      exact hx p hp
    rw [le_antisymm hle hge]
  have hinf_tau : ∀ x ∈ d7Tau '' voronoiD7Plus, Metric.infDist x d7PlusSet ^ 2 = ‖d7Tau x‖ ^ 2 := by
    intro x hx
    have hhalf : d7Half ∈ d7PlusSet := Or.inr (by simp [(lattice d7Basis).zero_mem])
    have hnorm_tau : ‖d7Tau x‖ = ‖x - d7Half‖ := by
      have : d7Tau x = -(x - d7Half) := by simp [d7Tau]
      rw [this, norm_neg]
    have hle : Metric.infDist x d7PlusSet ≤ ‖d7Tau x‖ := by
      rw [hnorm_tau, ← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hhalf
    have hge : ‖d7Tau x‖ ≤ Metric.infDist x d7PlusSet := by
      rw [hnorm_tau]
      have h0 : (0 : E 7) ∈ d7PlusSet := Or.inl (lattice d7Basis).zero_mem
      obtain ⟨p, hp, hd⟩ := isClosed_d7PlusSet.exists_infDist_eq_dist ⟨0, h0⟩ x
      rw [hd, dist_eq_norm]
      exact mem_d7Tau_image_voronoiD7Plus.mp hx p hp
    rw [le_antisymm hle hge]
  have hcompact_vor : IsCompact voronoiD7Plus := by
    have hsub : voronoiD7Plus ⊆ Metric.closedBall (0 : E 7) (Real.sqrt 7) := by
      intro x hx
      have hxp : x ∈ d7PlusPoly := voronoiD7Plus_subset_poly hx
      simp only [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖x‖ ^ 2 ≤ 7 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hterm : ∀ i : Fin 7, ‖x i‖ ^ 2 ≤ (1 : ℝ) := fun i => by
          let j : Fin 7 := if i = 0 then 1 else 0
          have hij : i ≠ j := by
            dsimp [j]; split_ifs with h
            · subst h; decide
            · exact h
          have h1 := hxp.1 i j hij
          have hle1 : |x i| ≤ 1 := by linarith [abs_nonneg (x j)]
          rw [Real.norm_eq_abs]
          nlinarith [abs_nonneg (x i)]
        calc ∑ i : Fin 7, ‖x i‖ ^ 2 ≤ ∑ _i : Fin 7, (1 : ℝ) := Finset.sum_le_sum fun i _ => hterm i
          _ = 7 := by norm_num
      have hsqrt : ‖x‖ ^ 2 ≤ Real.sqrt 7 ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; exact hsq
      nlinarith [norm_nonneg x, Real.sqrt_nonneg 7]
    exact (isCompact_closedBall (0 : E 7) (Real.sqrt 7)).of_isClosed_subset isClosed_voronoiD7Plus hsub
  have hcont_tau : Continuous d7Tau := continuous_const.sub continuous_id
  have hcompact_tau : IsCompact (d7Tau '' voronoiD7Plus) := hcompact_vor.image hcont_tau
  have hcont_f : Continuous (fun x : E 7 => Metric.infDist x d7PlusSet ^ 2) :=
    (Metric.continuous_infDist_pt d7PlusSet).pow 2
  have hint0 : IntegrableOn (fun x : E 7 => Metric.infDist x d7PlusSet ^ 2) voronoiD7Plus volume :=
    hcont_f.continuousOn.integrableOn_compact hcompact_vor
  have hint1 : IntegrableOn (fun x : E 7 => Metric.infDist x d7PlusSet ^ 2) (d7Tau '' voronoiD7Plus) volume :=
    hcont_f.continuousOn.integrableOn_compact hcompact_tau
  have hmeas_tau : MeasurableSet (d7Tau '' voronoiD7Plus) := hcompact_tau.isClosed.measurableSet
  have hinter_zero : volume (voronoiD7Plus ∩ d7Tau '' voronoiD7Plus) = 0 := by
    have hne : (0 : E 7) ≠ d7Half := fun h => by
      have h0 := congrArg (fun v : E 7 => v 0) h
      simp [d7Half] at h0
    refine measure_mono_null ?_ (volume_eq_dist_hyperplane hne)
    rintro x ⟨hx0, hx1⟩
    simp only [Set.mem_ofPred_eq, sub_zero]
    have h1 := hx0 d7Half (Or.inr (by simp [(lattice d7Basis).zero_mem]))
    have h2 := mem_d7Tau_image_voronoiD7Plus.mp hx1 0 (Or.inl (lattice d7Basis).zero_mem)
    rw [sub_zero] at h2
    exact le_antisymm h1 h2
  have hemb_tau : MeasurableEmbedding d7Tau := by
    have heq : d7Tau = (Homeomorph.neg (E 7)).trans (Homeomorph.addLeft d7Half) := by
      ext x; simp [d7Tau, sub_eq_add_neg]
    rw [heq]
    exact ((Homeomorph.neg (E 7)).trans (Homeomorph.addLeft d7Half)).measurableEmbedding
  have hint_vor_eq :
      ∫ x in voronoiD7Plus, Metric.infDist x d7PlusSet ^ 2 =
      ∫ x in voronoiD7Plus, ‖x‖ ^ 2 :=
    setIntegral_congr_fun measurableSet_voronoiD7Plus hinf_vor
  have hint_tau_eq :
      ∫ x in d7Tau '' voronoiD7Plus, Metric.infDist x d7PlusSet ^ 2 =
      ∫ x in voronoiD7Plus, ‖x‖ ^ 2 := by
    rw [setIntegral_congr_fun hmeas_tau hinf_tau,
        measurePreserving_d7Tau.setIntegral_image_emb hemb_tau]
    refine setIntegral_congr_fun measurableSet_voronoiD7Plus fun x _ => ?_
    rw [d7Tau_invol]
  unfold G_d7Plus_periodic G_d7Plus
  rw [hfd_int, setIntegral_union_null hinter_zero hmeas_tau hint0 hint1,
      hint_vor_eq, hint_tau_eq, covol_d7Basis]
  norm_num
  ring

-- ============================================================================
-- Part III: Headline Zero-MC Pure-Lean Separation Theorems G(D_7^+) < G(E_7^*)
-- ============================================================================

/-- **Headline Theorem (Zero-MC, Pure Lean 4 + Mathlib, zero Arb/C++/discretization):**
    For *every* basis `b` of `E_7^*` in `ℝ^7` (with scaled integer Gram matrix `e7DualGram`),
    the 7D periodic non-lattice quantizer `D_7^+` strictly beats `E_7^*` by more than `1.39 × 10^-5`:
    `G(D_7^+) + 139 / 10000000 < G(E_7^*)`. -/
theorem d7Plus_lt_e7Dual_zero_mc (b : Module.Basis (Fin 7) ℝ (E 7))
    (hA : gram b = e7DualGram.map (Int.cast : ℤ → ℝ)) :
    G_d7Plus + (139 / 10000000 : ℝ) < G b := by
  have h1 := d7Plus_exact_G
  have h2 := e7Dual_G_lb b hA
  linarith

/-- Periodic fundamental-domain separation directly in terms of `Metric.infDist` over
    `ZSpan.fundamentalDomain d7Basis` (`G_d7Plus_periodic + 139 / 10000000 < G b`). -/
theorem d7Plus_periodic_nsm_lt_e7Dual (b : Module.Basis (Fin 7) ℝ (E 7))
    (hA : gram b = e7DualGram.map (Int.cast : ℤ → ℝ)) :
    G_d7Plus_periodic + (139 / 10000000 : ℝ) < G b := by
  rw [G_d7Plus_eq_periodic_nsm]
  exact d7Plus_lt_e7Dual_zero_mc b hA

/-- Strict separation `G(D_7^+) < G(E_7^*)` for every `E_7^*` basis. -/
theorem d7Plus_lt_e7Dual_strict (b : Module.Basis (Fin 7) ℝ (E 7))
    (hA : gram b = e7DualGram.map (Int.cast : ℤ → ℝ)) :
    G_d7Plus < G b := by
  linarith [d7Plus_lt_e7Dual_zero_mc b hA]

/-- Unconditional concrete separation on the explicit Cholesky basis `e7DualBasis`. -/
theorem d7Plus_lt_e7Dual_concrete :
    G_d7Plus + (139 / 10000000 : ℝ) < G e7DualBasis :=
  d7Plus_lt_e7Dual_zero_mc e7DualBasis gram_e7DualBasis

end

end LatticeQuantizer
