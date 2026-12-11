import LatticeQuantizer.PhiForm
import LatticeQuantizer.FieldE
import LatticeQuantizer.Formula1
import LatticeQuantizer.Criterion
import LatticeQuantizer.ThmA

/-!
# Field (e): the identity `c d = ∑ h_z J_z` of (6), and `c < E/n` from (3) and (5)

* `cd_identity` (the "Second order" bullet of the proof of Theorem B): under `SymmetryHyp`, if
  `Φ_L = c tr(K²)` on `Sym₀` then `c (n-1)(n+2)/2 = ∑_{z ∈ Z₀} (‖z‖/2) J_z`.
  Route: by `isotropic_of_invariant`, `Φ_L(K) = a tr(K²) + c' (tr K)²` on `Sym`; `Φ_L(I) = 0`
  (the integrand `⟪p - z/2, z⟫` vanishes on `H_z`) gives `c' = -a/n`; summing over the frame
  `E_ij` and using `∑_{ij} ⟪y, E_ij z⟫² = ‖y‖²‖z‖²/2` for `y ⊥ z` gives the identity.
  (The written proof sums over an orthonormal basis of `Sym₀`; the frame of `Sym` plus `Φ_L(I) = 0` is
  equivalent and avoids constructing that basis.)
* `c_lt_of_eq3`: identities (3) + inequality (5) ⟹ `c < E/n`.
-/

open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace LatticeQuantizer
variable {n : ℕ} (b : Module.Basis (Fin n) ℝ (E n))

theorem coord_sq_sum (y z : E n) (hyz : ⟪y, z⟫ = 0) :
    ∑ i, ∑ j, ⟪y, Ef i j z⟫ ^ 2 = ‖y‖ ^ 2 * ‖z‖ ^ 2 / 2 := by
  set yy : Fin n → ℝ := fun i => ⟪(ob : OrthonormalBasis (Fin n) ℝ (E n)) i, y⟫
  set zz : Fin n → ℝ := fun i => ⟪(ob : OrthonormalBasis (Fin n) ℝ (E n)) i, z⟫
  have hy : ∑ i, yy i ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← (ob : OrthonormalBasis (Fin n) ℝ (E n)).sum_inner_mul_inner y y]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [yy]; rw [real_inner_comm]; ring
  have hz : ∑ i, zz i ^ 2 = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← (ob : OrthonormalBasis (Fin n) ℝ (E n)).sum_inner_mul_inner z z]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [zz]; rw [real_inner_comm]; ring
  have hyz' : ∑ i, yy i * zz i = 0 := by
    rw [← hyz, ← (ob : OrthonormalBasis (Fin n) ℝ (E n)).sum_inner_mul_inner y z]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [yy, zz]; rw [real_inner_comm]
  have hterm : ∀ i j, ⟪y, Ef i j z⟫ = 2⁻¹ * (zz j * yy i + zz i * yy j) := by
    intro i j
    simp only [Ef_apply, inner_smul_right, inner_add_right, real_inner_smul_right, yy, zz]
    rw [real_inner_comm y (ob i), real_inner_comm y (ob j)]
  simp_rw [hterm]
  have expand : ∀ i j, (2⁻¹ * (zz j * yy i + zz i * yy j)) ^ 2 =
      4⁻¹ * (yy i ^ 2 * zz j ^ 2) + 4⁻¹ * (yy j ^ 2 * zz i ^ 2) +
        2⁻¹ * ((yy i * zz i) * (yy j * zz j)) := fun i j => by ring
  simp_rw [expand, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => yy j ^ 2 * zz i ^ 2)]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hy, hz, hyz']
  ring

theorem faceIntegral_congr (z : E n) {f g : E n → ℝ}
    (h : ∀ y : (ℝ ∙ z)ᗮ, f ((2⁻¹ : ℝ) • z + y) = g ((2⁻¹ : ℝ) • z + y)) :
    faceIntegral b z f = faceIntegral b z g :=
  integral_congr_ae (Filter.Eventually.of_forall fun y => h y)

theorem continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → E n → ℝ)
    (hf : ∀ i, Continuous (f i)) : Continuous (fun p => ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a).add ih

theorem faceIntegral_sum (z : E n) {ι : Type*} (s : Finset ι) (f : ι → E n → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    faceIntegral b z (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, faceIntegral b z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [faceIntegral]
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [faceIntegral_add b z (hf a) (continuous_sum_finset t f hf), ih]

theorem Bphi_one : Bphi b 1 1 = 0 := by
  rw [Bphi_apply]
  refine finsum_mem_eq_zero_of_forall_eq_zero fun z _ => ?_
  have : faceIntegral b z (phiInt z 1 1) = faceIntegral b z (fun _ => 0) := by
    refine faceIntegral_congr b z fun y => ?_
    have hy := Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2
    simp [phiInt, real_inner_comm, hy]
  rw [phiTerm, this, faceIntegral]; simp

theorem tr_Ef_sq (i j : Fin n) : tr (Ef i j ∘L Ef i j) = 2⁻¹ * (1 + if i = j then 1 else 0) := by
  rw [tr_comp_Ef _ (isSym_Ef i j), Ef_apply]
  simp only [inner_smul_right, inner_add_right, real_inner_smul_right, ob_inner, if_true]
  split_ifs with h <;> simp [h]

theorem tr_Ef (i j : Fin n) : tr (Ef i j) = if i = j then 1 else 0 := by
  have : Ef i j = (1 : E n →L[ℝ] E n) ∘L Ef i j := by ext; simp
  rw [this, tr_comp_Ef _ (IsSelfAdjoint.one _).isSymmetric]
  exact ob_inner i j

/-- **The identity in (6)**: `c d = ∑_z h_z J_z`, where `c` is the isotropy constant of `Φ_L`. -/
theorem cd_identity (hn : 2 ≤ n) {Γ : Set (E n ≃ₗᵢ[ℝ] E n)} (hΓ : SymmetryHyp b Γ) {c : ℝ}
    (hc : ∀ K, IsSym K → tr K = 0 → Phi b K = c * tr (K ∘L K)) :
    c * (((n : ℝ) - 1) * (n + 2) / 2) = ∑ᶠ z ∈ Z0 b, ‖z‖ / 2 * faceJ b z := by
  obtain ⟨a, c', h⟩ := isotropic_of_invariant b hΓ (Bphi b)
    (fun g hg A C => Bphi_conj b (hΓ.preserves g hg) A C)
  have hn' : (n : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                               linarith
  -- `c = a`, from `K = E_01`
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hca : c = a := by
    have h1 := hc (Ef i0 i1) (isSym_Ef i0 i1) (by rw [tr_Ef, if_neg h01])
    rw [Phi_eq_Bphi, h _ (isSym_Ef i0 i1), tr_Ef_sq, tr_Ef, if_neg h01] at h1
    linarith
  -- `c' = -a/n`, from `K = I` (`Φ_L(I) = 0`)
  have hc' : c' * n = -a := by
    have h1 := h 1 (IsSelfAdjoint.one _).isSymmetric
    rw [Bphi_one, tr_one] at h1
    have h11 : tr ((1 : E n →L[ℝ] E n) ∘L 1) = n := by
      rw [show (1 : E n →L[ℝ] E n) ∘L 1 = 1 by ext; simp, tr_one]
    rw [h11] at h1
    have : (n : ℝ) * (a + c' * n) = 0 := by linarith
    rcases mul_eq_zero.1 this with h2 | h2
    · exact absurd h2 hn'
    · linarith
  -- sum over the frame
  have hsum : ∑ i, ∑ j, Bphi b (Ef i j) (Ef i j) = a * (((n : ℝ) - 1) * (n + 2) / 2) := by
    simp_rw [h _ (isSym_Ef _ _), tr_Ef_sq, tr_Ef]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    simp only [ite_pow, one_pow, zero_pow two_ne_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have : c' = -a / n := by field_simp; linarith
    rw [this]; field_simp; ring
  have hZ := Z0_finite b
  have hframe : ∑ i, ∑ j, Bphi b (Ef i j) (Ef i j) = ∑ᶠ z ∈ Z0 b, ‖z‖ / 2 * faceJ b z := by
    simp_rw [Bphi_apply, finsum_mem_eq_finite_toFinset_sum _ hZ]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [phiTerm, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => (faceIntegral_sum b z Finset.univ
      (fun j => phiInt z (Ef i j) (Ef i j)) fun j => continuous_phiInt _ _ _).symm]
    rw [← faceIntegral_sum b z Finset.univ (fun i p => ∑ j, phiInt z (Ef i j) (Ef i j) p)
      fun i => continuous_sum_finset Finset.univ _ fun j => continuous_phiInt _ _ _]
    have : faceIntegral b z (fun p => ∑ i, ∑ j, phiInt z (Ef i j) (Ef i j) p) =
        faceIntegral b z (fun p => ‖z‖ ^ 2 / 2 * ‖p - (2⁻¹ : ℝ) • z‖ ^ 2) := by
      refine faceIntegral_congr b z fun y => ?_
      have hy := Submodule.mem_orthogonal_singleton_iff_inner_left.1 y.2
      simp only [phiInt, add_sub_cancel_left, ← sq]
      rw [coord_sq_sum _ _ hy]; ring
    rw [this, faceIntegral_const_mul, faceJ]
    rcases eq_or_ne ‖z‖ 0 with h0 | h0
    · simp [h0]
    · field_simp
  rw [hca, ← hsum, hframe]

theorem faceArea_nonneg (z : E n) : 0 ≤ faceArea b z :=
  integral_nonneg fun _ => zero_le_one

/-- **Field (e)** from identities (3), inequality (5) and the hypothesis of Theorem B. -/
theorem c_lt_of_eq3 (hn : 2 ≤ n) {Γ : Set (E n ≃ₗᵢ[ℝ] E n)} (hΓ : SymmetryHyp b Γ) {c : ℝ}
    (hc : ∀ K, IsSym K → tr K = 0 → Phi b K = c * tr (K ∘L K))
    (h3vol : covol b = (1 / n) * ∑ᶠ z ∈ Z0 b, ‖z‖ / 2 * faceArea b z)
    (h3E : secondMoment b =
      (1 / (n + 2)) * ∑ᶠ z ∈ Z0 b, ‖z‖ / 2 * ((‖z‖ / 2) ^ 2 * faceArea b z + faceJ b z))
    (h5 : G b < n * minNorm b / (2 * (n + 1) * (n + 2) * covol b ^ (2 / (n : ℝ)))) :
    c < secondMoment b / n := by
  have hZ := Z0_finite b
  have hcd := cd_identity b hn hΓ hc
  have hN : (0 : ℝ) < n := by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                              linarith
  rw [finsum_mem_eq_finite_toFinset_sum _ hZ] at hcd h3vol h3E
  have h6 := sum_hJ_le hZ.toFinset (fun z => ‖z‖ / 2) (faceJ b) (faceArea b) (lam := minNorm b) hN
    (fun z _ => by positivity) (fun z _ => faceArea_nonneg b z)
    (fun z hz => by
      have hz' : z ∈ Z0 b := hZ.mem_toFinset.1 hz
      have := minNorm_le b hz'.1 hz'.2.1
      nlinarith)
    h3vol h3E
  rw [← hcd] at h6
  have hvol := covol_pos b
  have hG : G b = secondMoment b / (n * covol b ^ (1 + 2 / (n : ℝ))) := by
    rw [G_eq_of_formula1 (formula1 b), Real.rpow_add hvol, Real.rpow_one]
    field_simp
  exact c_lt_of_bounds hn hvol h6 hG h5
end LatticeQuantizer
