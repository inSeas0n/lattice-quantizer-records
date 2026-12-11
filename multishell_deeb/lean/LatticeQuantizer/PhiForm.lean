import LatticeQuantizer.Whiteness
import LatticeQuantizer.Frame

/-!
# Field (d) from the hypothesis of Theorem B

* `Bphi`: the polarization of `Φ_L`, a bilinear form on operators (`Phi_eq_Bphi`); linearity uses
  that `Z₀` is finite and the face integrands are continuous on compact face sets.
* `Bphi_conj`: `Φ_L` is invariant under every orthogonal `g` preserving `L` (`g F_z = F_{gz}`,
  `g Z₀ = Z₀`, and `g` maps `(ℝ z)ᗮ` isometrically onto `(ℝ gz)ᗮ`).
* `phi_iso_of_symmetry`: under `SymmetryHyp`, `Φ_L(K) = a tr(K²)` on `Sym₀`.
-/

open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace LatticeQuantizer
variable {n : ℕ} (b : Module.Basis (Fin n) ℝ (E n))

theorem Z0_finite : (Z0 b).Finite := by
  have h := ZSpan.setFinite_inter b (Metric.isBounded_closedBall (x := (0 : E n))
    (r := 2 * coveringRadius b))
  refine h.subset fun z hz => ⟨?_, hz.1⟩
  simpa using hz.2.2

/-- The parameter set of `F_z` in `(ℝ z)ᗮ`. -/
def faceSet (z : E n) : Set (ℝ ∙ z)ᗮ := {y | (2⁻¹ : ℝ) • z + (y : E n) ∈ voronoi b}

theorem isCompact_faceSet (z : E n) : IsCompact (faceSet b z) := by
  have hc : Continuous fun y : (ℝ ∙ z)ᗮ => (2⁻¹ : ℝ) • z + (y : E n) :=
    continuous_const.add continuous_subtype_val
  refine Metric.isCompact_of_isClosed_isBounded ((isClosed_voronoi b).preimage hc) ?_
  refine isBounded_iff_forall_norm_le.2 ⟨∑ i, ‖b i‖ + ‖(2⁻¹ : ℝ) • z‖, fun y hy => ?_⟩
  have h1 := norm_le_of_mem_voronoi b hy
  have h2 : ‖(y : E n)‖ ≤ ‖(2⁻¹ : ℝ) • z + (y : E n)‖ + ‖(2⁻¹ : ℝ) • z‖ := by
    calc ‖(y : E n)‖ = ‖((2⁻¹ : ℝ) • z + (y : E n)) - (2⁻¹ : ℝ) • z‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  rw [Submodule.coe_norm] at *
  linarith

theorem integrableOn_faceSet (z : E n) {f : E n → ℝ} (hf : Continuous f) :
    IntegrableOn (fun y : (ℝ ∙ z)ᗮ => f ((2⁻¹ : ℝ) • z + (y : E n))) (faceSet b z) :=
  (hf.comp (continuous_const.add continuous_subtype_val)).continuousOn.integrableOn_compact
    (isCompact_faceSet b z)

theorem faceIntegral_add (z : E n) {f g : E n → ℝ} (hf : Continuous f) (hg : Continuous g) :
    faceIntegral b z (fun p => f p + g p) = faceIntegral b z f + faceIntegral b z g :=
  integral_add (integrableOn_faceSet b z hf) (integrableOn_faceSet b z hg)

theorem faceIntegral_const_mul (z : E n) (c : ℝ) (f : E n → ℝ) :
    faceIntegral b z (fun p => c * f p) = c * faceIntegral b z f :=
  integral_const_mul c _

/-- The integrand of the polarized `Φ_L`. -/
def phiInt (z : E n) (K K' : E n →L[ℝ] E n) (p : E n) : ℝ :=
  ⟪p - (2⁻¹ : ℝ) • z, K z⟫ * ⟪p - (2⁻¹ : ℝ) • z, K' z⟫

theorem continuous_phiInt (z : E n) (K K' : E n →L[ℝ] E n) : Continuous (phiInt z K K') :=
  ((continuous_id.sub continuous_const).inner continuous_const).mul
    ((continuous_id.sub continuous_const).inner continuous_const)

def phiTerm (z : E n) (K K' : E n →L[ℝ] E n) : ℝ := ‖z‖⁻¹ * faceIntegral b z (phiInt z K K')

theorem phiTerm_add_left (z : E n) (K₁ K₂ K' : E n →L[ℝ] E n) :
    phiTerm b z (K₁ + K₂) K' = phiTerm b z K₁ K' + phiTerm b z K₂ K' := by
  have : phiInt z (K₁ + K₂) K' = fun p => phiInt z K₁ K' p + phiInt z K₂ K' p := by
    ext p; simp [phiInt, inner_add_right]; ring
  rw [phiTerm, this, faceIntegral_add b z (continuous_phiInt z _ _) (continuous_phiInt z _ _)]
  simp only [phiTerm]; ring

theorem phiTerm_add_right (z : E n) (K K₁ K₂ : E n →L[ℝ] E n) :
    phiTerm b z K (K₁ + K₂) = phiTerm b z K K₁ + phiTerm b z K K₂ := by
  have : phiInt z K (K₁ + K₂) = fun p => phiInt z K K₁ p + phiInt z K K₂ p := by
    ext p; simp [phiInt, inner_add_right]; ring
  rw [phiTerm, this, faceIntegral_add b z (continuous_phiInt z _ _) (continuous_phiInt z _ _)]
  simp only [phiTerm]; ring

theorem phiTerm_smul_left (z : E n) (c : ℝ) (K K' : E n →L[ℝ] E n) :
    phiTerm b z (c • K) K' = c * phiTerm b z K K' := by
  have : phiInt z (c • K) K' = fun p => c * phiInt z K K' p := by
    ext p; simp [phiInt, real_inner_smul_right]; ring
  rw [phiTerm, this, faceIntegral_const_mul]
  simp only [phiTerm]; ring

theorem phiTerm_smul_right (z : E n) (c : ℝ) (K K' : E n →L[ℝ] E n) :
    phiTerm b z K (c • K') = c * phiTerm b z K K' := by
  have : phiInt z K (c • K') = fun p => c * phiInt z K K' p := by
    ext p; simp [phiInt, real_inner_smul_right]; ring
  rw [phiTerm, this, faceIntegral_const_mul]
  simp only [phiTerm]; ring

/-- `Φ_L` polarized: a bilinear form on operators. -/
def Bphi : LinearMap.BilinForm ℝ (E n →L[ℝ] E n) :=
  LinearMap.mk₂ ℝ (fun K K' => ∑ᶠ z ∈ Z0 b, phiTerm b z K K')
    (fun K₁ K₂ K' => by
      simp_rw [phiTerm_add_left]; exact finsum_mem_add_distrib (Z0_finite b))
    (fun c K K' => by
      simp_rw [phiTerm_smul_left, smul_eq_mul]; exact (mul_finsum_mem _ _).symm)
    (fun K K₁ K₂ => by
      simp_rw [phiTerm_add_right]; exact finsum_mem_add_distrib (Z0_finite b))
    (fun c K K' => by
      simp_rw [phiTerm_smul_right, smul_eq_mul]; exact (mul_finsum_mem _ _).symm)

theorem Bphi_apply (K K' : E n →L[ℝ] E n) : Bphi b K K' = ∑ᶠ z ∈ Z0 b, phiTerm b z K K' := rfl

theorem Phi_eq_Bphi (K : E n →L[ℝ] E n) : Phi b K = Bphi b K K := by
  rw [Bphi_apply, Phi]
  refine finsum_mem_congr rfl fun z _ => ?_
  rw [phiTerm]
  congr 2; ext p; rw [phiInt, sq]

/-- An orthogonal `g` maps `(ℝ w)ᗮ` isometrically onto `(ℝ (g w))ᗮ`. -/
def orthMap (g : E n ≃ₗᵢ[ℝ] E n) (w : E n) : (ℝ ∙ w)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ g w)ᗮ where
  toFun y := ⟨g y, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, g.inner_map_map]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2⟩
  invFun y := ⟨g.symm y, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    have := Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2
    rwa [← g.inner_map_map, LinearIsometryEquiv.apply_symm_apply]⟩
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp
  left_inv y := by ext; simp
  right_inv y := by ext; simp
  norm_map' y := by simp [Submodule.coe_norm]

theorem orthMap_apply (g : E n ≃ₗᵢ[ℝ] E n) (w : E n) (y : (ℝ ∙ w)ᗮ) :
    ((orthMap g w y : (ℝ ∙ g w)ᗮ) : E n) = g y := rfl

theorem faceIntegral_map {g : E n ≃ₗᵢ[ℝ] E n} (hg : ∀ z : E n, g z ∈ lattice b ↔ z ∈ lattice b)
    (w : E n) (f : E n → ℝ) : faceIntegral b (g w) f = faceIntegral b w (fun p => f (g p)) := by
  set φ := orthMap g w
  have h := (φ.measurePreserving).setIntegral_preimage_emb φ.toHomeomorph.measurableEmbedding
    (fun y : (ℝ ∙ g w)ᗮ => f ((2⁻¹ : ℝ) • g w + (y : E n))) (faceSet b (g w))
  have hpre : φ ⁻¹' faceSet b (g w) = faceSet b w := by
    ext y
    simp only [Set.mem_preimage, faceSet, Set.mem_setOf_eq, φ, orthMap_apply]
    rw [← map_smul, ← map_add, mem_voronoi_map b hg]
  rw [hpre] at h
  show ∫ y in faceSet b (g w), _ = ∫ y in faceSet b w, _
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [φ, orthMap_apply, map_add, map_smul]

theorem Z0_bijOn {g : E n ≃ₗᵢ[ℝ] E n} (hg : ∀ z : E n, g z ∈ lattice b ↔ z ∈ lattice b) :
    Set.BijOn g (Z0 b) (Z0 b) := by
  refine ⟨fun z hz => ⟨(hg z).2 hz.1, by simpa using hz.2.1, by rw [g.norm_map]; exact hz.2.2⟩,
    g.injective.injOn, fun z hz => ⟨g.symm z, ⟨?_, ?_, ?_⟩, by simp⟩⟩
  · exact (hg _).1 (by simpa using hz.1)
  · simpa using hz.2.1
  · rw [g.symm.norm_map]; exact hz.2.2

theorem Bphi_conj {g : E n ≃ₗᵢ[ℝ] E n} (hg : ∀ z : E n, g z ∈ lattice b ↔ z ∈ lattice b)
    (K K' : E n →L[ℝ] E n) : Bphi b (conj g K) (conj g K') = Bphi b K K' := by
  rw [Bphi_apply, Bphi_apply]
  symm
  refine finsum_mem_eq_of_bijOn g (Z0_bijOn b hg) fun w _ => ?_
  rw [phiTerm, phiTerm, faceIntegral_map b hg, g.norm_map]
  congr 2; ext p
  simp only [phiInt, conj_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [← map_smul, ← map_sub, g.inner_map_map, g.inner_map_map]

/-- **Field (d) from the hypothesis of Theorem B**: `Φ_L` is isotropic on `Sym₀`. -/
theorem phi_iso_of_symmetry {Γ : Set (E n ≃ₗᵢ[ℝ] E n)} (hΓ : SymmetryHyp b Γ) :
    ∃ a : ℝ, ∀ K, IsSym K → tr K = 0 → Phi b K = a * tr (K ∘L K) := by
  obtain ⟨a, c, h⟩ := isotropic_of_invariant b hΓ (Bphi b)
    (fun g hg A C => Bphi_conj b (hΓ.preserves g hg) A C)
  exact ⟨a, fun K hK htr => by rw [Phi_eq_Bphi, h K hK, htr]; ring⟩
end LatticeQuantizer
