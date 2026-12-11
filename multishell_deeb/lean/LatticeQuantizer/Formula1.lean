import LatticeQuantizer.Voronoi

/-!
# Field (a): formula (1), proved

`G(TL) = m_L(TᵀT) / (n det(TᵀT)^(1/n) vol^(2/n))` for every invertible `T`.

Ingredients: the lattice is closed (discrete), so nearest lattice points exist; the Voronoi cell
is a fundamental domain of `L` up to null sets (`isAddFundamentalDomain_voronoi`: two translates
meet inside a hyperplane, which is null); `min_z Q[x - z] = dist(Tx, TL)²`, an `L`-periodic
function; change of variables `x = T y` on the fundamental parallelepiped; `det(TᵀT) = det(T)²`.
-/

open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace LatticeQuantizer
variable {n : ℕ} (b : Module.Basis (Fin n) ℝ (E n))

theorem isClosed_lattice : IsClosed (lattice b : Set (E n)) := by
  unfold lattice
  exact AddSubgroup.isClosed_of_discreteTopology (U := (Submodule.span ℤ (Set.range b)).toAddSubgroup)

/-- Every point has a nearest lattice point. -/
theorem exists_nearest (x : E n) : ∃ z ∈ lattice b, ∀ w ∈ lattice b, ‖x - z‖ ≤ ‖x - w‖ := by
  obtain ⟨z, hz, hd⟩ := (isClosed_lattice b).exists_infDist_eq_dist
    ⟨0, (lattice b).zero_mem⟩ x
  refine ⟨z, hz, fun w hw => ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm, ← hd]
  exact Metric.infDist_le_dist_of_mem hw

/-- A hyperplane `{x | ⟪x, z⟫ = r}`, `z ≠ 0`, is Lebesgue-null. -/
theorem volume_hyperplane {z : E n} (hz : z ≠ 0) (r : ℝ) :
    volume {x : E n | ⟪x, z⟫ = r} = 0 := by
  set p : E n := (r / ‖z‖ ^ 2) • z with hp
  let A : AffineSubspace ℝ (E n) := AffineSubspace.mk' p (LinearMap.ker ((innerSL ℝ z : E n →L[ℝ] ℝ) : E n →ₗ[ℝ] ℝ))
  have hz2 : ‖z‖ ^ 2 ≠ 0 := by positivity
  have hsub : {x : E n | ⟪x, z⟫ = r} ⊆ (A : Set (E n)) := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    show x ∈ A
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, ContinuousLinearMap.coe_coe, map_sub, innerSL_apply_apply,
      innerSL_apply_apply, real_inner_comm, hx, hp, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp; ring
  have hA : A ≠ ⊤ := by
    intro h
    have : p + z ∈ A := by rw [h]; exact AffineSubspace.mem_top _ _ _
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, add_sub_cancel_left,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, real_inner_self_eq_norm_sq] at this
    exact hz2 this
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace _ A hA)

/-- The Voronoi cell is a fundamental domain of `L` (up to null sets). -/
theorem isAddFundamentalDomain_voronoi :
    IsAddFundamentalDomain (lattice b) (voronoi b) volume where
  nullMeasurableSet := (measurableSet_voronoi b).nullMeasurableSet
  ae_covers := Filter.Eventually.of_forall fun x => by
    obtain ⟨z, hz, hmin⟩ := exists_nearest b x
    refine ⟨⟨-z, (lattice b).neg_mem hz⟩, ?_⟩
    rw [Submodule.vadd_def, vadd_eq_add]
    intro w hw
    have := hmin (z + w) ((lattice b).add_mem hz hw)
    simp only at this ⊢
    rw [neg_add_eq_sub]
    calc ‖x - z‖ ≤ ‖x - (z + w)‖ := this
      _ = ‖x - z - w‖ := by congr 1; abel
  aedisjoint := by
    intro g g' hgg'
    set z : E n := (g' : E n) - g
    have hz0 : z ≠ 0 := by
      intro h; apply hgg'; ext1; exact (sub_eq_zero.1 h).symm
    have hzL : z ∈ lattice b := (lattice b).sub_mem g'.2 g.2
    refine measure_mono_null ?_ (volume_hyperplane hz0 (⟪(g : E n), z⟫ + ‖z‖ ^ 2 / 2))
    rintro x ⟨hx, hx'⟩
    simp only [Set.mem_vadd_set, vadd_eq_add] at hx hx'
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨u', hu', hu'e⟩ := hx'
    rw [Submodule.vadd_def, vadd_eq_add] at hu'e ⊢
    -- `u' = u - z`, both in `V`
    have hu'z : u' = u - z := by
      rw [Submodule.vadd_def, vadd_eq_add] at hu'e
      simp only [z]; rw [eq_sub_iff_add_eq]
      have := hu'e; rw [← sub_eq_iff_eq_add'] at this; rw [← this]; abel
    subst hu'z
    have h1 := hu z hzL
    have h2 := hu' (-z) ((lattice b).neg_mem hzL)
    rw [sub_neg_eq_add, sub_add_cancel] at h2
    have h3 : ‖u - z‖ ^ 2 = ‖u‖ ^ 2 := by
      have := le_antisymm h2 h1; rw [this]
    rw [norm_sub_sq_real] at h3
    show ⟪(g : E n) + u, z⟫ = ⟪(g : E n), z⟫ + ‖z‖ ^ 2 / 2
    rw [inner_add_left]
    linarith

variable (T : E n ≃L[ℝ] E n)

theorem lattice_map : (lattice (b.map T.toLinearEquiv) : Set (E n)) = T '' (lattice b : Set (E n)) := by
  have h1 : Set.range (b.map T.toLinearEquiv) = (T.toLinearEquiv.toLinearMap.restrictScalars ℤ) '' Set.range b := by
    rw [Module.Basis.coe_map, Set.range_comp]; rfl
  rw [lattice, h1, Submodule.span_image, Submodule.map_coe]
  rfl

theorem mem_lattice_map {z : E n} (hz : z ∈ lattice b) : T z ∈ lattice (b.map T.toLinearEquiv) := by
  have : T z ∈ (lattice (b.map T.toLinearEquiv) : Set (E n)) := by
    rw [lattice_map]; exact ⟨z, hz, rfl⟩
  exact this

theorem inner_gram (u : E n) :
    ⟪u, (ContinuousLinearMap.adjoint (T : E n →L[ℝ] E n) ∘L (T : E n →L[ℝ] E n)) u⟫ = ‖T u‖ ^ 2 := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]
  rfl

/-- The integrand of `m_L(TᵀT)` is the squared distance from `Tx` to `TL`. -/
theorem iInf_gram_eq_infDist (y : E n) :
    (⨅ z : lattice b, ⟪y - z, (ContinuousLinearMap.adjoint (T : E n →L[ℝ] E n) ∘L
      (T : E n →L[ℝ] E n)) (y - z)⟫) =
      Metric.infDist (T y) (lattice (b.map T.toLinearEquiv) : Set (E n)) ^ 2 := by
  simp_rw [inner_gram]
  have hbdd : BddBelow (Set.range fun z : lattice b => ‖T (y - z)‖ ^ 2) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact sq_nonneg _⟩
  apply le_antisymm
  · obtain ⟨w, hw, hd⟩ := (isClosed_lattice (b.map T.toLinearEquiv)).exists_infDist_eq_dist
      ⟨0, (lattice _).zero_mem⟩ (T y)
    have hw' : w ∈ (lattice (b.map T.toLinearEquiv) : Set (E n)) := hw
    rw [lattice_map] at hw'
    obtain ⟨z, hz, rfl⟩ := hw'
    refine (ciInf_le hbdd ⟨z, hz⟩).trans (le_of_eq ?_)
    rw [hd, dist_eq_norm, map_sub]
  · refine le_ciInf fun z => ?_
    have h := Metric.infDist_le_dist_of_mem (x := T y) (mem_lattice_map b T z.2)
    rw [dist_eq_norm, ← map_sub] at h
    exact pow_le_pow_left₀ Metric.infDist_nonneg h 2

theorem iInf_gram_periodic (g : lattice b) (y : E n) :
    (⨅ z : lattice b, ⟪(g +ᵥ y) - z, (ContinuousLinearMap.adjoint (T : E n →L[ℝ] E n) ∘L
      (T : E n →L[ℝ] E n)) ((g +ᵥ y) - z)⟫) =
    ⨅ z : lattice b, ⟪y - z, (ContinuousLinearMap.adjoint (T : E n →L[ℝ] E n) ∘L
      (T : E n →L[ℝ] E n)) (y - z)⟫ := by
  rw [← (Equiv.addRight g).iInf_comp]
  congr 1; ext z
  have e : (g +ᵥ y) - ((Equiv.addRight g z : lattice b) : E n) = y - z := by
    simp only [Equiv.coe_addRight, Submodule.coe_add, Submodule.vadd_def, vadd_eq_add]; abel
  rw [e]

theorem det_gram : det (ContinuousLinearMap.adjoint (T : E n →L[ℝ] E n) ∘L (T : E n →L[ℝ] E n)) =
    LinearMap.det ((T : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n) ^ 2 := by
  classical
  set B := stdOrthonormalBasis ℝ (E n)
  rw [det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, sq,
    ← ContinuousLinearMap.adjoint_toLinearMap]
  congr 1
  rw [← LinearMap.det_toMatrix B.toBasis, ← LinearMap.det_toMatrix B.toBasis,
    LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose]
  simp

/-- **Field (a): formula (1)**, proved. -/
theorem formula1 : G (b.map T.toLinearEquiv) =
    mL b (ContinuousLinearMap.adjoint (T : E n →L[ℝ] E n) ∘L (T : E n →L[ℝ] E n)) /
      (n * det (ContinuousLinearMap.adjoint (T : E n →L[ℝ] E n) ∘L (T : E n →L[ℝ] E n)) ^
          (1 / (n : ℝ)) * covol b ^ (2 / (n : ℝ))) := by
  set Q := ContinuousLinearMap.adjoint (T : E n →L[ℝ] E n) ∘L (T : E n →L[ℝ] E n) with hQ
  set d := LinearMap.det ((T : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n) with hd
  have hd0 : d ≠ 0 := (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
  have hdpos : 0 < |d| := abs_pos.2 hd0
  have hvol := covol_pos b
  have hFD : ZSpan.fundamentalDomain (b.map T.toLinearEquiv) = T '' ZSpan.fundamentalDomain b :=
    (ZSpan.map_fundamentalDomain b T.toLinearEquiv).symm
  have hcov : covol (b.map T.toLinearEquiv) = |d| * covol b := by
    rw [covol, hFD, Measure.addHaar_image_continuousLinearEquiv, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), covol]
    rfl
  have hint : (∫ x in ZSpan.fundamentalDomain (b.map T.toLinearEquiv),
      Metric.infDist x (lattice (b.map T.toLinearEquiv) : Set (E n)) ^ 2) =
      |d| * ∫ y in ZSpan.fundamentalDomain b,
        Metric.infDist (T y) (lattice (b.map T.toLinearEquiv) : Set (E n)) ^ 2 := by
    rw [hFD]
    show ∫ x in ((T : E n →L[ℝ] E n) '' _), _ = _
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume
      (ZSpan.fundamentalDomain_measurableSet b)
      (fun x _ => (T : E n →L[ℝ] E n).hasFDerivAt.hasFDerivWithinAt) T.injective.injOn]
    simp only [smul_eq_mul]
    rw [integral_const_mul]
    rfl
  have hper : (∫ y in ZSpan.fundamentalDomain b,
        Metric.infDist (T y) (lattice (b.map T.toLinearEquiv) : Set (E n)) ^ 2) =
      covol b * mL b Q := by
    rw [setIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet b)
      (fun y _ => (iInf_gram_eq_infDist b T y).symm)]
    haveI : VAddInvariantMeasure (Submodule.span ℤ (Set.range b)) (E n) volume :=
      ⟨fun c s _ => by
        have : (fun x : E n => c +ᵥ x) = fun x => (c : E n) + x := by
          ext x; rw [Submodule.vadd_def, vadd_eq_add]
        rw [this]; exact measure_preimage_add _ _ _⟩
    rw [(ZSpan.isAddFundamentalDomain b volume).setIntegral_eq (isAddFundamentalDomain_voronoi b)
      (f := fun y => ⨅ z : lattice b, ⟪y - z, Q (y - z)⟫) (iInf_gram_periodic b T), mL,
      ← mul_assoc, mul_inv_cancel₀ hvol.ne', one_mul]
  have hdetQ : det Q ^ (1 / (n : ℝ)) = |d| ^ (2 / (n : ℝ)) := by
    rw [hQ, det_gram, ← hd, ← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; push_cast; ring
  have hpow : (|d| * covol b) ^ (1 + 2 / (n : ℝ)) =
      |d| * covol b * (|d| ^ (2 / (n : ℝ)) * covol b ^ (2 / (n : ℝ))) := by
    rw [Real.rpow_add (by positivity), Real.rpow_one, Real.mul_rpow hdpos.le hvol.le]
  rw [G, hint, hper, hcov, hpow, hdetQ]
  have : 0 < |d| ^ (2 / (n : ℝ)) := Real.rpow_pos_of_pos hdpos _
  have : 0 < covol b ^ (2 / (n : ℝ)) := Real.rpow_pos_of_pos hvol _
  field_simp
end LatticeQuantizer
