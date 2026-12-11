import LatticeQuantizer.Defs

/-!
# Basic facts about the Voronoi cell

`V` is closed and bounded (`‖x‖ ≤ ∑ ‖b i‖`), hence compact and measurable; `m_L(1) = E / vol`;
`m_L(sQ) = s m_L(Q)`; `vol > 0`.
-/
open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace LatticeQuantizer
variable {n : ℕ} (b : Module.Basis (Fin n) ℝ (E n))

theorem norm_le_of_mem_voronoi {x : E n} (hx : x ∈ voronoi b) : ‖x‖ ≤ ∑ i, ‖b i‖ := by
  have hz : ((ZSpan.floor b x : _) : E n) ∈ lattice b := (ZSpan.floor b x).2
  calc ‖x‖ ≤ ‖x - ZSpan.floor b x‖ := hx _ hz
    _ = ‖ZSpan.fract b x‖ := by rw [ZSpan.fract_apply]
    _ ≤ _ := ZSpan.norm_fract_le b x

theorem isClosed_voronoi : IsClosed (voronoi b) := by
  have : voronoi b = ⋂ z ∈ lattice b, {x : E n | ‖x‖ ≤ ‖x - z‖} := by
    ext x; simp [voronoi]
  rw [this]
  exact isClosed_biInter fun z _ => isClosed_le continuous_norm (continuous_id.sub continuous_const).norm

theorem isCompact_voronoi : IsCompact (voronoi b) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_voronoi b)
    (isBounded_iff_forall_norm_le.2 ⟨_, fun _ hx => norm_le_of_mem_voronoi b hx⟩)

theorem measurableSet_voronoi : MeasurableSet (voronoi b) := (isClosed_voronoi b).measurableSet

theorem integrableOn_voronoi {f : E n → ℝ} (hf : Continuous f) : IntegrableOn f (voronoi b) :=
  hf.continuousOn.integrableOn_compact (isCompact_voronoi b)

theorem zero_mem_voronoi : (0 : E n) ∈ voronoi b := fun z _ => by simp

theorem secondMoment_nonneg : 0 ≤ secondMoment b :=
  setIntegral_nonneg (measurableSet_voronoi b) fun _ _ => sq_nonneg _

theorem integral_inner_one_add (K : E n →L[ℝ] E n) :
    ∫ x in voronoi b, ⟪x, (1 + K) x⟫ = secondMoment b + ∫ x in voronoi b, ⟪x, K x⟫ := by
  have h1 : IntegrableOn (fun x : E n => ‖x‖ ^ 2) (voronoi b) :=
    integrableOn_voronoi b (continuous_norm.pow 2)
  have h2 : IntegrableOn (fun x : E n => ⟪x, K x⟫) (voronoi b) :=
    integrableOn_voronoi b (continuous_id.inner K.continuous)
  rw [secondMoment, ← integral_add h1 h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [inner_add_right]

theorem iInf_one_of_mem_voronoi {x : E n} (hx : x ∈ voronoi b) :
    (⨅ z : lattice b, ⟪x - z, (1 : E n →L[ℝ] E n) (x - z)⟫) = ‖x‖ ^ 2 := by
  simp only [one_apply_eq_self, real_inner_self_eq_norm_sq]
  apply le_antisymm
  · have hb : BddBelow (Set.range fun z : lattice b => ‖x - z‖ ^ 2) :=
      ⟨0, by rintro _ ⟨z, rfl⟩; exact sq_nonneg _⟩
    simpa using ciInf_le hb (0 : lattice b)
  · exact le_ciInf fun z => by gcongr; exact hx z z.2

theorem covol_pos : 0 < covol b := by
  rw [covol]
  refine ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero b) ?_
  exact (Bornology.IsBounded.measure_lt_top (ZSpan.fundamentalDomain_isBounded b)).ne
end LatticeQuantizer
namespace LatticeQuantizer
variable {n : ℕ} (b : Module.Basis (Fin n) ℝ (E n))
theorem mL_one : mL b 1 = (covol b)⁻¹ * secondMoment b := by
  rw [mL, secondMoment]
  congr 1
  exact setIntegral_congr_fun (measurableSet_voronoi b) fun x hx => iInf_one_of_mem_voronoi b hx

theorem mL_smul (Q : E n →L[ℝ] E n) {s : ℝ} (hs : 0 ≤ s) : mL b (s • Q) = s * mL b Q := by
  rw [mL, mL]
  have : ∀ x : E n, (⨅ z : lattice b, ⟪x - z, (s • Q) (x - z)⟫) =
      s * ⨅ z : lattice b, ⟪x - z, Q (x - z)⟫ := fun x => by
    rw [Real.mul_iInf_of_nonneg hs]
    simp [real_inner_smul_right]
  simp_rw [this]
  rw [integral_const_mul]
  ring
end LatticeQuantizer
