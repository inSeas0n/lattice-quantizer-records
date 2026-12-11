import LatticeQuantizer.ConeDecomp

/-!
# Theorem B with the paper's hypotheses

`symSub n` is `Sym`, `rho g` the action `K ↦ g K gᵀ`, `piS` the projection `K ↦ (tr K / n) I`,
`commutant Γ` the space of linear maps `Sym → Sym` commuting with every `rho g`.
`theoremB_spec`: `g L = L` for `g ∈ Γ`, `finrank (commutant Γ) = 2` and (5) imply the strict local
minimum.
-/

open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace LatticeQuantizer
variable {n : ℕ}

theorem isSym_add {A B : E n →L[ℝ] E n} (hA : IsSym A) (hB : IsSym B) : IsSym (A + B) := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.add_apply, inner_add_left,
    inner_add_right]
  rw [show ⟪A x, y⟫ = ⟪x, A y⟫ from hA x y, show ⟪B x, y⟫ = ⟪x, B y⟫ from hB x y]

theorem isSym_one : IsSym (1 : E n →L[ℝ] E n) := (IsSelfAdjoint.one _).isSymmetric

variable (n) in
/-- The space `Sym` of symmetric operators on `ℝⁿ`. -/
abbrev symSub : Submodule ℝ (E n →L[ℝ] E n) where
  carrier := {K | IsSym K}
  add_mem' := isSym_add
  zero_mem' := fun x y => by simp
  smul_mem' r _ hK := isSym_smul r hK

theorem conj_add (g : E n ≃ₗᵢ[ℝ] E n) (A B : E n →L[ℝ] E n) :
    conj g (A + B) = conj g A + conj g B := by
  ext x; simp [conj_apply]

/-- The action `K ↦ g K gᵀ` of `g` on `Sym`. -/
def rho (g : E n ≃ₗᵢ[ℝ] E n) : Module.End ℝ (symSub n) where
  toFun K := ⟨conj g K, isSym_conj g K.2⟩
  map_add' K L := Subtype.ext (conj_add g K L)
  map_smul' r K := Subtype.ext (conj_smul' g r K)

/-- The projection `π : K ↦ (tr K / n) I` on `Sym`. -/
def piS : Module.End ℝ (symSub n) where
  toFun K := ⟨(tr (K : E n →L[ℝ] E n) / n) • (1 : E n →L[ℝ] E n), isSym_smul _ isSym_one⟩
  map_add' K L := Subtype.ext (by
    show (tr ((K : E n →L[ℝ] E n) + (L : E n →L[ℝ] E n)) / n) • (1 : E n →L[ℝ] E n) =
      (tr (K : E n →L[ℝ] E n) / n) • 1 + (tr (L : E n →L[ℝ] E n) / n) • 1
    rw [tr_add, add_div]; exact add_smul _ _ (1 : E n →L[ℝ] E n))
  map_smul' r K := Subtype.ext (by simp [tr_smul, mul_div_assoc, smul_smul])

/-- The commutant of the action of `Γ` on `Sym`: the linear maps `Sym → Sym` commuting with every
`ρ(g)`, `g ∈ Γ`. -/
def commutant (Γ : Set (E n ≃ₗᵢ[ℝ] E n)) : Submodule ℝ (Module.End ℝ (symSub n)) where
  carrier := {X | ∀ g ∈ Γ, X * rho g = rho g * X}
  add_mem' hX hY g hg := by rw [add_mul, mul_add, hX g hg, hY g hg]
  zero_mem' g _ := by rw [zero_mul, mul_zero]
  smul_mem' r X hX g hg := by rw [smul_mul_assoc, mul_smul_comm, hX g hg]

theorem tr_conj (g : E n ≃ₗᵢ[ℝ] E n) (K : E n →L[ℝ] E n) : tr (conj g K) = tr K := by
  have : ((conj g K : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n) =
      g.toLinearEquiv.conj (K : E n →ₗ[ℝ] E n) := by
    ext x; simp [conj_apply, LinearEquiv.conj_apply]
  rw [tr, this, LinearMap.trace_conj', tr]

theorem one_mem_commutant (Γ : Set (E n ≃ₗᵢ[ℝ] E n)) : (1 : Module.End ℝ (symSub n)) ∈ commutant Γ :=
  fun g _ => by rw [one_mul, mul_one]

theorem piS_mem_commutant (Γ : Set (E n ≃ₗᵢ[ℝ] E n)) : (piS : Module.End ℝ (symSub n)) ∈ commutant Γ :=
  fun g _ => by
    ext1 K; apply Subtype.ext
    show (tr (conj g (K : E n →L[ℝ] E n)) / n) • (1 : E n →L[ℝ] E n) =
      conj g ((tr (K : E n →L[ℝ] E n) / n) • 1)
    rw [tr_conj, conj_smul', conj_one]

/-- Linear algebra, stated for a general `M` (instance search for `AddCommGroup (Module.End ℝ p)`
fails for submodules of operators on `EuclideanSpace`, so we argue generically). -/
theorem mem_span_pair_of_finrank_two {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] (p : Submodule ℝ M) (C : Submodule ℝ (Module.End ℝ p))
    (hC : Module.finrank ℝ C = 2) {a c : Module.End ℝ p} (ha : a ∈ C) (hc : c ∈ C)
    (hind : ∀ s t : ℝ, s • a + t • c = 0 → s = 0 ∧ t = 0) {x : Module.End ℝ p} (hx : x ∈ C) :
    ∃ s t : ℝ, x = s • a + t • c := by
  have hli : LinearIndependent ℝ ![a, c] := LinearIndependent.pair_iff.2 hind
  have hspan : Submodule.span ℝ (Set.range ![a, c]) = C := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ha
      · exact hc
    · rw [finrank_span_eq_card hli, hC]; simp
  rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨k, hk⟩ := hx
  exact ⟨k 0, k 1, by rw [← hk, Fin.sum_univ_two]; rfl⟩

theorem indep_one_piS (hn : 2 ≤ n) (s t : ℝ)
    (hst : s • (1 : Module.End ℝ (symSub n)) + t • piS = 0) : s = 0 ∧ t = 0 := by
  set i₀ : Fin n := ⟨0, by omega⟩ with hi₀
  set i₁ : Fin n := ⟨1, by omega⟩ with hi₁
  have i0 : i₀ ≠ i₁ := by simp [hi₀, hi₁, Fin.ext_iff]
  -- apply to the traceless `E₀₁`
  have h1 := congrArg (fun X : Module.End ℝ (symSub n) => ((X ⟨Ef i₀ i₁, isSym_Ef _ _⟩ :
    symSub n) : E n →L[ℝ] E n) (ob i₀)) hst
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, LinearMap.zero_apply,
    Submodule.coe_add, Submodule.coe_smul, ZeroMemClass.coe_zero, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.zero_apply] at h1
  have hpi : ((piS ⟨Ef i₀ i₁, isSym_Ef _ _⟩ : symSub n) : E n →L[ℝ] E n) = 0 := by
    show (tr (Ef i₀ i₁) / n) • (1 : E n →L[ℝ] E n) = 0
    rw [tr_Ef, if_neg i0, zero_div]; exact zero_smul ℝ (1 : E n →L[ℝ] E n)
  rw [hpi, ContinuousLinearMap.zero_apply, smul_zero, add_zero, Ef_apply, ob_inner, ob_inner,
    if_neg i0.symm, if_pos rfl, zero_smul, one_smul, zero_add, smul_smul] at h1
  have hs : s = 0 := by
    have hob : (ob i₁ : E n) ≠ 0 := (ob : OrthonormalBasis (Fin n) ℝ (E n)).orthonormal.ne_zero _
    rcases smul_eq_zero.1 h1 with h | h
    · simpa using h
    · exact absurd h hob
  subst hs
  -- apply to `I`
  have h2 := congrArg (fun X : Module.End ℝ (symSub n) => ((X ⟨1, isSym_one⟩ :
    symSub n) : E n →L[ℝ] E n) (ob i₀)) hst
  simp only [zero_smul, zero_add, LinearMap.smul_apply, LinearMap.zero_apply,
    Submodule.coe_smul, ZeroMemClass.coe_zero, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    ContinuousLinearMap.zero_apply] at h2
  have hpi1 : ((piS ⟨1, isSym_one⟩ : symSub n) : E n →L[ℝ] E n) = 1 := by
    show (tr (1 : E n →L[ℝ] E n) / n) • (1 : E n →L[ℝ] E n) = 1
    rw [tr_one, div_self (by norm_cast; omega), one_smul]
  rw [hpi1] at h2
  change t • (ob i₀ : E n) = 0 at h2
  have hob : (ob i₀ : E n) ≠ 0 := (ob : OrthonormalBasis (Fin n) ℝ (E n)).orthonormal.ne_zero _
  exact ⟨rfl, (smul_eq_zero.1 h2).resolve_right hob⟩

variable (b : Module.Basis (Fin n) ℝ (E n))

/-- The hypotheses of Theorem B (`g L = L` for `g ∈ Γ`, commutant of dimension 2) give
`SymmetryHyp`. -/
theorem symmetryHyp_of_finrank {Γ : Set (E n ≃ₗᵢ[ℝ] E n)} (hn : 2 ≤ n)
    (hL : ∀ g ∈ Γ, (g : E n → E n) '' (lattice b) = lattice b)
    (hcom : Module.finrank ℝ (commutant Γ) = 2) : SymmetryHyp b Γ := by
  refine ⟨fun g hg z => ⟨fun h => ?_, fun h => ?_⟩, fun X hXS hXc => ?_⟩
  · have h' : g z ∈ (g : E n → E n) '' (lattice b) := by rw [hL g hg]; exact h
    obtain ⟨w, hw, hwz⟩ := h'
    rwa [← g.injective hwz]
  · have h' : g z ∈ (g : E n → E n) '' (lattice b) := ⟨z, h, rfl⟩
    rw [hL g hg] at h'; exact h'
  set Xs : Module.End ℝ (symSub n) := X.restrict (p := symSub n) (q := symSub n) hXS with hXs
  have hXsc : Xs ∈ commutant Γ := fun g hg => by
    ext1 K; apply Subtype.ext
    exact (hXc g hg K K.2)
  obtain ⟨s, t, hst⟩ := mem_span_pair_of_finrank_two (symSub n) (commutant Γ) hcom
    (one_mem_commutant Γ) (piS_mem_commutant Γ) (indep_one_piS hn) hXsc
  refine ⟨s, t, fun K hK => ?_⟩
  have := congrArg (fun Y : Module.End ℝ (symSub n) => ((Y ⟨K, hK⟩ : symSub n) : E n →L[ℝ] E n)) hst
  exact this

/-- **Theorem B, with the paper's hypotheses** (except that `Γ` may be any set of
orthogonal maps, not necessarily a finite group): if every `g ∈ Γ` maps `L` onto `L`, the linear
maps `Sym → Sym` commuting with the action `K ↦ g K gᵀ` form a space of dimension 2, and (5)
holds, then `L` is a strict local minimum of `G`. -/
theorem theoremB_spec {Γ : Set (E n ≃ₗᵢ[ℝ] E n)} (hn : 2 ≤ n)
    (hL : ∀ g ∈ Γ, (g : E n → E n) '' (lattice b) = lattice b)
    (hcom : Module.finrank ℝ (commutant Γ) = 2)
    (h5 : G b < n * minNorm b / (2 * (n + 1) * (n + 2) * covol b ^ (2 / (n : ℝ)))) :
    IsStrictLocalMinNSM b :=
  theoremB b hn (symmetryHyp_of_finrank b hn hL hcom) h5

/-- Every field of `Inputs` is discharged (from the symmetry hypothesis and (5)). -/
theorem inputs_of_symmetry {Γ : Set (E n ≃ₗᵢ[ℝ] E n)} (hn : 2 ≤ n) (hΓ : SymmetryHyp b Γ)
    (h5 : G b < n * minNorm b / (2 * (n + 1) * (n + 2) * covol b ^ (2 / (n : ℝ)))) :
    ∃ c, Inputs b c := by
  obtain ⟨a, ha⟩ := phi_iso_of_symmetry b hΓ
  obtain ⟨h3vol, h3E⟩ := eq3_of_radial b (by omega) (radialFormula b (by omega))
  exact ⟨a, { formula1 := formula1 b
              thmA := thmA b (by omega)
              white := white_of_symmetry b hn hΓ
              phi_iso := ha
              c_lt := c_lt_of_eq3 b hn hΓ ha h3vol h3E h5 }⟩

/-- "From a Gram matrix": (5) follows from `G(L) < g` and
`(2(n+1)(n+2) g)^n · vol² ≤ (n λ)^n` (inequality (7), with `vol² = D`). -/
theorem five_of_seven (hn : 1 ≤ n) {g : ℝ} (hg : 0 < g) (hG : G b < g)
    (h7 : (2 * (n + 1) * (n + 2) * g) ^ n * covol b ^ 2 ≤ (n * minNorm b) ^ n) :
    G b < n * minNorm b / (2 * (n + 1) * (n + 2) * covol b ^ (2 / (n : ℝ))) := by
  have hv := covol_pos b
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  set W := covol b ^ (2 / (n : ℝ)) with hW
  have hW0 : 0 < W := Real.rpow_pos_of_pos hv _
  have hWn : W ^ n = covol b ^ 2 := by
    rw [hW, ← Real.rpow_natCast, ← Real.rpow_mul hv.le, div_mul_cancel₀ _ hN.ne']
    norm_num
  have hl := minNorm_nonneg b
  have key : 2 * (n + 1) * (n + 2) * g * W ≤ n * minNorm b := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : n ≠ 0)).1 ?_
    rw [mul_pow, hWn]; exact h7
  refine hG.trans_le ?_
  rw [le_div_iff₀ (by positivity)]
  linarith
end LatticeQuantizer
