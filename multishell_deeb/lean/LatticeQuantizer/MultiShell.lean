import LatticeQuantizer.Certificate

/-!
# Multi-Shell Deeb Local Optimality Certification

Generalizes the single-shell inequality `FieldE.sum_hJ_le` and certificate endpoint
`Certificate.certificate_endpoint_int` to multi-shell stratified Voronoi cells:

* `sum_hJ_le_multishell`: given pairwise disjoint higher shells `S_k ⊆ s` with `r_k ≥ λ₀`,
  `h_i² ≥ r_k / 4` on `S_k`, and cone-volume fractions `θ_k (N vol) ≤ ∑_{i ∈ S_k} h_i σ_i`,
  proves `∑_{i ∈ s} h_i J_i ≤ (N + 2) E - N λ_eff vol / 4`, where
  `λ_eff = λ₀ + ∑_k θ_k (r_k - λ₀)`.
* `faceArea_eq_of_word`: by induction over finite words in `Γ ∪ {-I}` via
  `PhiForm.faceIntegral_map`, proves `faceArea b (wordApply w z) = faceArea b z`,
  together with `coneVol_sum_eq_of_transitive` for BFS-transitive shells.
* `mem_Z0_of_faceArea_pos`: proves that any nonzero lattice vector `z` with `0 < faceArea b z`
  satisfies `‖z‖ ≤ 2 * coveringRadius b`, hence `z ∈ Z0 b` — eliminating any external covering
  radius hypothesis when restricting shell sums to `Z0 b`.
* `certificate_endpoint_int_multishell`: full multi-shell integer certificate endpoint proving
  `IsStrictLocalMinNSM b`.
-/

open MeasureTheory
open scoped RealInnerProductSpace Matrix

noncomputable section

namespace LatticeQuantizer

variable {n : ℕ}

/-! ## Multi-shell algebraic inequality -/

/-- **Multi-shell generalization of `FieldE.sum_hJ_le`.**
Given `m` pairwise disjoint shells `S_k ⊆ s` with `lam0 ≤ r k`, `r k / 4 ≤ h i ^ 2` on `S_k`,
and cone-volume fraction lower bounds `θ k * (N * vol) ≤ ∑ i ∈ S k, h i * σ i`, the effective
minimal norm upgrades from `lam0` to `lam0 + ∑ k, θ k * (r k - lam0)`. -/
theorem sum_hJ_le_multishell {ι : Type*} [DecidableEq ι] (s : Finset ι) (h J σ : ι → ℝ)
    {N lam0 vol Em : ℝ} (hN : 0 < N)
    (hh0 : ∀ i ∈ s, 0 ≤ h i) (hσ : ∀ i ∈ s, 0 ≤ σ i)
    (hh_base : ∀ i ∈ s, lam0 / 4 ≤ h i ^ 2)
    {m : ℕ} (S : Fin m → Finset ι) (r θ : Fin m → ℝ)
    (hS_sub : ∀ k, S k ⊆ s)
    (hS_disj : Pairwise fun k₁ k₂ => Disjoint (S k₁) (S k₂))
    (hr_ge : ∀ k, lam0 ≤ r k)
    (hh_shell : ∀ k, ∀ i ∈ S k, r k / 4 ≤ h i ^ 2)
    (hθ : ∀ k, θ k * (N * vol) ≤ ∑ i ∈ S k, h i * σ i)
    (hvol : vol = (1 / N) * ∑ i ∈ s, h i * σ i)
    (hE : Em = (1 / (N + 2)) * ∑ i ∈ s, h i * (h i ^ 2 * σ i + J i)) :
    ∑ i ∈ s, h i * J i ≤
      (N + 2) * Em - N * (lam0 + ∑ k : Fin m, θ k * (r k - lam0)) * vol / 4 := by
  have h1 : (N + 2) * Em = ∑ i ∈ s, h i ^ 3 * σ i + ∑ i ∈ s, h i * J i := by
    rw [hE, ← mul_assoc, mul_one_div_cancel (by linarith), one_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hbase_eq : N * lam0 * vol / 4 = ∑ i ∈ s, (lam0 / 4) * (h i * σ i) := by
    rw [← Finset.mul_sum, hvol]; field_simp
  have hdiff : ∑ i ∈ s, h i ^ 3 * σ i - N * lam0 * vol / 4 =
      ∑ i ∈ s, (h i ^ 2 - lam0 / 4) * (h i * σ i) := by
    rw [hbase_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hterm_nn : ∀ i ∈ s, 0 ≤ (h i ^ 2 - lam0 / 4) * (h i * σ i) := fun i hi =>
    mul_nonneg (sub_nonneg.mpr (hh_base i hi)) (mul_nonneg (hh0 i hi) (hσ i hi))
  set U : Finset ι := Finset.univ.biUnion S with hU
  have hU_sub : U ⊆ s := by
    intro i hi
    rw [hU, Finset.mem_biUnion] at hi
    obtain ⟨k, _, hik⟩ := hi
    exact hS_sub k hik
  have hU_le : ∑ i ∈ U, (h i ^ 2 - lam0 / 4) * (h i * σ i) ≤
      ∑ i ∈ s, (h i ^ 2 - lam0 / 4) * (h i * σ i) :=
    Finset.sum_le_sum_of_subset_of_nonneg hU_sub fun i hi _ => hterm_nn i hi
  have hU_eq : ∑ i ∈ U, (h i ^ 2 - lam0 / 4) * (h i * σ i) =
      ∑ k : Fin m, ∑ i ∈ S k, (h i ^ 2 - lam0 / 4) * (h i * σ i) := by
    rw [hU]
    exact Finset.sum_biUnion fun k₁ _ k₂ _ hne => hS_disj hne
  have hshell_le : ∀ k : Fin m,
      ((r k - lam0) / 4) * (θ k * (N * vol)) ≤
        ∑ i ∈ S k, (h i ^ 2 - lam0 / 4) * (h i * σ i) := by
    intro k
    have hstep1 : ((r k - lam0) / 4) * (θ k * (N * vol)) ≤
        ((r k - lam0) / 4) * ∑ i ∈ S k, h i * σ i :=
      mul_le_mul_of_nonneg_left (hθ k) (by linarith [hr_ge k])
    have hstep2 : ((r k - lam0) / 4) * ∑ i ∈ S k, h i * σ i ≤
        ∑ i ∈ S k, (h i ^ 2 - lam0 / 4) * (h i * σ i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi_s : i ∈ s := hS_sub k hi
      have hge : (r k - lam0) / 4 ≤ h i ^ 2 - lam0 / 4 := by linarith [hh_shell k i hi]
      exact mul_le_mul_of_nonneg_right hge (mul_nonneg (hh0 i hi_s) (hσ i hi_s))
    exact hstep1.trans hstep2
  have hsum_k : ∑ k : Fin m, ((r k - lam0) / 4) * (θ k * (N * vol)) ≤
      ∑ i ∈ s, (h i ^ 2 - lam0 / 4) * (h i * σ i) :=
    (Finset.sum_le_sum fun k _ => hshell_le k).trans (hU_eq ▸ hU_le)
  have hexcess : ∑ k : Fin m, ((r k - lam0) / 4) * (θ k * (N * vol)) =
      N * (∑ k : Fin m, θ k * (r k - lam0)) * vol / 4 := by
    have hrew : ∀ k : Fin m,
        ((r k - lam0) / 4) * (θ k * (N * vol)) = (N * vol / 4) * (θ k * (r k - lam0)) :=
      fun k => by ring
    simp_rw [hrew, ← Finset.mul_sum]
    ring
  rw [hexcess, ← hdiff] at hsum_k
  have hgoal_rhs :
      N * (lam0 + ∑ k : Fin m, θ k * (r k - lam0)) * vol / 4 =
        N * lam0 * vol / 4 + N * (∑ k : Fin m, θ k * (r k - lam0)) * vol / 4 := by ring
  linarith

/-! ## Word invariance over `Γ ∪ {-I}` and transitive shell sums -/

/-- The central inversion `-I` as a linear isometry equivalence of `ℝⁿ`. -/
def negIso (n : ℕ) : E n ≃ₗᵢ[ℝ] E n where
  toFun x := -x
  invFun x := -x
  map_add' := neg_add
  map_smul' c x := by simp
  left_inv := neg_neg
  right_inv := neg_neg
  norm_map' := norm_neg

theorem negIso_preserves (b : Module.Basis (Fin n) ℝ (E n)) (z : E n) :
    negIso n z ∈ lattice b ↔ z ∈ lattice b := by
  change -z ∈ lattice b ↔ z ∈ lattice b
  exact Submodule.neg_mem_iff (lattice b)

/-- Apply a finite word of orthogonal symmetries (right-to-left composition) to a vector. -/
def wordApply (w : List (E n ≃ₗᵢ[ℝ] E n)) (z : E n) : E n :=
  w.foldr (fun g x => g x) z

theorem wordApply_nil (z : E n) : wordApply ([] : List (E n ≃ₗᵢ[ℝ] E n)) z = z := rfl

theorem wordApply_cons (g : E n ≃ₗᵢ[ℝ] E n) (w : List (E n ≃ₗᵢ[ℝ] E n)) (z : E n) :
    wordApply (g :: w) z = g (wordApply w z) := rfl

theorem norm_wordApply (w : List (E n ≃ₗᵢ[ℝ] E n)) (z : E n) :
    ‖wordApply w z‖ = ‖z‖ := by
  induction w with
  | nil => rfl
  | cons g w ih => rw [wordApply_cons, g.norm_map, ih]

theorem mem_lattice_wordApply (b : Module.Basis (Fin n) ℝ (E n)) {Γ : Set (E n ≃ₗᵢ[ℝ] E n)}
    (hΓ : ∀ g ∈ Γ, ∀ x : E n, g x ∈ lattice b ↔ x ∈ lattice b)
    (w : List (E n ≃ₗᵢ[ℝ] E n)) (hw : ∀ g ∈ w, g ∈ Γ ∨ g = negIso n) (z : E n) :
    wordApply w z ∈ lattice b ↔ z ∈ lattice b := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    have hg : ∀ x : E n, g x ∈ lattice b ↔ x ∈ lattice b := by
      rcases hw g (List.mem_cons_self ..) with hmem | rfl
      · exact hΓ g hmem
      · exact negIso_preserves b
    rw [wordApply_cons, hg, ih fun g' hg' => hw g' (List.mem_cons_of_mem g hg')]

/-- **Word invariance of Voronoi face area.**
For any finite word `w` in `Γ ∪ {-I}` (where every `g ∈ Γ` preserves `L`), the Voronoi facet
area is invariant: `faceArea b (wordApply w z) = faceArea b z`. -/
theorem faceArea_eq_of_word (b : Module.Basis (Fin n) ℝ (E n)) {Γ : Set (E n ≃ₗᵢ[ℝ] E n)}
    (hΓ : ∀ g ∈ Γ, ∀ x : E n, g x ∈ lattice b ↔ x ∈ lattice b)
    (w : List (E n ≃ₗᵢ[ℝ] E n)) (hw : ∀ g ∈ w, g ∈ Γ ∨ g = negIso n) (z : E n) :
    faceArea b (wordApply w z) = faceArea b z := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    have hg : ∀ x : E n, g x ∈ lattice b ↔ x ∈ lattice b := by
      rcases hw g (List.mem_cons_self ..) with hmem | rfl
      · exact hΓ g hmem
      · exact negIso_preserves b
    rw [wordApply_cons]
    have hstep : faceArea b (g (wordApply w z)) = faceArea b (wordApply w z) := by
      simpa [faceArea] using faceIntegral_map b hg (wordApply w z) (fun _ => 1)
    rw [hstep, ih fun g' hg' => hw g' (List.mem_cons_of_mem g hg')]

/-- If every vector in a finite shell `S` is reachable from `z₀` by a finite word in `Γ ∪ {-I}`,
then the shell cone-volume sum equals `|S| * (‖z₀‖ / 2 * faceArea b z₀)`. -/
theorem coneVol_sum_eq_of_transitive (b : Module.Basis (Fin n) ℝ (E n)) {Γ : Set (E n ≃ₗᵢ[ℝ] E n)}
    (hΓ : ∀ g ∈ Γ, ∀ x : E n, g x ∈ lattice b ↔ x ∈ lattice b)
    (S : Finset (E n)) (z₀ : E n)
    (htrans : ∀ z ∈ S, ∃ w : List (E n ≃ₗᵢ[ℝ] E n),
      (∀ g ∈ w, g ∈ Γ ∨ g = negIso n) ∧ wordApply w z₀ = z) :
    ∑ z ∈ S, ‖z‖ / 2 * faceArea b z = (S.card : ℝ) * (‖z₀‖ / 2 * faceArea b z₀) := by
  have hconst : ∀ z ∈ S, ‖z‖ / 2 * faceArea b z = ‖z₀‖ / 2 * faceArea b z₀ := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := htrans z hz
    rw [norm_wordApply, faceArea_eq_of_word b hΓ w hw z₀]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

/-! ## Automatic membership in `Z0 b` from positive face area -/

theorem norm_le_coveringRadius_of_mem_voronoi (b : Module.Basis (Fin n) ℝ (E n)) {x : E n}
    (hx : x ∈ voronoi b) : ‖x‖ ≤ coveringRadius b := by
  rw [coveringRadius]
  refine le_csSup ?_ ⟨x, hx, rfl⟩
  exact ⟨∑ i, ‖b i‖, by rintro _ ⟨y, hy, rfl⟩; exact norm_le_of_mem_voronoi b hy⟩

/-- **Zero external covering-radius hypothesis.**
If `z ∈ lattice b` is nonzero and has strictly positive Voronoi facet area, then its face set
is nonempty, so picking `y ∈ faceSet b z` gives `‖z‖ / 2 ≤ ‖(1/2)z + y‖ ≤ coveringRadius b` by
Pythagoras, hence `z ∈ Z0 b`. -/
theorem mem_Z0_of_faceArea_pos (b : Module.Basis (Fin n) ℝ (E n)) {z : E n}
    (hzL : z ∈ lattice b) (hz0 : z ≠ 0) (hpos : 0 < faceArea b z) :
    z ∈ Z0 b := by
  refine ⟨hzL, hz0, ?_⟩
  have hne : (faceSet b z).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hzero : faceArea b z = 0 := by
      show ∫ _ in faceSet b z, (1 : ℝ) = 0
      rw [hempty, setIntegral_empty]
    linarith
  obtain ⟨y, hy⟩ := hne
  have hp_mem : (2⁻¹ : ℝ) • z + (y : E n) ∈ voronoi b := hy
  have horth : ⟪(2⁻¹ : ℝ) • z, (y : E n)⟫ = 0 := by
    rw [real_inner_smul_left]
    have hzy : ⟪z, (y : E n)⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 y.2
    rw [hzy, mul_zero]
  have hpyth : ‖(2⁻¹ : ℝ) • z + (y : E n)‖ ^ 2 = ‖(2⁻¹ : ℝ) • z‖ ^ 2 + ‖(y : E n)‖ ^ 2 := by
    rw [norm_add_sq_real, horth]; ring
  have hhalf_sq : (‖z‖ / 2) ^ 2 ≤ ‖(2⁻¹ : ℝ) • z + (y : E n)‖ ^ 2 := by
    rw [hpyth, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
    have : (2⁻¹ * ‖z‖) ^ 2 = (‖z‖ / 2) ^ 2 := by ring
    linarith [sq_nonneg ‖(y : E n)‖]
  have hhalf : ‖z‖ / 2 ≤ ‖(2⁻¹ : ℝ) • z + (y : E n)‖ := by
    nlinarith [norm_nonneg z, norm_nonneg ((2⁻¹ : ℝ) • z + (y : E n))]
  have hcov : ‖(2⁻¹ : ℝ) • z + (y : E n)‖ ≤ coveringRadius b :=
    norm_le_coveringRadius_of_mem_voronoi b hp_mem
  linarith

/-- Filtering a finite set of nonzero lattice vectors to `Z0 b` preserves the cone-volume sum
because every vector outside `Z0 b` has zero facet area. -/
theorem sum_coneVol_filter_Z0 (b : Module.Basis (Fin n) ℝ (E n)) (S : Finset (E n))
    (hS : ∀ z ∈ S, z ∈ lattice b ∧ z ≠ 0) :
    ∑ z ∈ S.filter (fun z => z ∈ (Z0_finite b).toFinset), ‖z‖ / 2 * faceArea b z =
      ∑ z ∈ S, ‖z‖ / 2 * faceArea b z := by
  classical
  refine Finset.sum_subset (Finset.filter_subset _ S) fun z hzS hznot => ?_
  have hnotZ0 : z ∉ Z0 b := by
    intro hz0
    exact hznot (Finset.mem_filter.mpr ⟨hzS, (Z0_finite b).mem_toFinset.mpr hz0⟩)
  have harea0 : faceArea b z = 0 := by
    have hnn := faceArea_nonneg b z
    rcases lt_or_eq_of_le hnn with hpos | heq
    · exact absurd (mem_Z0_of_faceArea_pos b (hS z hzS).1 (hS z hzS).2 hpos) hnotZ0
    · exact heq.symm
  rw [harea0, mul_zero]

/-! ## Multi-shell Field (e) and full certificate endpoint -/

/-- Multi-shell analogue of `CdIdentity.c_lt_of_eq3`. -/
theorem c_lt_of_eq3_multishell (b : Module.Basis (Fin n) ℝ (E n)) (hn : 2 ≤ n)
    {Γ : Set (E n ≃ₗᵢ[ℝ] E n)} (hΓ : SymmetryHyp b Γ) {c lam0 : ℝ}
    (hlam : lam0 ≤ minNorm b)
    {m : ℕ} (S : Fin m → Finset (E n)) (r_shell θ : Fin m → ℝ)
    (hS_lat : ∀ k, ∀ z ∈ S k, z ∈ lattice b ∧ z ≠ 0)
    (hS_disj : Pairwise fun k₁ k₂ => Disjoint (S k₁) (S k₂))
    (hr_ge : ∀ k, lam0 ≤ r_shell k)
    (hS_norm : ∀ k, ∀ z ∈ S k, r_shell k ≤ ‖z‖ ^ 2)
    (hθ : ∀ k, θ k * ((n : ℝ) * covol b) ≤ ∑ z ∈ S k, ‖z‖ / 2 * faceArea b z)
    (hc : ∀ K, IsSym K → tr K = 0 → Phi b K = c * tr (K ∘L K))
    (h3vol : covol b = (1 / n) * ∑ᶠ z ∈ Z0 b, ‖z‖ / 2 * faceArea b z)
    (h3E : secondMoment b =
      (1 / (n + 2)) * ∑ᶠ z ∈ Z0 b, ‖z‖ / 2 * ((‖z‖ / 2) ^ 2 * faceArea b z + faceJ b z))
    (h5 : G b < n * (lam0 + ∑ k : Fin m, θ k * (r_shell k - lam0)) /
      (2 * (n + 1) * (n + 2) * covol b ^ (2 / (n : ℝ)))) :
    c < secondMoment b / n := by
  classical
  have hZ := Z0_finite b
  have hcd := cd_identity b hn hΓ hc
  have hN : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [finsum_mem_eq_finite_toFinset_sum _ hZ] at hcd h3vol h3E
  let S' : Fin m → Finset (E n) := fun k => (S k).filter (fun z => z ∈ hZ.toFinset)
  have hS'_sub : ∀ k, S' k ⊆ hZ.toFinset := fun k z hz => (Finset.mem_filter.mp hz).2
  have hS'_disj : Pairwise fun k₁ k₂ => Disjoint (S' k₁) (S' k₂) :=
    fun k₁ k₂ hne => (hS_disj hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hS'_norm : ∀ k, ∀ z ∈ S' k, r_shell k / 4 ≤ (‖z‖ / 2) ^ 2 := by
    intro k z hz
    have hzk : z ∈ S k := (Finset.mem_filter.mp hz).1
    have := hS_norm k z hzk
    nlinarith
  have hθ' : ∀ k, θ k * ((n : ℝ) * covol b) ≤ ∑ z ∈ S' k, ‖z‖ / 2 * faceArea b z := by
    intro k
    rw [sum_coneVol_filter_Z0 b (S k) (hS_lat k)]
    exact hθ k
  have h6 := sum_hJ_le_multishell hZ.toFinset (fun z => ‖z‖ / 2) (faceJ b) (faceArea b)
    (lam0 := lam0) hN
    (fun z _ => by positivity) (fun z _ => faceArea_nonneg b z)
    (fun z hz => by
      have hz' : z ∈ Z0 b := hZ.mem_toFinset.1 hz
      have := hlam.trans (minNorm_le b hz'.1 hz'.2.1)
      nlinarith)
    S' r_shell θ hS'_sub hS'_disj hr_ge hS'_norm hθ' h3vol h3E
  rw [← hcd] at h6
  have hvol := covol_pos b
  have hG : G b = secondMoment b / (n * covol b ^ (1 + 2 / (n : ℝ))) := by
    rw [G_eq_of_formula1 (formula1 b), Real.rpow_add hvol, Real.rpow_one]
    field_simp
  exact c_lt_of_bounds hn hvol h6 hG h5

/-- Multi-shell analogue of `TheoremB.five_of_seven`: derives inequality (5) with effective
minimal norm `lam_eff ≥ 0` from `G b < g` and the polynomial inequality (7). -/
theorem five_of_seven_eff (b : Module.Basis (Fin n) ℝ (E n)) (hn : 1 ≤ n) {lam_eff g : ℝ}
    (hlam_eff : 0 ≤ lam_eff) (hg : 0 < g) (hG : G b < g)
    (h7 : (2 * (n + 1) * (n + 2) * g) ^ n * covol b ^ 2 ≤ (n * lam_eff) ^ n) :
    G b < n * lam_eff / (2 * (n + 1) * (n + 2) * covol b ^ (2 / (n : ℝ))) := by
  have hv := covol_pos b
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  set W := covol b ^ (2 / (n : ℝ)) with hW
  have hW0 : 0 < W := Real.rpow_pos_of_pos hv _
  have hWn : W ^ n = covol b ^ 2 := by
    rw [hW, ← Real.rpow_natCast, ← Real.rpow_mul hv.le, div_mul_cancel₀ _ hN.ne']
    norm_num
  have key : 2 * (n + 1) * (n + 2) * g * W ≤ n * lam_eff := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : n ≠ 0)).1 ?_
    rw [mul_pow, hWn]; exact h7
  refine hG.trans_le ?_
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Multi-Shell Integer Certificate Endpoint.**
Combines integer Gram matrix `A`, integer symmetry generators `U_k`, mod-`p` commutant bound
`finrank (ZMod p) (comZ (ZMod p) U) ≤ 2`, minimal norm lower bound `lam0 ≤ minNorm b`,
pairwise disjoint nonzero higher lattice shells `S_k` with `r_shell k ≥ lam0` and cone-volume
fraction lower bounds `θ_k`, pair bound `G(L) < g`, and multi-shell inequality (7) with
`λ_eff = lam0 + ∑_k θ_k (r_shell k - lam0) ≥ 0` to conclude `IsStrictLocalMinNSM b`. -/
theorem certificate_endpoint_int_multishell (b : Module.Basis (Fin n) ℝ (E n)) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : gram b = A.map (Int.cast : ℤ → ℝ))
    {r : ℕ} (U : Fin r → Matrix (Fin n) (Fin n) ℤ) (hU : ∀ k, U k * A * (U k)ᵀ = A)
    (p : ℕ) [Fact p.Prime] (hcom : Module.finrank (ZMod p) (comZ (ZMod p) U) ≤ 2)
    {lam0 g : ℝ} (hlam : lam0 ≤ minNorm b)
    {m : ℕ} (S : Fin m → Finset (E n)) (r_shell θ : Fin m → ℝ)
    (hS_lat : ∀ k, ∀ z ∈ S k, z ∈ lattice b ∧ z ≠ 0)
    (hS_disj : Pairwise fun k₁ k₂ => Disjoint (S k₁) (S k₂))
    (hr_ge : ∀ k, lam0 ≤ r_shell k)
    (hS_norm : ∀ k, ∀ z ∈ S k, r_shell k ≤ ‖z‖ ^ 2)
    (hθ : ∀ k, θ k * ((n : ℝ) * covol b) ≤ ∑ z ∈ S k, ‖z‖ / 2 * faceArea b z)
    (hlam_eff_nn : 0 ≤ lam0 + ∑ k : Fin m, θ k * (r_shell k - lam0))
    (hg : 0 < g) (hG : G b < g)
    (h7 : (2 * (n + 1) * (n + 2) * g) ^ n * (A.det : ℝ) ≤
      (n * (lam0 + ∑ k : Fin m, θ k * (r_shell k - lam0))) ^ n) :
    IsStrictLocalMinNSM b := by
  obtain ⟨Γ, hL, hdim⟩ := exists_isometries b A hA U hU
  have hle : Module.finrank ℝ (commutant Γ) ≤ 2 :=
    hdim ▸ (finrank_comZ_le (K := ℝ) (F := ZMod p) U).trans hcom
  have hcom2 : Module.finrank ℝ (commutant Γ) = 2 :=
    le_antisymm hle (two_le_finrank_commutant hn Γ)
  have hΓ : SymmetryHyp b Γ := symmetryHyp_of_finrank b hn hL hcom2
  have hdet : covol b ^ 2 = (A.det : ℝ) := by
    rw [covol_sq_eq_det_gram, hA, ← Int.cast_det]
  have h5 : G b < n * (lam0 + ∑ k : Fin m, θ k * (r_shell k - lam0)) /
      (2 * (n + 1) * (n + 2) * covol b ^ (2 / (n : ℝ))) :=
    five_of_seven_eff b (by omega) hlam_eff_nn hg hG (by rwa [hdet])
  obtain ⟨a, ha⟩ := phi_iso_of_symmetry b hΓ
  obtain ⟨h3vol, h3E⟩ := eq3_of_radial b (by omega) (radialFormula b (by omega))
  exact main_of_remaining hn hΓ (thmA b (by omega)) ha
    (c_lt_of_eq3_multishell b hn hΓ hlam S r_shell θ hS_lat hS_disj hr_ge hS_norm hθ
      ha h3vol h3E h5)

end LatticeQuantizer
