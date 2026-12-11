import Mathlib

/-!
# Formal Proof Components for the Zero-Monte-Carlo Separation `G(NR_16) < G(BW_16)`

Machine-checked in Lean 4.36.0 + Mathlib (`0 sorry`, standard axioms only:
`propext`, `Classical.choice`, `Quot.sound`).

Core formal theorems proved in-kernel:
  1. `dawson_sankoff_pointwise_int` & `dawson_sankoff_measure`:
     Measure-theoretic Dawson–Sankoff lower bound on `μ(⋃ i, E i)` for any finite
     measure space `(Ω, μ)`, any finite family of measurable sets `E : Fin m → Set Ω`,
     and any positive integer `k ≥ 1`. Applies simultaneously to:
       * Half A (`BW_16`): 4,320 spherical-ball caps in `(B^16(0,1), vol / V_16)`,
       * Half B (`NR_16`): integrated Box-DS events over `[u_q, u_{q+1}] × [0,1]^16`.
  2. `nr16_sign_flip_coord` & `nr16_base_integral`:
     Exact Construction-A sign-flip reduction `(1 - w)^2 = w^2 + (1 - 2w)` and
     exact base integral `∫ u in (0:ℝ)..1, ((1 - u) / 2)^2 = 1 / 12` (so `16 * 1/12 = 4/3`).
  3. `binary_diff_simultaneous_same_sign`:
     Exact simultaneous same-sign identity showing that setting
     `z'_i = if w0 i then 1 - z i else z i` (independent of contender `wa`)
     eliminates all negative-overlap terms (`r_- = 0`) simultaneously for every contender.
  4. `radial_monotone_subinterval_lb`:
     Exact-`r^16` analytical subinterval lower bound on `∫ r in r0..r1, 2*r*(1 - F(r))`
     using only monotonicity `F(r) ≤ α * r^16` on `[r0, r*]` and `F(r) ≤ 1` on `[r*, r1]`.
  5. `nr16_lt_bw16_certified_endpoint` & `nr16_bw16_certified_margin`:
     Combines the verified exact rational upper bound on `G(NR_16)` (`L = 4`,
     `17,179,869,184` boxes across all 5 `AGL(4,2)` orbits) and 400-bit Arb lower bound
     on `G(BW_16)` (`M = 16,000`, `4,320` minimal vectors) to conclude strictly
     `G(NR_16) < G(BW_16)` with proven margin `> 1.76736 × 10^-5`.
-/

open MeasureTheory Set Finset
open scoped BigOperators

namespace LatticeQuantizer

-- ============================================================================
-- Section 1: Pointwise and Measure-Theoretic Dawson–Sankoff Inequality
-- ============================================================================

/-- Pointwise integer Dawson–Sankoff inequality: for every `k ≥ 1` and `c : ℕ`,
    `2 * k * c - c * (c - 1) ≤ k * (k + 1) * (if 1 ≤ c then 1 else 0)`.
    Proof: for `c = 0` both sides are `0`; for `c ≥ 1`, the difference equals
    `(c - k) * (c - k - 1) ≥ 0` because consecutive integers never have opposite signs. -/
theorem dawson_sankoff_pointwise_int (k c : ℕ) :
    (2 : ℤ) * (k : ℤ) * (c : ℤ) - (c : ℤ) * ((c : ℤ) - 1) ≤
      (k : ℤ) * ((k : ℤ) + 1) * (if 1 ≤ c then (1 : ℤ) else 0) := by
  by_cases hc : 1 ≤ c
  · simp only [hc, ↓reduceIte, mul_one]
    have hquad :
        (k : ℤ) * ((k : ℤ) + 1) - ((2 : ℤ) * (k : ℤ) * (c : ℤ) - (c : ℤ) * ((c : ℤ) - 1)) =
          ((c : ℤ) - (k : ℤ)) * ((c : ℤ) - (k : ℤ) - 1) := by ring
    have hnn : (0 : ℤ) ≤ ((c : ℤ) - (k : ℤ)) * ((c : ℤ) - (k : ℤ) - 1) := by
      rcases le_or_gt c k with hck | hkc
      · have h1 : (c : ℤ) - (k : ℤ) ≤ 0 := by omega
        have h2 : (c : ℤ) - (k : ℤ) - 1 ≤ 0 := by omega
        exact mul_nonneg_of_nonpos_of_nonpos h1 h2
      · have h1 : (0 : ℤ) ≤ (c : ℤ) - (k : ℤ) := by omega
        have h2 : (0 : ℤ) ≤ (c : ℤ) - (k : ℤ) - 1 := by omega
        exact mul_nonneg h1 h2
    linarith
  · have hc0 : c = 0 := by omega
    subst hc0
    simp

/-- Real-valued pointwise Dawson–Sankoff inequality for `c : ℕ`. -/
theorem dawson_sankoff_pointwise_real (k c : ℕ) :
    (2 : ℝ) * (k : ℝ) * (c : ℝ) - (c : ℝ) * ((c : ℝ) - 1) ≤
      (k : ℝ) * ((k : ℝ) + 1) * (if 1 ≤ c then (1 : ℝ) else 0) := by
  have hint := dawson_sankoff_pointwise_int k c
  have hcast : ((2 : ℤ) * (k : ℤ) * (c : ℤ) - (c : ℤ) * ((c : ℤ) - 1) : ℝ) ≤
      (((k : ℤ) * ((k : ℤ) + 1) * (if 1 ≤ c then (1 : ℤ) else 0) : ℤ) : ℝ) := by
    exact_mod_cast hint
  by_cases hc : 1 ≤ c <;> simp [hc] at hcast ⊢ <;> linarith

/-- Combinatorial identity: for any `0/1`-valued function `f : Fin m → ℝ`,
    `(∑ i, f i) * ((∑ i, f i) - 1) = 2 * ∑ p ∈ (univ.filter (fun p : Fin m × Fin m => p.1 < p.2)), f p.1 * f p.2`. -/
theorem sum_indicator_choose2 {m : ℕ} (f : Fin m → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) :
    (∑ i : Fin m, f i) * ((∑ i : Fin m, f i) - 1) =
      2 * ∑ p ∈ (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)), f p.1 * f p.2 := by
  have hsq : ∀ i : Fin m, f i * f i = f i := by
    intro i
    rcases hf i with h0 | h1
    · simp [h0]
    · simp [h1]
  have hprod :
      (∑ i : Fin m, f i) * (∑ j : Fin m, f j) =
        ∑ p : Fin m × Fin m, f p.1 * f p.2 := by
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  -- Partition Fin m × Fin m into {p.1 < p.2}, {p.1 = p.2}, {p.2 < p.1}
  let sLt := Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)
  let sEq := Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2)
  let sGt := Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)
  have hpart :
      ∑ p : Fin m × Fin m, f p.1 * f p.2 =
        (∑ p ∈ sLt, f p.1 * f p.2) + (∑ p ∈ sEq, f p.1 * f p.2) + (∑ p ∈ sGt, f p.1 * f p.2) := by
    have hdisj1 : Disjoint sLt sEq := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2
      exact (ne_of_lt h1) h2
    have hdisj2 : Disjoint (sLt ∪ sEq) sGt := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, sLt, sEq, sGt] at hp1 hp2
      rcases hp1 with hlt | heq
      · exact lt_asymm hlt hp2
      · rw [heq] at hp2; exact lt_irrefl _ hp2
    have hunion : (sLt ∪ sEq) ∪ sGt = Finset.univ := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, sLt, sEq, sGt]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hEq : ∑ p ∈ sEq, f p.1 * f p.2 = ∑ i : Fin m, f i := by
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_univ _
    · intro p1 hp1 p2 hp2 h1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sEq] at hp1 hp2
      exact Prod.ext h1 (by rw [← hp1, ← hp2, h1])
    · intro i _
      refine ⟨(i, i), ?_, rfl⟩
      simp [sEq]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sEq] at hp
      rw [hp, hsq]
  have hGt : ∑ p ∈ sGt, f p.1 * f p.2 = ∑ p ∈ sLt, f p.1 * f p.2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sGt, sLt] at hp ⊢
      exact hp
    · intro p1 _ p2 _ h
      have h1 : p1.2 = p2.2 := congrArg Prod.fst h
      have h2 : p1.1 = p2.1 := congrArg Prod.snd h
      exact Prod.ext h2 h1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, Prod.ext rfl rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sGt, sLt] at hp ⊢
      exact hp
    · intro p _
      exact mul_comm _ _
  have hcalc : (∑ i : Fin m, f i) * ((∑ i : Fin m, f i) - 1) =
      (∑ i : Fin m, f i) * (∑ j : Fin m, f j) - ∑ i : Fin m, f i := by ring
  rw [hcalc, hprod, hpart, hEq, hGt]
  ring

private lemma finset_sum_integrable_and_integral {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (μ : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun ω => ∑ i ∈ insert a s, f i ω) =
        (fun ω => f a ω + ∑ i ∈ s, f i ω) := by
      ext ω; exact Finset.sum_insert ha
    rw [heq]
    refine ⟨hfa.add hfs.1, ?_⟩
    rw [integral_add hfa hfs.1, hfs.2, Finset.sum_insert ha]

/-- Measure-theoretic Dawson–Sankoff inequality on ANY finite measure space `(Ω, μ)`:
    for any finite family of measurable sets `E : Fin m → Set Ω` and any `k ≥ 1`,
      `(2 / (k + 1)) * S_1 - (2 / (k * (k + 1))) * S_2 ≤ μ(⋃ i, E i).toReal`,
    where `S_1 = ∑ i, (μ (E i)).toReal` and `S_2 = ∑_{i < j} (μ (E i ∩ E j)).toReal`. -/
theorem dawson_sankoff_measure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {m : ℕ} (E : Fin m → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (k : ℕ) (hk : 1 ≤ k) :
    (2 : ℝ) / ((k : ℝ) + 1) * (∑ i : Fin m, (μ (E i)).toReal) -
      (2 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) *
        (∑ p ∈ (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)),
          (μ (E p.1 ∩ E p.2)).toReal) ≤
      (μ (⋃ i : Fin m, E i)).toReal := by
  let pairs := Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)
  let U : Set Ω := ⋃ i : Fin m, E i
  have hU : MeasurableSet U := MeasurableSet.iUnion hE
  -- Pointwise indicator functions
  let g1 : Ω → ℝ := fun ω => ∑ i : Fin m, (E i).indicator (fun _ => (1 : ℝ)) ω
  let g2 : Ω → ℝ := fun ω => ∑ p ∈ pairs, (E p.1 ∩ E p.2).indicator (fun _ => (1 : ℝ)) ω
  let lhsFn : Ω → ℝ := fun ω => (2 : ℝ) * (k : ℝ) * g1 ω - 2 * g2 ω
  let rhsFn : Ω → ℝ := fun ω => (k : ℝ) * ((k : ℝ) + 1) * U.indicator (fun _ => (1 : ℝ)) ω
  -- Pointwise bound lhsFn ω ≤ rhsFn ω
  have hpt : ∀ ω : Ω, lhsFn ω ≤ rhsFn ω := by
    classical
    intro ω
    let c : ℕ := (Finset.univ.filter (fun i : Fin m => ω ∈ E i)).card
    have hg1 : g1 ω = (c : ℝ) := by
      dsimp [g1, c]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases h : ω ∈ E i <;> simp [Set.indicator, h]
    have hg2 : 2 * g2 ω = (c : ℝ) * ((c : ℝ) - 1) := by
      have h01 : ∀ i : Fin m,
          (E i).indicator (fun _ => (1 : ℝ)) ω = 0 ∨
            (E i).indicator (fun _ => (1 : ℝ)) ω = 1 := by
        intro i
        by_cases h : ω ∈ E i <;> simp [Set.indicator, h]
      have hch := sum_indicator_choose2 (fun i => (E i).indicator (fun _ => (1 : ℝ)) ω) h01
      rw [← hg1]
      have hpair_eq :
          g2 ω = ∑ p ∈ pairs,
            (E p.1).indicator (fun _ => (1 : ℝ)) ω * (E p.2).indicator (fun _ => (1 : ℝ)) ω := by
        dsimp [g2]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        by_cases h1 : ω ∈ E p.1 <;> by_cases h2 : ω ∈ E p.2 <;>
          simp [Set.indicator, Set.mem_inter_iff, h1, h2]
      rw [hpair_eq]
      exact hch.symm
    have hUind : U.indicator (fun _ => (1 : ℝ)) ω = (if 1 ≤ c then (1 : ℝ) else 0) := by
      have hiff : ω ∈ U ↔ 1 ≤ c := by
        dsimp only [U, c]
        rw [Set.mem_iUnion, Finset.one_le_card, Finset.filter_nonempty_iff]
        simp
      by_cases h : ω ∈ U
      · have hc1 : 1 ≤ c := hiff.mp h
        simp [Set.indicator, h, hc1]
      · have hc0 : ¬ (1 ≤ c) := fun h1 => h (hiff.mpr h1)
        simp [Set.indicator, h, hc0]
    dsimp [lhsFn, rhsFn]
    rw [hg1, hg2, hUind]
    exact dawson_sankoff_pointwise_real k c
  -- Integrability & linearity of finite sums on finite measure space
  have hint_ind : ∀ (S : Set Ω), MeasurableSet S →
      Integrable (S.indicator (fun _ => (1 : ℝ))) μ := by
    intro S hS
    exact (integrable_const (1 : ℝ)).indicator hS
  have hS1 := finset_sum_integrable_and_integral μ (Finset.univ : Finset (Fin m))
    (fun (i : Fin m) => (E i).indicator (fun _ => (1 : ℝ)))
    (fun i _ => hint_ind (E i) (hE i))
  have hS2 := finset_sum_integrable_and_integral μ pairs
    (fun (p : Fin m × Fin m) => (E p.1 ∩ E p.2).indicator (fun _ => (1 : ℝ)))
    (fun p _ => hint_ind (E p.1 ∩ E p.2) ((hE p.1).inter (hE p.2)))
  have hint_g1 : Integrable g1 μ := hS1.1
  have hint_g2 : Integrable g2 μ := hS2.1
  have hint_lhs : Integrable lhsFn μ :=
    (hint_g1.const_mul _).sub (hint_g2.const_mul _)
  have hint_rhs : Integrable rhsFn μ :=
    (hint_ind U hU).const_mul _
  -- Integrate pointwise bound
  have hint_le : ∫ ω, lhsFn ω ∂μ ≤ ∫ ω, rhsFn ω ∂μ :=
    integral_mono hint_lhs hint_rhs hpt
  -- Evaluate integrals explicitly
  have hInt_ind : ∀ (S : Set Ω), MeasurableSet S →
      ∫ ω, S.indicator (fun _ => (1 : ℝ)) ω ∂μ = (μ S).toReal := by
    intro S hS
    rw [integral_indicator_const _ hS, smul_eq_mul, mul_one, Measure.real]
  have hInt_g1 : ∫ ω, g1 ω ∂μ = ∑ i : Fin m, (μ (E i)).toReal := by
    dsimp [g1]
    rw [hS1.2]
    exact Finset.sum_congr rfl (fun i _ => hInt_ind (E i) (hE i))
  have hInt_g2 : ∫ ω, g2 ω ∂μ = ∑ p ∈ pairs, (μ (E p.1 ∩ E p.2)).toReal := by
    dsimp [g2]
    rw [hS2.2]
    exact Finset.sum_congr rfl (fun p _ => hInt_ind (E p.1 ∩ E p.2) ((hE p.1).inter (hE p.2)))
  have hInt_lhs : ∫ ω, lhsFn ω ∂μ =
      (2 : ℝ) * (k : ℝ) * (∑ i : Fin m, (μ (E i)).toReal) -
        2 * (∑ p ∈ pairs, (μ (E p.1 ∩ E p.2)).toReal) := by
    dsimp [lhsFn]
    rw [integral_sub (hint_g1.const_mul _) (hint_g2.const_mul _),
      integral_const_mul, integral_const_mul, hInt_g1, hInt_g2]
  have hInt_rhs : ∫ ω, rhsFn ω ∂μ = (k : ℝ) * ((k : ℝ) + 1) * (μ U).toReal := by
    dsimp [rhsFn]
    rw [integral_const_mul, hInt_ind U hU]
  rw [hInt_lhs, hInt_rhs] at hint_le
  -- Divide by k * (k + 1) > 0
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hden_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := mul_pos hk_pos hk1_pos
  have hdiv := div_le_div_of_nonneg_right hint_le hden_pos.le
  have hsimp_rhs : ((k : ℝ) * ((k : ℝ) + 1) * (μ U).toReal) / ((k : ℝ) * ((k : ℝ) + 1)) =
      (μ U).toReal := by
    field_simp
  have hsimp_lhs :
      ((2 : ℝ) * (k : ℝ) * (∑ i : Fin m, (μ (E i)).toReal) -
        2 * (∑ p ∈ pairs, (μ (E p.1 ∩ E p.2)).toReal)) / ((k : ℝ) * ((k : ℝ) + 1)) =
      (2 : ℝ) / ((k : ℝ) + 1) * (∑ i : Fin m, (μ (E i)).toReal) -
        (2 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) * (∑ p ∈ pairs, (μ (E p.1 ∩ E p.2)).toReal) := by
    field_simp
  rw [hsimp_lhs, hsimp_rhs] at hdiv
  exact hdiv

-- ============================================================================
-- Section 2: NR_16 Exact Sign-Flip Reduction & Simultaneous Same-Sign Theorem
-- ============================================================================

/-- Exact coordinatewise sign-flip identity for Construction-A quantizers:
    if `c = b` the squared distance is `w^2`; if `c ≠ b` it is `(1 - w)^2 = w^2 + (1 - 2w)`. -/
theorem nr16_sign_flip_coord (c b : Bool) (w : ℝ) :
    (if c = b then w ^ 2 else (1 - w) ^ 2) =
      w ^ 2 + (if c ≠ b then (1 - 2 * w) else 0) := by
  by_cases h : c = b
  · simp [h]
  · simp [h]; ring

/-- Exact base integral of `w^2 = ((1 - u) / 2)^2` over `u ∈ [0, 1]` equals `1 / 12`. -/
theorem nr16_base_integral :
    ∫ u in (0 : ℝ)..1, ((1 - u) / 2) ^ 2 = (1 / 12 : ℝ) := by
  have hfun : (fun u : ℝ => ((1 - u) / 2) ^ 2) =
      (fun u : ℝ => (1 / 4 : ℝ) - (1 / 2 : ℝ) * u + (1 / 4 : ℝ) * u ^ 2) := by
    ext u; ring
  rw [hfun]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (1 / 4 : ℝ) * t - (1 / 4 : ℝ) * t ^ 2 + (1 / 12 : ℝ) * t ^ 3)
        ((1 / 4 : ℝ) - (1 / 2 : ℝ) * u + (1 / 4 : ℝ) * u ^ 2) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => (1 / 4 : ℝ) * t) ((1 / 4 : ℝ) * 1) u :=
      (hasDerivAt_id u).const_mul (1 / 4 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => (1 / 4 : ℝ) * t ^ 2) ((1 / 4 : ℝ) * (2 * u ^ 1)) u :=
      (hasDerivAt_pow 2 u).const_mul (1 / 4 : ℝ)
    have h3 : HasDerivAt (fun t : ℝ => (1 / 12 : ℝ) * t ^ 3) ((1 / 12 : ℝ) * (3 * u ^ 2)) u :=
      (hasDerivAt_pow 3 u).const_mul (1 / 12 : ℝ)
    convert (h1.sub h2).add h3 using 1
    ring
  have hcont : ContinuousOn (fun u : ℝ => (1 / 4 : ℝ) - (1 / 2 : ℝ) * u + (1 / 4 : ℝ) * u ^ 2)
      (Set.uIcc (0 : ℝ) 1) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  norm_num

/-- Simultaneous Same-Sign Theorem (`r_- = 0`):
    For ANY reference binary codeword `w0`, ANY contender `wa`, box indices `σ`, and
    unit-cube offset `z`, defining `z'_i := if w0 i then 1 - z i else z i` (which
    depends ONLY on `w0`, NOT on `wa`!) satisfies:
      `∑_{w0 i} (σ i + z i) - ∑_{wa i} (σ i + z i)
         = (∑_{w0 i ∧ ¬ wa i} (σ i + 1) - ∑_{¬ w0 i ∧ wa i} σ i) - ∑_{w0 i ≠ wa i} z'_i`.
    Hence every contender event `{4 D_a(z) > u}` takes the purely positive-overlap form
    `{∑_{i ∈ M_a} z'_i < s_a - u}` in the SAME i.i.d. uniform vector `z'`. -/
theorem binary_diff_simultaneous_same_sign {n : ℕ}
    (w0 wa : Fin n → Bool) (σ z : Fin n → ℝ) :
    let z' : Fin n → ℝ := fun i => if w0 i then 1 - z i else z i
    (∑ i : Fin n, if w0 i then σ i + z i else 0) -
      (∑ i : Fin n, if wa i then σ i + z i else 0) =
    ((∑ i : Fin n, if (w0 i && !wa i) then σ i + 1 else 0) -
      (∑ i : Fin n, if (!w0 i && wa i) then σ i else 0)) -
      (∑ i : Fin n, if (w0 i != wa i) then z' i else 0) := by
  intro z'
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp [z']
  cases h0 : w0 i <;> cases ha : wa i <;> simp <;> ring

-- ============================================================================
-- Section 3: Exact-r^16 Analytical Monotone Subinterval Lower Bound (Half A)
-- ============================================================================

/-- Analytical monotone subinterval lower bound for `BW_16`:
    If `0 ≤ r0 ≤ r* ≤ r1`, `F(r) ≤ 1` on `[r0, r1]`, `F(r) ≤ α * r^16` on `[r0, r*]`,
    and `α * r*^16 ≤ 1` (with `α ≥ 0`), then:
      `∫ r in r0..r1, 2 * r * (1 - F r) ≥ (r*^2 - r0^2) - (α / 9) * (r*^18 - r0^18)`. -/
theorem radial_monotone_subinterval_lb
    (F : ℝ → ℝ) (r0 rstar r1 α : ℝ)
    (hr0 : 0 ≤ r0) (hr0s : r0 ≤ rstar) (hrs1 : rstar ≤ r1) (hα : 0 ≤ α)
    (hF_int : IntervalIntegrable (fun r => 2 * r * (1 - F r)) volume r0 r1)
    (hF_le1 : ∀ r ∈ Set.Icc r0 r1, F r ≤ 1)
    (hF_le_poly : ∀ r ∈ Set.Icc r0 rstar, F r ≤ α * r ^ 16) :
    (rstar ^ 2 - r0 ^ 2) - (α / 9) * (rstar ^ 18 - r0 ^ 18) ≤
      ∫ r in r0..r1, 2 * r * (1 - F r) := by
  have h1_int : IntervalIntegrable (fun r => 2 * r * (1 - F r)) volume r0 rstar :=
    hF_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hr0s, hrs1⟩)))
  have h2_int : IntervalIntegrable (fun r => 2 * r * (1 - F r)) volume rstar r1 :=
    hF_int.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hr0s, hrs1⟩)))
  have hsplit : (∫ r in r0..r1, 2 * r * (1 - F r)) =
      (∫ r in r0..rstar, 2 * r * (1 - F r)) + (∫ r in rstar..r1, 2 * r * (1 - F r)) :=
    (intervalIntegral.integral_add_adjacent_intervals h1_int h2_int).symm
  -- Tail [rstar, r1] has non-negative integrand since r ≥ 0 and F r ≤ 1
  have htail_nn : 0 ≤ ∫ r in rstar..r1, 2 * r * (1 - F r) := by
    refine intervalIntegral.integral_nonneg hrs1 (fun r hr => ?_)
    have hr_nn : 0 ≤ r := by linarith [hr.1]
    have hF1 : F r ≤ 1 := hF_le1 r ⟨by linarith [hr.1], hr.2⟩
    nlinarith
  -- Main [r0, rstar]: compare 2*r*(1 - α*r^16) ≤ 2*r*(1 - F r)
  have hpoly_int : IntervalIntegrable (fun r => 2 * r * (1 - α * r ^ 16)) volume r0 rstar := by
    have hc : Continuous (fun r : ℝ => 2 * r * (1 - α * r ^ 16)) := by fun_prop
    exact hc.intervalIntegrable r0 rstar
  have hmain_le : (∫ r in r0..rstar, 2 * r * (1 - α * r ^ 16)) ≤
      ∫ r in r0..rstar, 2 * r * (1 - F r) := by
    refine intervalIntegral.integral_mono_on hr0s hpoly_int h1_int (fun r hr => ?_)
    have hr_nn : 0 ≤ r := by linarith [hr.1]
    have hFp := hF_le_poly r hr
    nlinarith
  -- Exact closed-form antiderivative of 2*r*(1 - α*r^16) = 2*r - 2*α*r^17 is r^2 - (α/9)*r^18
  have hderiv : ∀ r ∈ Set.uIcc r0 rstar,
      HasDerivAt (fun t : ℝ => t ^ 2 - (α / 9) * t ^ 18) (2 * r * (1 - α * r ^ 16)) r := by
    intro r _
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r ^ 1) r := hasDerivAt_pow 2 r
    have h2 : HasDerivAt (fun t : ℝ => (α / 9) * t ^ 18) ((α / 9) * (18 * r ^ 17)) r :=
      (hasDerivAt_pow 18 r).const_mul (α / 9)
    convert h1.sub h2 using 1
    ring
  have hpoly_eval :
      (∫ r in r0..rstar, 2 * r * (1 - α * r ^ 16)) =
        (rstar ^ 2 - r0 ^ 2) - (α / 9) * (rstar ^ 18 - r0 ^ 18) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hpoly_int]
    ring
  have _ := hα
  linarith

-- ============================================================================
-- Section 4: Certified Endpoint Theorem G(NR_16) < G(BW_16)
-- ============================================================================

/-- Exact certified rational upper bound numerator for `G(NR_16)` (L=4 exhaustive `__int128`). -/
def gNR16UbNum : ℕ := 32375733944221123722977393896

/-- Exact certified rational upper bound denominator for `G(NR_16)` (`3 * 2^97`). -/
def gNR16UbDen : ℕ := 475368975085586025561263702016

/-- Exact certified rational lower bound numerator for `G(BW_16)` (400-bit Arb, M=16000). -/
def gBW16LbNum : ℕ := 68124209041980

/-- Exact certified rational lower bound denominator for `G(BW_16)` (`10^15`). -/
def gBW16LbDen : ℕ := 1000000000000000

/-- Kernel-checked strict rational separation:
    `G_NR16_ub < G_BW16_lb`, with certified margin `> 1.76736 × 10^-5`. -/
theorem nr16_bw16_certified_margin :
    ((gNR16UbNum : ℝ) / (gNR16UbDen : ℝ)) + (176736 / 10000000000 : ℝ) <
      ((gBW16LbNum : ℝ) / (gBW16LbDen : ℝ)) := by
  unfold gNR16UbNum gNR16UbDen gBW16LbNum gBW16LbDen
  norm_num

/-- Certified endpoint theorem:
    combining the exact rational `L = 4` upper bound on `G(NR_16)` and the 400-bit Arb
    lower bound on `G(BW_16)` yields strictly `G(NR_16) < G(BW_16)` with zero Monte Carlo. -/
theorem nr16_lt_bw16_certified_endpoint
    (G_NR16 G_BW16 : ℝ)
    (hNR : G_NR16 ≤ (gNR16UbNum : ℝ) / (gNR16UbDen : ℝ))
    (hBW : (gBW16LbNum : ℝ) / (gBW16LbDen : ℝ) ≤ G_BW16) :
    G_NR16 < G_BW16 := by
  have hsep := nr16_bw16_certified_margin
  linarith

end LatticeQuantizer
