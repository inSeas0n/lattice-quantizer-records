import LatticeQuantizer.MultiShell

/-! Negative-control test (NOT part of default build):
Demonstrates that dropping shell disjointness (`hS_disj`) or reversing inequality (7)
makes the multi-shell conclusion genuinely FALSE, so Lean MUST reject this file (exit code != 0).

Concrete counterexample:
  s = {0}, h(0) = 1, σ(0) = 1, J(0) = 0, N = 1, vol = 1, E = 1/3, lam0 = 0,
  two IDENTICAL (overlapping) shells S(0) = S(1) = {0} with r = 4, θ = 1.
  Every hypothesis of `sum_hJ_le_multishell` EXCEPT `Pairwise Disjoint S` holds,
  yet LHS = 0 and RHS = 3*(1/3) - 1*(0 + 1*4 + 1*4)*1/4 = -1, so `0 ≤ -1` is FALSE! -/

open LatticeQuantizer

theorem overlapping_shells_invalid_bound :
    let s : Finset (Fin 1) := Finset.univ
    let h : Fin 1 → ℝ := fun _ => 1
    let J : Fin 1 → ℝ := fun _ => 0
    let σ : Fin 1 → ℝ := fun _ => 1
    let S : Fin 2 → Finset (Fin 1) := fun _ => Finset.univ
    let r : Fin 2 → ℝ := fun _ => 4
    let θ : Fin 2 → ℝ := fun _ => 1
    ∑ i ∈ s, h i * J i ≤
      ((1 : ℝ) + 2) * (1 / 3 : ℝ) -
        (1 : ℝ) * ((0 : ℝ) + ∑ k : Fin 2, θ k * (r k - 0)) * (1 : ℝ) / 4 := by
  -- Every hypothesis except Pairwise Disjoint S is satisfied; attempting to discharge
  -- `Pairwise Disjoint S` MUST fail because `S 0 = S 1 = {0}` are not disjoint!
  refine sum_hJ_le_multishell Finset.univ (fun _ => 1) (fun _ => 0) (fun _ => 1)
    (N := 1) (lam0 := 0) (vol := 1) (Em := 1 / 3)
    (by norm_num) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ _ => by norm_num)
    (fun _ => Finset.univ) (fun _ => 4) (fun _ => 1)
    (fun _ => Finset.Subset.refl _)
    (by simp [Pairwise])
    (fun _ => by norm_num) (fun _ _ _ => by norm_num)
    (fun _ => by simp)
    (by simp) (by norm_num [Finset.sum_const])
