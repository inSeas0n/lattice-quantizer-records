import LatticeQuantizer.Voronoi

/-!
# Field (e): `c < E/n` from (3), (6) and (5)

* `sum_hJ_le`: the inequality in (6), `∑ h_z J_z ≤ (n+2) E - n λ vol / 4`, from the two identities
  (3) (`vol = (1/n) ∑ h σ`, `E = (1/(n+2)) ∑ h (h² σ + J)`) and `h_z² ≥ λ/4`, over any finite index
  set.
* `c_lt_of_bounds`: `c d ≤ (n+2)E - nλ vol/4` (6), `d = (n-1)(n+2)/2`, `G = E/(n vol^(1+2/n))` and
  inequality (5) give `c < E/n`.
-/

noncomputable section

namespace LatticeQuantizer

theorem sum_hJ_le {ι : Type*} (s : Finset ι) (h J σ : ι → ℝ) {N lam vol Em : ℝ} (hN : 0 < N)
    (hh0 : ∀ i ∈ s, 0 ≤ h i) (hσ : ∀ i ∈ s, 0 ≤ σ i) (hh : ∀ i ∈ s, lam / 4 ≤ h i ^ 2)
    (hvol : vol = (1 / N) * ∑ i ∈ s, h i * σ i)
    (hE : Em = (1 / (N + 2)) * ∑ i ∈ s, h i * (h i ^ 2 * σ i + J i)) :
    ∑ i ∈ s, h i * J i ≤ (N + 2) * Em - N * lam * vol / 4 := by
  have h1 : (N + 2) * Em = ∑ i ∈ s, h i ^ 3 * σ i + ∑ i ∈ s, h i * J i := by
    rw [hE, ← mul_assoc, mul_one_div_cancel (by linarith), one_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : N * lam * vol / 4 ≤ ∑ i ∈ s, h i ^ 3 * σ i := by
    have : N * lam * vol / 4 = ∑ i ∈ s, lam / 4 * (h i * σ i) := by
      rw [← Finset.mul_sum, hvol]; field_simp
    rw [this]
    refine Finset.sum_le_sum fun i hi => ?_
    have := mul_le_mul_of_nonneg_right (hh i hi) (mul_nonneg (hh0 i hi) (hσ i hi))
    calc lam / 4 * (h i * σ i) ≤ h i ^ 2 * (h i * σ i) := this
      _ = h i ^ 3 * σ i := by ring
  linarith

theorem c_lt_of_bounds {n : ℕ} (hn : 2 ≤ n) {c Em vol lam G : ℝ} (hvol : 0 < vol)
    (h6 : c * (((n : ℝ) - 1) * (n + 2) / 2) ≤ (n + 2) * Em - n * lam * vol / 4)
    (hG : G = Em / (n * vol ^ (1 + 2 / (n : ℝ))))
    (h5 : G < n * lam / (2 * (n + 1) * (n + 2) * vol ^ (2 / (n : ℝ)))) :
    c < Em / n := by
  have hN : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hv2 : 0 < vol ^ (2 / (n : ℝ)) := Real.rpow_pos_of_pos hvol _
  have hpow : vol ^ (1 + 2 / (n : ℝ)) = vol * vol ^ (2 / (n : ℝ)) := by
    rw [Real.rpow_add hvol, Real.rpow_one]
  rw [hG, hpow, div_lt_div_iff₀ (by positivity) (by positivity)] at h5
  -- h5 : Em * (2(n+1)(n+2) w) < n lam * (n * (vol * w)), w = vol^(2/n) > 0
  have h5' : Em * (2 * (n + 1) * (n + 2)) < n * lam * n * vol := by
    have e1 : Em * (2 * (n + 1) * (n + 2) * vol ^ (2 / (n : ℝ))) =
        (Em * (2 * (n + 1) * (n + 2))) * vol ^ (2 / (n : ℝ)) := by ring
    have e2 : n * lam * (n * (vol * vol ^ (2 / (n : ℝ)))) =
        (n * lam * n * vol) * vol ^ (2 / (n : ℝ)) := by ring
    rw [e1, e2] at h5
    exact lt_of_mul_lt_mul_right h5 hv2.le
  have hd : 0 < ((n : ℝ) - 1) * (n + 2) / 2 := by
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity
  rw [lt_div_iff₀ (by linarith)]
  -- c n d ≤ n((n+2)E - nλvol/4) < E d  ⟺  (5)
  have key : c * n * (((n : ℝ) - 1) * (n + 2) / 2) < Em * (((n : ℝ) - 1) * (n + 2) / 2) := by
    have := mul_le_mul_of_nonneg_left h6 (by linarith : (0 : ℝ) ≤ n)
    nlinarith
  have := lt_of_mul_lt_mul_right key hd.le
  linarith

end LatticeQuantizer
