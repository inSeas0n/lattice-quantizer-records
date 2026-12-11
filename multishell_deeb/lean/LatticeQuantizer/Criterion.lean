import LatticeQuantizer.Perturb

/-!
# The criterion (Theorem B, "Conclusion" part) as `Inputs → IsStrictLocalMinNSM`
-/

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace LatticeQuantizer

variable {n : ℕ}

/-- The hypotheses from which the "Conclusion" bullets of the proof of Theorem B derive the
strict local minimum. `c` is the constant of the isotropic form `Φ_L = c · tr(K²)` on `Sym₀`. -/
structure Inputs (b : Module.Basis (Fin n) ℝ (E n)) (c : ℝ) : Prop where
  /-- (a) formula (1): `G(TL) = m_L(TᵀT) / (n det(TᵀT)^(1/n) vol^(2/n))`. -/
  formula1 : ∀ T : E n ≃L[ℝ] E n,
    G (b.map T.toLinearEquiv) =
      mL b (ContinuousLinearMap.adjoint (T : E n →L[ℝ] E n) ∘L (T : E n →L[ℝ] E n)) /
        (n * det (ContinuousLinearMap.adjoint (T : E n →L[ℝ] E n) ∘L (T : E n →L[ℝ] E n)) ^
            (1 / (n : ℝ)) * covol b ^ (2 / (n : ℝ)))
  /-- (b) conclusion of Theorem A (with some `δ₀ > 0`, `C ≥ 0`). -/
  thmA : ∃ δ₀ > 0, ∃ C ≥ 0, ∀ K : E n →L[ℝ] E n, IsSym K → ‖K‖ ≤ δ₀ →
    (∫ x in voronoi b, ⟪x, (1 + K) x⟫) - Phi b K / (2 * (1 - ‖K‖)) - C * ‖K‖ ^ 3 ≤
      covol b * mL b (1 + K)
  /-- (c) whiteness: `∫_V x xᵀ = (E/n) I`, tested against every symmetric `K`. -/
  white : ∀ K : E n →L[ℝ] E n, IsSym K →
    ∫ x in voronoi b, ⟪x, K x⟫ = secondMoment b / n * tr K
  /-- (d) `Φ_L` is isotropic on `Sym₀`. -/
  phi_iso : ∀ K : E n →L[ℝ] E n, IsSym K → tr K = 0 → Phi b K = c * tr (K ∘L K)
  /-- (e) `c < E / n`. -/
  c_lt : c < secondMoment b / n

/-- **Theorem B, "Conclusion" part, kernel-checked.** From the inputs (formula (1), Theorem A,
whiteness, isotropy of `Φ_L` on `Sym₀` and `c < E/n`), `L` is a strict local minimum of `G`.
The hypothesis `0 < n` is implied by the standing assumption `n ≥ 2`. -/
theorem main_of_inputs {b : Module.Basis (Fin n) ℝ (E n)} {c : ℝ} (hn : 0 < n)
    (h : Inputs b c) : IsStrictLocalMinNSM b := by
  obtain ⟨δ₀, hδ₀, C, hC, hA⟩ := h.thmA
  set Em := secondMoment b with hEm
  have hE0 : 0 ≤ Em := secondMoment_nonneg b
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  set γ := Em / (2 * n) - c / 2 with hγ
  have hγ0 : 0 < γ := by
    have h1 := h.c_lt
    have : γ = (Em / n - c) / 2 := by rw [hγ]; field_simp
    rw [this]; linarith
  set M := |c| + C + 3 * Em / n with hMdef
  have hM : 0 ≤ M := by positivity
  set δ₁ := min (min δ₀ (1 / 4)) (γ / (M + 1)) with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min (lt_min hδ₀ (by norm_num)) (div_pos hγ0 (by linarith))
  have hδ₁small : δ₁ * M < γ := by
    calc δ₁ * M ≤ γ / (M + 1) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM
      _ < γ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
  have hvol := covol_pos b
  set V2 := covol b ^ (2 / (n : ℝ)) with hV2def
  have hV2 : 0 < V2 := Real.rpow_pos_of_pos hvol _
  have hGb := G_eq_of_formula1 h.formula1
  -- the estimate for `K ∈ Sym₀` small
  have hcore : ∀ K : E n →L[ℝ] E n, IsSym K → tr K = 0 → ‖K‖ ≤ δ₁ →
      0 < det (1 + K) ∧ Em * det (1 + K) ^ (1 / (n : ℝ)) ≤ covol b * mL b (1 + K) ∧
      (K ≠ 0 → Em * det (1 + K) ^ (1 / (n : ℝ)) < covol b * mL b (1 + K)) := by
    intro K hK htr hKn
    obtain ⟨k, hktr, hkτ, hk, hKτ, hdet⟩ := sym_spectral K hK
    have hδ14 : ‖K‖ ≤ 1 / 4 := hKn.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hδδ0 : ‖K‖ ≤ δ₀ := hKn.trans ((min_le_left _ _).trans (min_le_left _ _))
    obtain ⟨hPpos, hProd⟩ := prod_rpow_le hn k hδ14 hk (by rw [← hktr, htr])
    have hτu : ∑ i, k i ^ 2 ≤ n * ‖K‖ ^ 2 := by
      calc ∑ i, k i ^ 2 ≤ ∑ _i : Fin n, ‖K‖ ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hk i) 2
        _ = n * ‖K‖ ^ 2 := by simp
    have hAK := hA K hK hδδ0
    rw [integral_inner_one_add, h.white K hK, htr, mul_zero, add_zero, h.phi_iso K hK htr,
      hkτ] at hAK
    have hsm : ‖K‖ * M < γ := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hKn hM) hδ₁small
    have hProd' : det (1 + K) ^ (1 / (n : ℝ)) ≤
        Real.exp (-(∑ i, k i ^ 2) * (1 / 2 - 2 * ‖K‖) / n) := by rw [hdet]; exact hProd
    have key := core_ineq (N := n) (D := det (1 + K) ^ (1 / (n : ℝ)))
      (m := covol b * mL b (1 + K)) hN hE0 hC (norm_nonneg K) hδ14 hsm hKτ hτu hProd' hAK
    refine ⟨hdet ▸ hPpos, key.1, fun hK0 => key.2 ?_⟩
    rcases (Finset.sum_nonneg fun i _ => sq_nonneg (k i) : 0 ≤ ∑ i, k i ^ 2).lt_or_eq with hτ | hτ
    · exact hτ
    · exfalso; apply hK0
      rw [← hτ] at hKτ
      exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1
        (le_antisymm hKτ (sq_nonneg _)))
  refine ⟨min (1 / 6) (δ₁ / 12), lt_min (by norm_num) (by positivity), fun T hT => ?_⟩
  obtain ⟨s, hs, K, hK, htrK, hKn, hQ⟩ :=
    perturb hn (T : E n →L[ℝ] E n) (hT.le.trans (min_le_left _ _))
  have hKδ : ‖K‖ ≤ δ₁ := by
    have := hT.le.trans (min_le_right _ _); linarith
  obtain ⟨hdet0, hle, hlt⟩ := hcore K hK htrK hKδ
  set D := det (1 + K) ^ (1 / (n : ℝ)) with hDdef
  have hD : 0 < D := Real.rpow_pos_of_pos hdet0 _
  have hGT : G (b.map T.toLinearEquiv) = s * mL b (1 + K) / (n * (s * D) * V2) := by
    rw [h.formula1 T, hQ, mL_smul b _ hs.le, det_smul', Real.mul_rpow (by positivity) hdet0.le,
      one_div (n : ℝ), Real.pow_rpow_inv_natCast hs.le hn.ne', ← one_div]
  have hdiff : G (b.map T.toLinearEquiv) - G b =
      (covol b * mL b (1 + K) - Em * D) / (covol b * n * D * V2) := by
    rw [hGT, hGb]; field_simp; ring
  have hden : 0 < covol b * n * D * V2 := by positivity
  constructor
  · have : 0 ≤ G (b.map T.toLinearEquiv) - G b := by
      rw [hdiff]; exact div_nonneg (by linarith) hden.le
    linarith
  · intro heq
    have hK0 : K = 0 := by
      by_contra hK0
      have h1 := hlt hK0
      have : 0 < G (b.map T.toLinearEquiv) - G b := by
        rw [hdiff]; exact div_pos (by linarith) hden
      linarith
    refine ⟨s, hs, fun x y => ?_⟩
    have hTy : ContinuousLinearMap.adjoint (T : E n →L[ℝ] E n) ((T : E n →L[ℝ] E n) y) = s • y := by
      have := congrArg (fun F : E n →L[ℝ] E n => F y) hQ
      simpa [hK0] using this
    calc ⟪T x, T y⟫ = ⟪(T : E n →L[ℝ] E n) x, (T : E n →L[ℝ] E n) y⟫ := rfl
      _ = ⟪x, ContinuousLinearMap.adjoint (T : E n →L[ℝ] E n) ((T : E n →L[ℝ] E n) y)⟫ :=
          (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = s * ⟪x, y⟫ := by rw [hTy, real_inner_smul_right]
end LatticeQuantizer
