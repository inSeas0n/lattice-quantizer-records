import LatticeQuantizer

/-!
# The theorems of the paper, restated, and their axioms

`lake build` builds this file. Each `example` restates a theorem of the paper with its full type,
or shows by `rfl` how a definition it uses unfolds into Mathlib's own notions. The `#guard_msgs`
checks fail the build unless each theorem depends on exactly Lean's three standard axioms.
-/

open MeasureTheory
open scoped RealInnerProductSpace Matrix

namespace LatticeQuantizer.Challenge

variable {n : ℕ}

/-! ## Definitions -/

/-- `E n` is `ℝⁿ` with its Euclidean inner product and Lebesgue measure. -/
example : E n = EuclideanSpace ℝ (Fin n) := rfl

/-- The lattice `L` of a basis `b` is the `ℤ`-span of `b`. -/
example (b : Module.Basis (Fin n) ℝ (E n)) : lattice b = Submodule.span ℤ (Set.range b) := rfl

/-- The covolume is the volume of the half-open parallelepiped spanned by `b`. -/
example (b : Module.Basis (Fin n) ℝ (E n)) :
    covol b = (volume (ZSpan.fundamentalDomain b)).toReal := rfl

/-- `G b` is the mean squared distance to `L` over the parallelepiped, divided by
`n · covol ^ (1 + 2/n)`. The parallelepiped and the Voronoi cell are both fundamental domains of
`L`, so this is the paper's `G(L)`. -/
example (b : Module.Basis (Fin n) ℝ (E n)) :
    G b = (∫ x in ZSpan.fundamentalDomain b, Metric.infDist x (lattice b : Set (E n)) ^ 2) /
      (n * covol b ^ (1 + 2 / (n : ℝ))) := rfl

/-- The minimal norm `λ(L)`. -/
example (b : Module.Basis (Fin n) ℝ (E n)) :
    minNorm b = sInf {r : ℝ | ∃ z ∈ lattice b, z ≠ 0 ∧ r = ‖z‖ ^ 2} := rfl

/-- A strict local minimum of `G`: for some `ε > 0`, every invertible `T` with `‖T - 1‖ < ε`
(operator norm) has `G(TL) ≥ G(L)`, with equality only if `T` is a similarity. -/
example (b : Module.Basis (Fin n) ℝ (E n)) :
    IsStrictLocalMinNSM b ↔ ∃ ε > 0, ∀ T : E n ≃L[ℝ] E n, ‖(T : E n →L[ℝ] E n) - 1‖ < ε →
      G b ≤ G (b.map T.toLinearEquiv) ∧
      (G (b.map T.toLinearEquiv) = G b → ∃ c > 0, ∀ x y : E n, ⟪T x, T y⟫ = c * ⟪x, y⟫) :=
  Iff.rfl

/-- `symSub n` is the space of symmetric operators on `ℝⁿ`. -/
example (K : E n →L[ℝ] E n) : K ∈ symSub n ↔ (K : E n →ₗ[ℝ] E n).IsSymmetric := Iff.rfl

/-- `rho g` is the action `K ↦ g K g⁻¹` of an orthogonal map `g` on symmetric operators. -/
example (g : E n ≃ₗᵢ[ℝ] E n) (K : symSub n) :
    ((rho g K : symSub n) : E n →L[ℝ] E n) =
      (g.toContinuousLinearEquiv : E n →L[ℝ] E n) ∘L (K : E n →L[ℝ] E n) ∘L
        (g.symm.toContinuousLinearEquiv : E n →L[ℝ] E n) := rfl

/-- The commutant of `Γ`: the linear maps of the symmetric operators commuting with every
`rho g`, `g ∈ Γ`. -/
example (Γ : Set (E n ≃ₗᵢ[ℝ] E n)) (X : Module.End ℝ (symSub n)) :
    X ∈ commutant Γ ↔ ∀ g ∈ Γ, X * rho g = rho g * X := Iff.rfl

/-- The Gram matrix of `b`. -/
example (b : Module.Basis (Fin n) ℝ (E n)) : gram b = Matrix.of fun i j => ⟪b i, b j⟫ := rfl

/-- `symMat F n` is the space of symmetric `n × n` matrices over `F`. -/
example (F : Type) [Field F] (S : Matrix (Fin n) (Fin n) F) : S ∈ symMat F n ↔ Sᵀ = S :=
  Iff.rfl

/-- `rhoZ F U` is `S ↦ U S Uᵀ` for an integer matrix `U`, with its entries mapped to `F`. -/
example (F : Type) [Field F] (U : Matrix (Fin n) (Fin n) ℤ) (S : symMat F n) :
    ((rhoZ F U S : symMat F n) : Matrix (Fin n) (Fin n) F) =
      U.map (Int.cast : ℤ → F) * (S : Matrix (Fin n) (Fin n) F) * (U.map (Int.cast : ℤ → F))ᵀ :=
  rfl

/-- `comZ F U` is the commutant of the maps `S ↦ U_k S U_kᵀ` over `F`. -/
example (F : Type) [Field F] {r : ℕ} (U : Fin r → Matrix (Fin n) (Fin n) ℤ)
    (X : Module.End F (symMat F n)) :
    X ∈ comZ F U ↔ ∀ k, X * rhoZ F (U k) = rhoZ F (U k) * X := Iff.rfl

/-! ## Theorem 1: the criterion -/

example (b : Module.Basis (Fin n) ℝ (E n)) {Γ : Set (E n ≃ₗᵢ[ℝ] E n)} (hn : 2 ≤ n)
    (hL : ∀ g ∈ Γ, (g : E n → E n) '' (lattice b) = lattice b)
    (hcom : Module.finrank ℝ (commutant Γ) = 2)
    (h5 : G b < n * minNorm b / (2 * (n + 1) * (n + 2) * covol b ^ (2 / (n : ℝ)))) :
    IsStrictLocalMinNSM b :=
  theoremB_spec b hn hL hcom h5

/-! ## The certificate theorem, used for Theorem 2 -/

example (b : Module.Basis (Fin n) ℝ (E n)) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : gram b = A.map (Int.cast : ℤ → ℝ))
    {r : ℕ} (U : Fin r → Matrix (Fin n) (Fin n) ℤ) (hU : ∀ k, U k * A * (U k)ᵀ = A)
    (p : ℕ) [Fact p.Prime] (hcom : Module.finrank (ZMod p) (comZ (ZMod p) U) ≤ 2)
    {lam g : ℝ} (hlam0 : 0 ≤ lam) (hlam : lam ≤ minNorm b) (hg : 0 < g) (hG : G b < g)
    (h7 : (2 * (n + 1) * (n + 2) * g) ^ n * (A.det : ℝ) ≤ (n * lam) ^ n) :
    IsStrictLocalMinNSM b :=
  certificate_endpoint_int b hn A hA U hU p hcom hlam0 hlam hg hG h7

/-! ## Theorem 3: the second-order lower bound -/

example (b : Module.Basis (Fin n) ℝ (E n)) (hn : 1 ≤ n) :
    ∃ δ₀ > 0, ∃ C ≥ 0, ∀ K : E n →L[ℝ] E n, IsSym K → ‖K‖ ≤ δ₀ →
      (∫ x in voronoi b, ⟪x, (1 + K) x⟫) - Phi b K / (2 * (1 - ‖K‖)) - C * ‖K‖ ^ 3 ≤
        covol b * mL b (1 + K) :=
  thmA b hn

/-- The Voronoi cell. -/
example (b : Module.Basis (Fin n) ℝ (E n)) :
    voronoi b = {x | ∀ z ∈ lattice b, ‖x‖ ≤ ‖x - z‖} := rfl

/-- `m_L(Q) = (1/vol) ∫_V min_{z ∈ L} Q[x - z]`. -/
example (b : Module.Basis (Fin n) ℝ (E n)) (Q : E n →L[ℝ] E n) :
    mL b Q = (covol b)⁻¹ * ∫ x in voronoi b, ⨅ z : lattice b, ⟪x - z, Q (x - z)⟫ := rfl

/-- `Φ_L(K) = ∑_{z ∈ Z₀} (1/|z|) ∫_{F_z} ⟪p - z/2, K z⟫² dσ(p)`; the face integral runs over
`p = z/2 + y`, `y ∈ (ℝ z)ᗮ`, with the volume of the inner product space `(ℝ z)ᗮ`. -/
example (b : Module.Basis (Fin n) ℝ (E n)) (K : E n →L[ℝ] E n) :
    Phi b K = ∑ᶠ z ∈ {z | z ∈ lattice b ∧ z ≠ 0 ∧
        ‖z‖ ≤ 2 * sSup ((fun x : E n => ‖x‖) '' voronoi b)},
      ‖z‖⁻¹ * ∫ y in {y : (ℝ ∙ z)ᗮ | (2⁻¹ : ℝ) • z + (y : E n) ∈ voronoi b},
        ⟪(2⁻¹ : ℝ) • z + (y : E n) - (2⁻¹ : ℝ) • z, K z⟫ ^ 2 := rfl

/-! ## Axioms -/

/-- info: 'LatticeQuantizer.theoremB_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms theoremB_spec

/--
info: 'LatticeQuantizer.certificate_endpoint_int' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms certificate_endpoint_int

/-- info: 'LatticeQuantizer.thmA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms thmA

end LatticeQuantizer.Challenge
