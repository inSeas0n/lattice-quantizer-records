import Mathlib

/-!
# Lattice quantizers: definitions and the endpoint statement

The definitions of the paper.
No proofs in this file.

* `E n` is `ℝⁿ` with the Euclidean inner product (`EuclideanSpace ℝ (Fin n)`).
* A lattice is given by a basis `b`; the lattice is `L = span_ℤ (range b)`.
* `covol b` is the Lebesgue volume of the half-open parallelepiped `ZSpan.fundamentalDomain b`.
* `G b` is the normalized second moment
  `(∫_{fund. domain} dist(x, L)²) / (n · covol^(1 + 2/n))`.
  Since `dist(·, L)²` is `L`-periodic, the integral over any fundamental domain (in particular over
  the Voronoi cell, where `dist(x, L) = ‖x‖`) is `E(L) = ∫_V ‖x‖²`.
* `IsStrictLocalMinNSM b`: for every invertible `T` close to `1`, `G(TL) ≥ G(L)`, with equality only
  if `T` is a similarity (`TᵀT = c·I`, `c > 0`), i.e. `TL` is a rotated and scaled copy of `L`.
-/

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace LatticeQuantizer

/-- The ambient space `ℝⁿ` with the standard Euclidean structure (and Lebesgue measure). -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- The lattice `L = span_ℤ {b 0, …, b (n-1)}`. -/
def lattice (b : Module.Basis (Fin n) ℝ (E n)) : Submodule ℤ (E n) :=
  Submodule.span ℤ (Set.range b)

/-- Covolume: Lebesgue volume of the fundamental parallelepiped of `b` (`= |det B|`). -/
def covol (b : Module.Basis (Fin n) ℝ (E n)) : ℝ :=
  (volume (ZSpan.fundamentalDomain b)).toReal

/-- The normalized second moment `G(L)`. -/
def G (b : Module.Basis (Fin n) ℝ (E n)) : ℝ :=
  (∫ x in ZSpan.fundamentalDomain b, Metric.infDist x (lattice b : Set (E n)) ^ 2) /
    (n * covol b ^ (1 + 2 / (n : ℝ)))

/-- **Endpoint.** `L` is a strict local minimum of `G` (up to rotation and scaling). -/
def IsStrictLocalMinNSM (b : Module.Basis (Fin n) ℝ (E n)) : Prop :=
  ∃ ε > 0, ∀ T : E n ≃L[ℝ] E n, ‖(T : E n →L[ℝ] E n) - 1‖ < ε →
    G b ≤ G (b.map T.toLinearEquiv) ∧
    (G (b.map T.toLinearEquiv) = G b → ∃ c > 0, ∀ x y : E n, ⟪T x, T y⟫ = c * ⟪x, y⟫)

/-! ## Objects of Theorems A and B -/

/-- The Voronoi cell `V = {x | ‖x‖ ≤ ‖x - z‖ ∀ z ∈ L}`. -/
def voronoi (b : Module.Basis (Fin n) ℝ (E n)) : Set (E n) :=
  {x | ∀ z ∈ lattice b, ‖x‖ ≤ ‖x - z‖}

/-- `E(L) = ∫_V ‖x‖²`. -/
def secondMoment (b : Module.Basis (Fin n) ℝ (E n)) : ℝ :=
  ∫ x in voronoi b, ‖x‖ ^ 2

/-- The covering radius `R = sup_{x ∈ V} ‖x‖`. -/
def coveringRadius (b : Module.Basis (Fin n) ℝ (E n)) : ℝ :=
  sSup ((fun x : E n => ‖x‖) '' voronoi b)

/-- The minimal norm `λ = min {‖z‖² | z ∈ L, z ≠ 0}`. -/
def minNorm (b : Module.Basis (Fin n) ℝ (E n)) : ℝ :=
  sInf {r : ℝ | ∃ z ∈ lattice b, z ≠ 0 ∧ r = ‖z‖ ^ 2}

/-- `Z₀ = {z ∈ L | 0 < ‖z‖ ≤ 2R}` (a finite set). -/
def Z0 (b : Module.Basis (Fin n) ℝ (E n)) : Set (E n) :=
  {z | z ∈ lattice b ∧ z ≠ 0 ∧ ‖z‖ ≤ 2 * coveringRadius b}

/-- The bisecting hyperplane `H_z = {x | 2⟪x, z⟫ = ‖z‖²}`. -/
def bisector (z : E n) : Set (E n) := {x | 2 * ⟪x, z⟫ = ‖z‖ ^ 2}

/-- `F_z = V ∩ H_z`. -/
def face (b : Module.Basis (Fin n) ℝ (E n)) (z : E n) : Set (E n) :=
  voronoi b ∩ bisector z

/-- `∫_{F_z} f dσ`, where `σ` is `(n-1)`-dimensional Lebesgue measure on `H_z`.

For `z ≠ 0`, `H_z = z/2 + (ℝ z)ᗮ`, and we integrate over the parameter `y ∈ (ℝ z)ᗮ` with the
canonical volume of the inner product space `(ℝ z)ᗮ` (`measureSpaceOfInnerProductSpace`, which
gives volume 1 to the cube on any orthonormal basis). The map `y ↦ z/2 + y` is an isometry onto
`H_z`, so this is exactly `∫_{F_z} f dσ`. (Mathlib's `hausdorffMeasure (n-1)` is *not* normalized
to agree with Lebesgue measure on Euclidean space, which is why it is not used.) -/
def faceIntegral (b : Module.Basis (Fin n) ℝ (E n)) (z : E n) (f : E n → ℝ) : ℝ :=
  ∫ y in {y : (ℝ ∙ z)ᗮ | (2⁻¹ : ℝ) • z + (y : E n) ∈ voronoi b}, f ((2⁻¹ : ℝ) • z + (y : E n))

/-- `σ(F_z)`. -/
def faceArea (b : Module.Basis (Fin n) ℝ (E n)) (z : E n) : ℝ :=
  faceIntegral b z fun _ => 1

/-- `J_z = ∫_{F_z} ‖p - z/2‖² dσ`. -/
def faceJ (b : Module.Basis (Fin n) ℝ (E n)) (z : E n) : ℝ :=
  faceIntegral b z fun p => ‖p - (2⁻¹ : ℝ) • z‖ ^ 2

/-- The quadratic form of Theorem A:
`Φ_L(K) = ∑_{z ∈ Z₀} (1/‖z‖) ∫_{F_z} ⟪p - z/2, K z⟫² dσ(p)`. (`Z₀` is finite, so `finsum` is the
ordinary finite sum.) -/
def Phi (b : Module.Basis (Fin n) ℝ (E n)) (K : E n →L[ℝ] E n) : ℝ :=
  ∑ᶠ z ∈ Z0 b, ‖z‖⁻¹ * faceIntegral b z fun p => ⟪p - (2⁻¹ : ℝ) • z, K z⟫ ^ 2

/-- `m_L(Q) = (1/vol) ∫_V min_{z ∈ L} Q[x - z]`, with `Q[u] = ⟪u, Q u⟫`. -/
def mL (b : Module.Basis (Fin n) ℝ (E n)) (Q : E n →L[ℝ] E n) : ℝ :=
  (covol b)⁻¹ * ∫ x in voronoi b, ⨅ z : lattice b, ⟪x - z, Q (x - z)⟫

/-- `K` is a symmetric operator (an element of `Sym`). -/
def IsSym (K : E n →L[ℝ] E n) : Prop := (K : E n →ₗ[ℝ] E n).IsSymmetric

/-- The trace `tr K`. -/
def tr (K : E n →L[ℝ] E n) : ℝ := LinearMap.trace ℝ (E n) (K : E n →ₗ[ℝ] E n)

/-- The determinant `det Q`. -/
def det (Q : E n →L[ℝ] E n) : ℝ := LinearMap.det (Q : E n →ₗ[ℝ] E n)

end LatticeQuantizer

namespace LatticeQuantizer

variable {n : ℕ}

/-! ## The symmetry hypothesis of Theorem B -/

/-- The action `K ↦ g K g⁻¹ (= g K gᵀ)` of an orthogonal `g` on operators. -/
def conj (g : E n ≃ₗᵢ[ℝ] E n) (A : E n →L[ℝ] E n) : E n →L[ℝ] E n :=
  (g.toContinuousLinearEquiv : E n →L[ℝ] E n) ∘L A ∘L (g.symm.toContinuousLinearEquiv : E n →L[ℝ] E n)

/-- Hypothesis of Theorem B: `Γ` is a set of orthogonal maps preserving `L`
(`g z ∈ L ↔ z ∈ L`), and every linear map `Sym → Sym` commuting with the action of `Γ` lies in the
span of the identity and of `π : K ↦ (tr K / n) I`. Since `id` and `π` always commute with the
action, this says exactly that the commutant has dimension 2 (for `n ≥ 2`). A linear map
`Sym → Sym` is represented by a linear map on all operators that maps `Sym` into `Sym` (any map on
`Sym` extends, e.g. through the projection `A ↦ (A + Aᵀ)/2`). -/
structure SymmetryHyp (b : Module.Basis (Fin n) ℝ (E n)) (Γ : Set (E n ≃ₗᵢ[ℝ] E n)) : Prop where
  preserves : ∀ g ∈ Γ, ∀ z : E n, g z ∈ lattice b ↔ z ∈ lattice b
  commutant : ∀ X : (E n →L[ℝ] E n) →ₗ[ℝ] (E n →L[ℝ] E n),
    (∀ K, IsSym K → IsSym (X K)) →
    (∀ g ∈ Γ, ∀ K, IsSym K → X (conj g K) = conj g (X K)) →
    ∃ a c : ℝ, ∀ K, IsSym K → X K = a • K + c • ((tr K / n) • (1 : E n →L[ℝ] E n))

end LatticeQuantizer
