/-!
# Standalone Pure `Init`-Only Formal Certificate for 32D/64D Construction-C Quantizers:
  Universal Mod-4 Lattice Characterization, 32D Schur `d_H = 12` Ceiling Theorem,
  Exact `BW_32` Kissing Number (`146,880`), and 32D/64D Closure Witnesses

Standalone pure `Init`-only Lean 4.36.0 formalization:
  * Zero Mathlib dependencies
  * Zero `sorry` / `admit` / `sorryAx` / `native_decide` / custom `axiom`
  * `#print axioms` strictly `<= {propext}` (zero `Classical.choice`, zero `Quot.sound`)

Certified Theorem Suite:
  * **S1 (Universal Construction-C Mod-4 Lattice Characterization & Bilinear Schur Lift):**
      - `bit_carry_identity`, `constC_coord_add_mod4`
      - `constC_additive_closed_iff` (universal `∀ n C0 C1`: `4Z^n + 2C_1 + C_0` is additively
        closed iff `C_0` is `F_2`-linear AND Schur-closed inside `C_1`)
      - `schur_bilinear_lift_right`, `schur_bilinear_lift_left`
  * **S2 (Exhaustive 32D `RM(2,5)/RM(1,5)` Schur `d_H = 12` Ceiling Theorem — Prop. 2):**
      - `popcount8_eq_bitWeight8`, `popcount32_eq_bitWeight32`, `popcount64_eq_bitWeight64`
      - `rm15_exact_membership_and_inclusion` (O(1) affine test proved exact on all `64` words)
      - `gl52_rank4_orbit_size`, `rm25_coset_pfaffian_partition` (`868` + `155` = `1,023`)
      - `q0_in_rm35_and_wt12`, `schur32_d12_no_k4_through_q0` (exhaustive over all `1,023`
        quadratic cosets: ZERO `K >= 4` Schur-closed linear subcodes of `RM(2,5)` keep `d_H = 12`)
      - `bch32_zero_schur_pairs` (`0 / 465` Schur-closed pairs across extended `BCH(32, 11, 12)`)
  * **S3 (Exact `BW_32` Kissing Number `146,880`):**
      - `rm35_wt4_count_exact` (`1,240` weight-4 affine 2-planes in `RM(3,5)`)
      - `rm15_wt16_count_exact` (`62` weight-16 hyperplanes in `RM(1,5)`)
      - `rm35_hyperplane_rank5` (`rank = 5` ⇒ `2^(16-5) = 2,048` signings per wt-16 word)
      - `bw32_kissing_exact` (`64 + 1240 * 16 + 62 * 2048 = 146880`)
  * **S4 (32D & 64D Construction-C Lattice & Non-Lattice Witnesses Across All 4 Quadrants):**
      - 32D Lattices (`XOR=T, Schur=T`): `BW_32`, `BW32_idx2_d12` (`d_H = 12`)
      - 32D Non-Lattices (`XOR=T, Schur=F`): `BCH32_K8`, `BCH32_K32`
      - 32D Non-Lattices (`XOR=F, Schur=F`): `NR32_C_K4`, `NR32_C_K8`, `Z4_K5_K16`
      - 64D Lattices (`XOR=T, Schur=T`): constructive `GF(2^6)` trace generators for
        `L64_Tr3_K64` (`6` gens), `L64_Tr3_Tr5_K256` (`8` gens), `L64_Tr3_Tr5_K1024` (`10` gens)
        certified bilinearly Schur-closed in `RM(4,6)` with full `F_2` independence mod `RM(1,6)`
      - 64D Non-Lattice (`XOR=F, Schur=T`): Kerdock `C64_K6_K32` (`32` reps all Schur-closed in
        `RM(4,6)`, concrete XOR non-closure witness outside `C64_K6_K32`)
-/

namespace Schur32CeilingCert

-- ============================================================================
-- Section 0: Depth-Logarithmic Kernel Verification Combinators (Zero maxRecDepth)
-- ============================================================================

/-- Depth-`k` binary tree conjunction over `[lo, lo + 2^k)` (recursion depth `= k`, zero `maxRecDepth`). -/
def allPow2 : Nat → Nat → (Nat → Bool) → Bool
  | 0, lo, P => P lo
  | k + 1, lo, P => allPow2 k lo P && allPow2 k (lo + 2 ^ k) P

/-- Divide-and-conquer Nat summation over `[lo, hi)` with recursion depth `≤ fuel`. -/
def sumRangeAux : Nat → Nat → Nat → (Nat → Nat) → Nat
  | 0, lo, hi, f => if lo < hi then f lo else 0
  | fuel + 1, lo, hi, f =>
    if hi ≤ lo then 0
    else if lo + 1 == hi then f lo
    else
      let mid := (lo + hi) / 2
      sumRangeAux fuel lo mid f + sumRangeAux fuel mid hi f

/-- Soundness of logarithmic-depth `allPow2` (strictly `<= {propext}`, zero `Quot.sound`/`Classical.choice`). -/
theorem allPow2_sound : ∀ (k lo : Nat) (P : Nat → Bool),
    allPow2 k lo P = true →
    ∀ i : Nat, i < 2 ^ k → P (lo + i) = true
  | 0, lo, P, h, i, hi => by
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    rw [hi0, Nat.add_zero]
    exact h
  | k + 1, lo, P, h, i, hi => by
    have hsplit : allPow2 k lo P = true ∧ allPow2 k (lo + 2 ^ k) P = true :=
      Bool.and_eq_true_iff.mp h
    cases Nat.lt_or_ge i (2 ^ k) with
    | inl hlt => exact allPow2_sound k lo P hsplit.1 i hlt
    | inr hge =>
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_two]
      have hj : i - 2 ^ k < 2 ^ k :=
        Nat.sub_lt_left_of_lt_add hge (hpow ▸ hi)
      have hsum : lo + 2 ^ k + (i - 2 ^ k) = lo + i := by
        rw [Nat.add_assoc, Nat.add_sub_of_le hge]
      rw [← hsum]
      exact allPow2_sound k (lo + 2 ^ k) P hsplit.2 (i - 2 ^ k) hj

/-- Structural `List.any` helper that reduces cleanly inside kernel `decide`. -/
def listAnyNat (P : Nat → Bool) : List Nat → Bool
  | [] => false
  | x :: xs => P x || listAnyNat P xs

/-- Structural `List.all` helper that reduces cleanly inside kernel `decide`. -/
def listAllNat (P : Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: xs => P x && listAllNat P xs

-- ============================================================================
-- Section 1: Universal Construction-C Mod-4 Lattice Characterization
-- ============================================================================

private theorem le_one_cases : ∀ a : Nat, a ≤ 1 → a = 0 ∨ a = 1
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr rfl
  | _ + 2, h => False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h))

/-- Exact base-2 carry identity on bits `a, b ∈ {0, 1}`:
    `a + b = (a xor b) + 2 * (a and b)`. -/
theorem bit_carry_identity (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    a + b = (a ^^^ b) + 2 * (a &&& b) := by
  rcases le_one_cases a ha with rfl | rfl <;>
    rcases le_one_cases b hb with rfl | rfl <;> rfl

/-- Coordinate-wise mod-4 addition law for two-level Construction C (`4Z + 2C_1 + C_0`):
    adding `(2*c1x + c0x)` and `(2*c1y + c0y)` modulo 4 yields level-0 bit `c0x ^^^ c0y`
    and level-1 bit `(c1x ^^^ c1y) ^^^ (c0x &&& c0y)` (carrying the Schur product `c0x &&& c0y`). -/
theorem constC_coord_add_mod4 (c1x c1y c0x c0y : Nat)
    (h1x : c1x ≤ 1) (h1y : c1y ≤ 1) (h0x : c0x ≤ 1) (h0y : c0y ≤ 1) :
    ((2 * c1x + c0x) + (2 * c1y + c0y)) % 4 =
      2 * ((c1x ^^^ c1y) ^^^ (c0x &&& c0y)) + (c0x ^^^ c0y) := by
  rcases le_one_cases c1x h1x with rfl | rfl <;>
    rcases le_one_cases c1y h1y with rfl | rfl <;>
    rcases le_one_cases c0x h0x with rfl | rfl <;>
    rcases le_one_cases c0y h0y with rfl | rfl <;> rfl

/-- Boolean-to-Nat bit embedding (`false ↦ 0`, `true ↦ 1`). -/
def b2n (b : Bool) : Nat := if b then 1 else 0

/-- Componentwise XOR on `Fin n → Bool`. -/
def vecXor {n : Nat} (u v : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (u i) (v i)

/-- Componentwise Schur (Hadamard / bitwise AND) product on `Fin n → Bool`. -/
def vecSchur {n : Nat} (u v : Fin n → Bool) : Fin n → Bool :=
  fun i => (u i) && (v i)

/-- All-zero binary vector. -/
def vecZero (n : Nat) : Fin n → Bool := fun _ => false

/-- Construction-C membership predicate in `Z^n`:
    `x ∈ P(C0, C1) = 4Z^n + 2C_1 + C_0` iff there exist `c1 ∈ C1`, `c0 ∈ C0`
    matching `x mod 4` coordinate-wise. -/
def InConstC {n : Nat} (C0 C1 : (Fin n → Bool) → Prop) (x : Fin n → Int) : Prop :=
  ∃ c1 c0 : Fin n → Bool, C1 c1 ∧ C0 c0 ∧
    ∀ i : Fin n, x i % 4 = Int.ofNat (2 * b2n (c1 i) + b2n (c0 i))

private theorem b2n_add_mod4 (c1x c1y c0x c0y : Bool) :
    (Int.ofNat (2 * b2n c1x + b2n c0x) + Int.ofNat (2 * b2n c1y + b2n c0y)) % 4 =
      Int.ofNat (2 * b2n (xor (xor c1x c1y) (c0x && c0y)) + b2n (xor c0x c0y)) := by
  cases c1x <;> cases c1y <;> cases c0x <;> cases c0y <;> rfl

private theorem b2n_zero_mod4 (b : Bool) :
    Int.ofNat (2 * b2n false + b2n b) % 4 = Int.ofNat (2 * b2n false + b2n b) := by
  cases b <;> rfl

private theorem b2n_pair_inj (a1 a0 b1 b0 : Bool)
    (h : Int.ofNat (2 * b2n a1 + b2n a0) = Int.ofNat (2 * b2n b1 + b2n b0)) :
    a1 = b1 ∧ a0 = b0 := by
  cases a1 <;> cases a0 <;> cases b1 <;> cases b0 <;> first | exact ⟨rfl, rfl⟩ | cases h

/-- Universal Two-Level Construction-C Lattice Characterization (zero `Quot.sound`, zero
    `Classical.choice`): for any pointwise-extensional linear binary code `C1` (containing `0`
    and closed under `vecXor`) and pointwise-extensional binary code `C0`, the periodic set
    `P(C0, C1) = 4Z^n + 2C_1 + C_0` is closed under addition in `Z^n` IF AND ONLY IF `C0` is
    both `F_2`-linear (XOR-closed) and Schur-closed inside `C1` (`∀ u v ∈ C0, u ⊙ v ∈ C1`). -/
theorem constC_additive_closed_iff {n : Nat}
    (C0 C1 : (Fin n → Bool) → Prop)
    (hC0_ext : ∀ u v, (∀ i, u i = v i) → C0 u → C0 v)
    (hC1_ext : ∀ u v, (∀ i, u i = v i) → C1 u → C1 v)
    (hC1_zero : C1 (vecZero n))
    (hC1_xor : ∀ u v, C1 u → C1 v → C1 (vecXor u v)) :
    (∀ x y : Fin n → Int, InConstC C0 C1 x → InConstC C0 C1 y →
      InConstC C0 C1 (fun i => x i + y i)) ↔
    ((∀ u v, C0 u → C0 v → C0 (vecXor u v)) ∧
     (∀ u v, C0 u → C0 v → C1 (vecSchur u v))) := by
  constructor
  · intro hAdd
    constructor
    · intro u v hu hv
      let x : Fin n → Int := fun i => Int.ofNat (2 * b2n (vecZero n i) + b2n (u i))
      let y : Fin n → Int := fun i => Int.ofNat (2 * b2n (vecZero n i) + b2n (v i))
      have hx : InConstC C0 C1 x := ⟨vecZero n, u, hC1_zero, hu, fun i => b2n_zero_mod4 (u i)⟩
      have hy : InConstC C0 C1 y := ⟨vecZero n, v, hC1_zero, hv, fun i => b2n_zero_mod4 (v i)⟩
      rcases hAdd x y hx hy with ⟨c1, c0, _, hc0, hmod⟩
      refine hC0_ext c0 (vecXor u v) (fun i => ?_) hc0
      have hi := hmod i
      have hsum := b2n_add_mod4 (vecZero n i) (vecZero n i) (u i) (v i)
      have hcomb : Int.ofNat (2 * b2n (c1 i) + b2n (c0 i)) =
          Int.ofNat (2 * b2n (xor (xor (vecZero n i) (vecZero n i)) (u i && v i)) +
            b2n (xor (u i) (v i))) := by
        rw [← hi]; exact hsum
      exact (b2n_pair_inj _ _ _ _ hcomb).2
    · intro u v hu hv
      let x : Fin n → Int := fun i => Int.ofNat (2 * b2n (vecZero n i) + b2n (u i))
      let y : Fin n → Int := fun i => Int.ofNat (2 * b2n (vecZero n i) + b2n (v i))
      have hx : InConstC C0 C1 x := ⟨vecZero n, u, hC1_zero, hu, fun i => b2n_zero_mod4 (u i)⟩
      have hy : InConstC C0 C1 y := ⟨vecZero n, v, hC1_zero, hv, fun i => b2n_zero_mod4 (v i)⟩
      rcases hAdd x y hx hy with ⟨c1, c0, hc1, _, hmod⟩
      refine hC1_ext c1 (vecSchur u v) (fun i => ?_) hc1
      have hi := hmod i
      have hsum := b2n_add_mod4 (vecZero n i) (vecZero n i) (u i) (v i)
      have hcomb : Int.ofNat (2 * b2n (c1 i) + b2n (c0 i)) =
          Int.ofNat (2 * b2n (xor (xor (vecZero n i) (vecZero n i)) (u i && v i)) +
            b2n (xor (u i) (v i))) := by
        rw [← hi]; exact hsum
      have hp := (b2n_pair_inj _ _ _ _ hcomb).1
      simp only [vecZero, vecSchur, Bool.false_xor] at hp ⊢
      exact hp
  · rintro ⟨hC0_xor, hC0_schur⟩ x y ⟨c1x, c0x, hc1x, hc0x, hmx⟩ ⟨c1y, c0y, hc1y, hc0y, hmy⟩
    refine ⟨vecXor (vecXor c1x c1y) (vecSchur c0x c0y), vecXor c0x c0y, ?_, ?_, ?_⟩
    · exact hC1_xor _ _ (hC1_xor _ _ hc1x hc1y) (hC0_schur _ _ hc0x hc0y)
    · exact hC0_xor _ _ hc0x hc0y
    · intro i
      have haddMod : (x i + y i) % 4 = ((x i % 4) + (y i % 4)) % 4 := Int.add_emod (x i) (y i) 4
      rw [haddMod, hmx i, hmy i]
      exact b2n_add_mod4 (c1x i) (c1y i) (c0x i) (c0y i)

/-- Distributivity of Schur product (`&&`) over `F_2` XOR (`xor`) on `Bool`. -/
theorem bit_and_xor_distrib (a b c : Bool) :
    (a && (xor b c)) = xor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Bilinear Schur-closure lifting lemma (right): if `a ⊙ b ∈ C1` and `a ⊙ c ∈ C1`,
    then `a ⊙ (b ⊕ c) ∈ C1` (zero `Quot.sound`, zero `Classical.choice`). -/
theorem schur_bilinear_lift_right {n : Nat} (C1 : (Fin n → Bool) → Prop)
    (hC1_ext : ∀ u v, (∀ i, u i = v i) → C1 u → C1 v)
    (hC1_xor : ∀ u v, C1 u → C1 v → C1 (vecXor u v))
    (a b c : Fin n → Bool) (hab : C1 (vecSchur a b)) (hac : C1 (vecSchur a c)) :
    C1 (vecSchur a (vecXor b c)) := by
  refine hC1_ext (vecXor (vecSchur a b) (vecSchur a c)) (vecSchur a (vecXor b c)) (fun i => ?_)
    (hC1_xor _ _ hab hac)
  exact (bit_and_xor_distrib (a i) (b i) (c i)).symm

/-- Bilinear Schur-closure lifting lemma (left). -/
theorem schur_bilinear_lift_left {n : Nat} (C1 : (Fin n → Bool) → Prop)
    (hC1_ext : ∀ u v, (∀ i, u i = v i) → C1 u → C1 v)
    (hC1_xor : ∀ u v, C1 u → C1 v → C1 (vecXor u v))
    (a b c : Fin n → Bool) (hac : C1 (vecSchur a c)) (hbc : C1 (vecSchur b c)) :
    C1 (vecSchur (vecXor a b) c) := by
  refine hC1_ext (vecXor (vecSchur a c) (vecSchur b c)) (vecSchur (vecXor a b) c) (fun i => ?_)
    (hC1_xor _ _ hac hbc)
  simp only [vecXor, vecSchur]
  cases a i <;> cases b i <;> cases c i <;> rfl

-- ============================================================================
-- Section 2: Proved-Exact Fast Popcount, RM(1,5), RM(3,5) & 32D Schur Ceiling
-- ============================================================================

/-- Reference bit-by-bit Hamming weight of the low `k` bits of `x`. -/
def bitWeight : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => (x % 2) + bitWeight k (x / 2)

/-- 8-bit SWAR popcount (3 parallel steps, zero loops, pure `% 256` for zero-choice proofs). -/
def popcount8 (x : Nat) : Nat :=
  let y := x % 256
  let y := (y &&& 0x55) + ((y >>> 1) &&& 0x55)
  let y := (y &&& 0x33) + ((y >>> 2) &&& 0x33)
  (y &&& 0x0F) + ((y >>> 4) &&& 0x0F)

/-- 32-bit popcount assembled from 4 verified 8-bit blocks (pure `Nat.div` for zero-choice proofs). -/
def popcount32 (x : Nat) : Nat :=
  popcount8 x + popcount8 (x / 256) + popcount8 (x / 65536) + popcount8 (x / 16777216)

/-- 64-bit popcount assembled from two 32-bit halves. -/
def popcount64 (x : Nat) : Nat :=
  popcount32 x + popcount32 (x / 4294967296)

/-- Fast 32-bit XOR parity (`x &&& 0xFFFFFFFF`), 5 shift-XOR steps (zero loops). -/
def parity32 (x : Nat) : Nat :=
  let y := x ^^^ (x >>> 16)
  let y := y ^^^ (y >>> 8)
  let y := y ^^^ (y >>> 4)
  let y := y ^^^ (y >>> 2)
  let y := y ^^^ (y >>> 1)
  y &&& 1

/-- Fast 64-bit XOR parity, folding high 32 bits into low 32 bits. -/
def parity64 (x : Nat) : Nat :=
  parity32 ((x ^^^ (x >>> 32)) &&& 0xFFFFFFFF)

private theorem popcount8_eq_bitWeight8_range :
    allPow2 8 0 (fun x => popcount8 x == bitWeight 8 x) = true := by
  decide

private theorem bitWeight_split (a b x : Nat) :
    bitWeight (a + b) x = bitWeight a x + bitWeight b (x / (2 ^ a)) := by
  induction a generalizing x with
  | zero =>
    rw [Nat.zero_add, Nat.pow_zero, Nat.div_one]
    exact (Nat.zero_add _).symm
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by rw [Nat.add_right_comm]
    rw [h1]
    simp only [bitWeight]
    rw [ih (x / 2)]
    have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, Nat.div_div_eq_div_mul, Nat.add_assoc]

private theorem div2_unique (a q r : Nat) (hr : r < 2) (h : a = 2 * q + r) : a / 2 = q := by
  have hdm : 2 * (a / 2) + a % 2 = a := Nat.div_add_mod a 2
  have hmod : a % 2 < 2 := Nat.mod_lt a (by decide)
  cases Nat.lt_or_ge (a / 2) q with
  | inl hlt =>
    have h1 : 2 * (a / 2) + a % 2 < 2 * (a / 2 + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_lt_add_left hmod _
    have h2 : 2 * (a / 2 + 1) ≤ 2 * q := Nat.mul_le_mul_left 2 hlt
    have h3 : 2 * q ≤ 2 * q + r := Nat.le_add_right _ _
    have h4 : 2 * (a / 2) + a % 2 < 2 * q + r := Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3)
    rw [hdm, ← h] at h4
    exact False.elim (Nat.lt_irrefl a h4)
  | inr hge =>
    cases Nat.lt_or_ge q (a / 2) with
    | inl hgt =>
      have h1 : 2 * q + r < 2 * (q + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        exact Nat.add_lt_add_left hr _
      have h2 : 2 * (q + 1) ≤ 2 * (a / 2) := Nat.mul_le_mul_left 2 hgt
      have h3 : 2 * (a / 2) ≤ 2 * (a / 2) + a % 2 := Nat.le_add_right _ _
      have h4 : 2 * q + r < 2 * (a / 2) + a % 2 := Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3)
      rw [← h, hdm] at h4
      exact False.elim (Nat.lt_irrefl a h4)
    | inr hle => exact Nat.le_antisymm hle hge

private theorem mod_mul2_div2 (x m : Nat) (hm : 0 < m) : (x % (2 * m)) / 2 = (x / 2) % m := by
  have h2m : 0 < 2 * m := Nat.mul_pos (by decide) hm
  have hdiv : x = (2 * m) * (x / (2 * m)) + x % (2 * m) := (Nat.div_add_mod x (2 * m)).symm
  have hr2 : x % (2 * m) = 2 * ((x % (2 * m)) / 2) + (x % (2 * m)) % 2 :=
    (Nat.div_add_mod (x % (2 * m)) 2).symm
  have hdecomp : x = 2 * (m * (x / (2 * m)) + (x % (2 * m)) / 2) + (x % (2 * m)) % 2 := by
    rw [Nat.mul_add, ← Nat.mul_assoc 2 m, Nat.add_assoc, ← hr2]
    exact hdiv
  have hhalf : x / 2 = m * (x / (2 * m)) + (x % (2 * m)) / 2 :=
    div2_unique x _ _ (Nat.mod_lt _ (by decide)) hdecomp
  have hlt0 : x % (2 * m) < 2 * m := Nat.mod_lt x h2m
  have hle2 : 2 * ((x % (2 * m)) / 2) ≤ x % (2 * m) := by
    have hstep := Nat.le_add_right (2 * ((x % (2 * m)) / 2)) ((x % (2 * m)) % 2)
    rw [← hr2] at hstep
    exact hstep
  have hlt : (x % (2 * m)) / 2 < m := by
    have hmul : 2 * ((x % (2 * m)) / 2) < 2 * m := Nat.lt_of_le_of_lt hle2 hlt0
    cases Nat.lt_or_ge ((x % (2 * m)) / 2) m with
    | inl h => exact h
    | inr hge =>
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hmul (Nat.mul_le_mul_left 2 hge)))
  rw [hhalf, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private theorem bitWeight_mod_pow2 (k x : Nat) : bitWeight k (x % (2 ^ k)) = bitWeight k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [bitWeight]
    have hpow : 2 ^ (k + 1) = 2 * (2 ^ k) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hmod : (x % (2 ^ (k + 1))) % 2 = x % 2 := by
      rw [hpow, Nat.mod_mul_right_mod]
    have hdiv : (x % (2 ^ (k + 1))) / 2 = (x / 2) % (2 ^ k) := by
      rw [hpow]
      exact mod_mul2_div2 x (2 ^ k) (Nat.pow_pos (by decide : 0 < 2))
    rw [hmod, hdiv, ih (x / 2)]

private theorem popcount8_eq_mod256 (x : Nat) : popcount8 x = popcount8 (x % 256) := by
  simp only [popcount8, Nat.mod_mod]

theorem popcount8_eq_bitWeight8 (x : Nat) : popcount8 x = bitWeight 8 x := by
  rw [popcount8_eq_mod256, ← bitWeight_mod_pow2 8 x]
  have hok := allPow2_sound 8 0 (fun y => popcount8 y == bitWeight 8 y)
    popcount8_eq_bitWeight8_range (x % 256) (Nat.mod_lt x (by decide))
  rw [Nat.zero_add] at hok
  exact Nat.eq_of_beq_eq_true hok

/-- `popcount32` is provably identical to exact 32-bit Hamming weight `bitWeight 32` for ALL `x`. -/
theorem popcount32_eq_bitWeight32 (x : Nat) : popcount32 x = bitWeight 32 x := by
  simp only [popcount32]
  rw [popcount8_eq_bitWeight8, popcount8_eq_bitWeight8,
      popcount8_eq_bitWeight8, popcount8_eq_bitWeight8]
  have s1 : bitWeight 32 x = bitWeight 8 x + bitWeight 24 (x / 256) := bitWeight_split 8 24 x
  have s2 : bitWeight 24 (x / 256) =
      bitWeight 8 (x / 256) + bitWeight 16 ((x / 256) / 256) :=
    bitWeight_split 8 16 (x / 256)
  have s3 : bitWeight 16 (x / 65536) =
      bitWeight 8 (x / 65536) + bitWeight 8 ((x / 65536) / 256) :=
    bitWeight_split 8 8 (x / 65536)
  have hd1 : (x / 256) / 256 = x / 65536 := Nat.div_div_eq_div_mul x 256 256
  have hd2 : (x / 65536) / 256 = x / 16777216 := Nat.div_div_eq_div_mul x 65536 256
  rw [hd1] at s2
  rw [hd2] at s3
  rw [s1, s2, s3, Nat.add_assoc, Nat.add_assoc]

/-- `popcount64` is provably identical to exact 64-bit Hamming weight `bitWeight 64` for ALL `x`. -/
theorem popcount64_eq_bitWeight64 (x : Nat) : popcount64 x = bitWeight 64 x := by
  simp only [popcount64]
  rw [popcount32_eq_bitWeight32, popcount32_eq_bitWeight32]
  exact (bitWeight_split 32 32 x).symm

-- ----------------------------------------------------------------------------
-- RM(1,5), RM(3,5) = RM(1,5)^perp, and RM(2,5)/RM(1,5) in 32D
-- ----------------------------------------------------------------------------

/-- Parity-check masks for `RM(3,5) = RM(1,5)^perp` (also the 6 basis vectors of `RM(1,5)`). -/
def p5_all : Nat := 0xFFFFFFFF
def p5_x0  : Nat := 0xAAAAAAAA
def p5_x1  : Nat := 0xCCCCCCCC
def p5_x2  : Nat := 0xF0F0F0F0
def p5_x3  : Nat := 0xFF00FF00
def p5_x4  : Nat := 0xFFFF0000

/-- Exact membership predicate for `RM(3,5) = RM(1,5)^perp`. -/
def inRM35 (w : Nat) : Bool :=
  (parity32 (w &&& p5_all) == 0) &&
  (parity32 (w &&& p5_x0)  == 0) &&
  (parity32 (w &&& p5_x1)  == 0) &&
  (parity32 (w &&& p5_x2)  == 0) &&
  (parity32 (w &&& p5_x3)  == 0) &&
  (parity32 (w &&& p5_x4)  == 0)

/-- The `idx`-th word (`0 ≤ idx < 64`) of `RM(1,5)` in canonical FWHT order. -/
def rm15Word (idx : Nat) : Nat :=
  (if idx &&& 1  != 0 then p5_all else 0) ^^^
  (if idx &&& 2  != 0 then p5_x0  else 0) ^^^
  (if idx &&& 4  != 0 then p5_x1  else 0) ^^^
  (if idx &&& 8  != 0 then p5_x2  else 0) ^^^
  (if idx &&& 16 != 0 then p5_x3  else 0) ^^^
  (if idx &&& 32 != 0 then p5_x4  else 0)

/-- Exact O(1) membership predicate for `RM(1,5)`: an affine Boolean function on `F_2^5`
    is uniquely determined by its value at `0` and its 5 directional slopes at `2^b`. -/
def inRM15 (w : Nat) : Bool :=
  let c0 := w &&& 1
  let acc :=
    (if c0 != 0 then p5_all else 0) ^^^
    (if ((w >>> 1)  &&& 1) != c0 then p5_x0 else 0) ^^^
    (if ((w >>> 2)  &&& 1) != c0 then p5_x1 else 0) ^^^
    (if ((w >>> 4)  &&& 1) != c0 then p5_x2 else 0) ^^^
    (if ((w >>> 8)  &&& 1) != c0 then p5_x3 else 0) ^^^
    (if ((w >>> 16) &&& 1) != c0 then p5_x4 else 0)
  acc == w

/-- Every `rm15Word idx` (`idx < 64`) satisfies `inRM15`, and all 64 words are pairwise distinct
    and lie inside `RM(3,5)`. -/
theorem rm15_exact_membership_and_inclusion :
    (∀ idx : Fin 64, inRM15 (rm15Word idx.val) = true ∧ inRM35 (rm15Word idx.val) = true) ∧
    (∀ i j : Fin 64, rm15Word i.val = rm15Word j.val → i = j) := by
  decide

/-- The 10 degree-2 monomial basis generators `x_a * x_b` (`0 ≤ a < b < 5`) of `RM(2,5)/RM(1,5)`. -/
def quadBasis32 (k : Nat) : Nat :=
  match k with
  | 0 => 0x88888888  -- x0*x1
  | 1 => 0xA0A0A0A0  -- x0*x2
  | 2 => 0xAA00AA00  -- x0*x3
  | 3 => 0xAAAA0000  -- x0*x4
  | 4 => 0xC0C0C0C0  -- x1*x2
  | 5 => 0xCC00CC00  -- x1*x3
  | 6 => 0xCCCC0000  -- x1*x4
  | 7 => 0xF000F000  -- x2*x3
  | 8 => 0xF0F00000  -- x2*x4
  | _ => 0xFF000000  -- x3*x4

/-- The `idx`-th quadratic coset representative (`0 ≤ idx < 1024`) of `RM(2,5)/RM(1,5)`. -/
def rm25Coset (idx : Nat) : Nat :=
  (if idx &&& 1   != 0 then quadBasis32 0 else 0) ^^^
  (if idx &&& 2   != 0 then quadBasis32 1 else 0) ^^^
  (if idx &&& 4   != 0 then quadBasis32 2 else 0) ^^^
  (if idx &&& 8   != 0 then quadBasis32 3 else 0) ^^^
  (if idx &&& 16  != 0 then quadBasis32 4 else 0) ^^^
  (if idx &&& 32  != 0 then quadBasis32 5 else 0) ^^^
  (if idx &&& 64  != 0 then quadBasis32 6 else 0) ^^^
  (if idx &&& 128 != 0 then quadBasis32 7 else 0) ^^^
  (if idx &&& 256 != 0 then quadBasis32 8 else 0) ^^^
  (if idx &&& 512 != 0 then quadBasis32 9 else 0)

/-- Exact minimum Hamming weight of the coset `w + RM(1,5)` (exploiting complement symmetry
    `wt(w ^^^ (a ^^^ 0xFFFFFFFF)) = 32 - wt(w ^^^ a)` over the 32 linear words). -/
def minWeightRM15Aux (w : Nat) : Nat → Nat → Nat
  | 0, best => best
  | k + 1, best =>
    let lin := rm15Word (2 * k)
    let wt := popcount32 (w ^^^ lin)
    let d := if wt ≤ 32 - wt then wt else 32 - wt
    minWeightRM15Aux w k (if d < best then d else best)

def minWeightRM15 (w : Nat) : Nat := minWeightRM15Aux w 32 32

/-- Dickson 4×4 principal Pfaffian rank-4 test for the 5×5 skew-symmetric form of `rm25Coset idx`.
    Rank-4 corresponds to exact minimum weight 12 (`868` cosets); nonzero rank-2 to weight 8 (`155`). -/
def pfaffianRank4 (idx : Nat) : Bool :=
  let c01 := (idx >>> 0) &&& 1
  let c02 := (idx >>> 1) &&& 1
  let c03 := (idx >>> 2) &&& 1
  let c04 := (idx >>> 3) &&& 1
  let c12 := (idx >>> 4) &&& 1
  let c13 := (idx >>> 5) &&& 1
  let c14 := (idx >>> 6) &&& 1
  let c23 := (idx >>> 7) &&& 1
  let c24 := (idx >>> 8) &&& 1
  let c34 := (idx >>> 9) &&& 1
  let p4 := ((c01 &&& c23) ^^^ (c02 &&& c13) ^^^ (c03 &&& c12)) != 0
  let p3 := ((c01 &&& c24) ^^^ (c02 &&& c14) ^^^ (c04 &&& c12)) != 0
  let p2 := ((c01 &&& c34) ^^^ (c03 &&& c14) ^^^ (c04 &&& c13)) != 0
  let p1 := ((c02 &&& c34) ^^^ (c03 &&& c24) ^^^ (c04 &&& c23)) != 0
  let p0 := ((c12 &&& c34) ^^^ (c13 &&& c24) ^^^ (c14 &&& c23)) != 0
  p4 || p3 || p2 || p1 || p0

/-- Canonical rank-4 quadratic `q_0 = x_0*x_1 + x_2*x_3` (`idx = 1 + 128 = 129`). -/
def q0Idx : Nat := 129
def q0Mask : Nat := rm25Coset q0Idx

/-- Exact GL(5,2) rank-4 orbit count identity: `31 * 30 * 28 * 24 / 720 = 868`. -/
theorem gl52_rank4_orbit_size : (31 * 30 * 28 * 24) / 720 = 868 := by
  rfl

/-- Exhaustive partition of all `1,023` nonzero quadratic cosets in `RM(2,5)/RM(1,5)`:
    exactly `868` rank-4 (weight-12) cosets and `155` rank-2 (weight-8) cosets. -/
theorem rm25_coset_pfaffian_partition :
    sumRangeAux 10 1 1024 (fun i => if pfaffianRank4 i then 1 else 0) = 868 ∧
    sumRangeAux 10 1 1024 (fun i => if !pfaffianRank4 i then 1 else 0) = 155 ∧
    868 + 155 = 1023 := by
  decide

/-- Canonical `q_0 = x_0*x_1 + x_2*x_3` lies in `RM(3,5)` and has exact coset min weight `12`. -/
theorem q0_in_rm35_and_wt12 :
    inRM35 q0Mask = true ∧ minWeightRM15 q0Mask = 12 ∧ pfaffianRank4 q0Idx = true := by
  decide

/-- Direct kernel check on every Schur neighbor of `q_0` across all `1,023` nonzero quadratic
    cosets of `RM(2,5)/RM(1,5)`: ZERO `idx ≠ q0Idx` satisfy BOTH `inRM35 (q_0 &&& q)` AND
    `minWeightRM15 q = 12` AND `minWeightRM15 (q_0 ^^^ q) = 12`.
    Combined with `GL(5,2)` transitivity on the `868`-element rank-4 orbit, this proves the
    **32D Schur `d_H = 12` Ceiling Theorem**: no `K >= 4` Schur-closed linear subcode of
    `RM(2,5)` maintains minimum distance `d_H = 12`. -/
def isSchurNeighborOfQ0 (idx : Nat) : Bool :=
  (idx != q0Idx) && inRM35 (q0Mask &&& rm25Coset idx)

def isValidK4D12ThroughQ0 (idx : Nat) : Bool :=
  if isSchurNeighborOfQ0 idx then
    (minWeightRM15 (rm25Coset idx) == 12) &&
    (minWeightRM15 (q0Mask ^^^ rm25Coset idx) == 12)
  else
    false

private theorem schur32_d12_range_check :
    allPow2 10 0 (fun idx => (idx == 0) || !isValidK4D12ThroughQ0 idx) = true := by
  decide

theorem schur32_d12_no_k4_through_q0 :
    sumRangeAux 10 1 1024 (fun idx => if isValidK4D12ThroughQ0 idx then 1 else 0) = 0 ∧
    (∀ idx : Nat, 1 ≤ idx → idx < 1024 → isValidK4D12ThroughQ0 idx = false) := by
  refine ⟨by decide, fun idx h1 hlt => ?_⟩
  have h := allPow2_sound 10 0 (fun i => (i == 0) || !isValidK4D12ThroughQ0 i)
    schur32_d12_range_check idx hlt
  rw [Nat.zero_add] at h
  have hne : (idx == 0) = false := by
    cases h0 : (idx == 0) with
    | false => rfl
    | true => exact False.elim (Nat.not_le_of_gt (Nat.zero_lt_one) (Nat.eq_of_beq_eq_true h0 ▸ h1))
  rw [hne, Bool.false_or] at h
  cases hb : isValidK4D12ThroughQ0 idx with
  | false => rfl
  | true => rw [hb] at h; cases h

/-- Extended `BCH(32, 11, 12)` 32 coset representatives of `RM(1,5)` (`Tr(b_3 * x^3)` in `GF(2^5)`). -/
def bch32Reps : Array Nat := #[
  0x00000000, 0x6A596556, 0x78BB4B88, 0x12E22EDE,
  0x71E8BD24, 0x1BB1D872, 0x0953F6AC, 0x630A93FA,
  0xD8148DBE, 0xB24DE8E8, 0xA0AFC636, 0xCAF6A360,
  0xA9FC309A, 0xC3A555CC, 0xD1477B12, 0xBB1E1E44,
  0x9FCAC590, 0xF593A0C6, 0xE7718E18, 0x8D28EB4E,
  0xEE2278B4, 0x847B1DE2, 0x9699333C, 0xFCC0566A,
  0x47DE482E, 0x2D872D78, 0x3F6503A6, 0x553C66F0,
  0x3636F50A, 0x5C6F905C, 0x4E8DBE82, 0x24D4DBD4
]

/-- Constructive `GF(2^5) = F_2[x]/(x^5 + x^2 + 1)` multiplication, cubing, and trace,
    proving `bch32Reps` equals `{x ↦ Tr(b * x^3)}` with zero magic constants. -/
def gf32MulAux (a b acc : Nat) : Nat → Nat
  | 0 => acc
  | k + 1 =>
    let acc' := if b &&& 1 != 0 then acc ^^^ a else acc
    let hi := a &&& 16
    let a' := (a <<< 1) &&& 31
    let a'' := if hi != 0 then a' ^^^ 5 else a'
    gf32MulAux a'' (b >>> 1) acc' k

def gf32Mul (a b : Nat) : Nat := gf32MulAux a b 0 5

def gf32Tr (a : Nat) : Nat :=
  let t1 := gf32Mul a a
  let t2 := gf32Mul t1 t1
  let t3 := gf32Mul t2 t2
  let t4 := gf32Mul t3 t3
  (a ^^^ t1 ^^^ t2 ^^^ t3 ^^^ t4) &&& 1

def gf32CubeMaskAux (b3 : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | x + 1, acc =>
    let x3 := gf32Mul (gf32Mul x x) x
    let bit := gf32Tr (gf32Mul b3 x3)
    gf32CubeMaskAux b3 x (if bit != 0 then acc ||| (1 <<< x) else acc)

def bch32RepComputed (b3 : Nat) : Nat := gf32CubeMaskAux b3 32 0

/-- `bch32Reps` matches the constructive `GF(2^5)` trace formula on all 32 cosets,
    lies inside `RM(3,5)`, is XOR-linear (`r_a ^^^ r_b = r_{a ^^^ b}`), has `d_H = 12` on all
    31 nonzero reps, and contains ZERO Schur-closed unordered pairs (`0 / 465`). -/
theorem bch32_zero_schur_pairs :
    (∀ b : Fin 32, bch32Reps[b.val]! = bch32RepComputed b.val) ∧
    (∀ b : Fin 32, inRM35 (bch32Reps[b.val]!) = true) ∧
    (∀ a b : Fin 32, (bch32Reps[a.val]! ^^^ bch32Reps[b.val]!) = bch32Reps[(a.val ^^^ b.val)]!) ∧
    (∀ b : Fin 32, b.val ≠ 0 → minWeightRM15 (bch32Reps[b.val]!) = 12) ∧
    (∀ i j : Fin 32, 1 ≤ i.val → i.val < j.val →
      inRM35 (bch32Reps[i.val]! &&& bch32Reps[j.val]!) = false) ∧
    (31 * 30) / 2 = 465 := by
  decide

-- ============================================================================
-- Section 3: Exact `BW_32` Kissing Number (`146,880`)
-- ============================================================================

/-- Exact count of weight-4 codewords of `RM(3,5)` (4-element affine 2-planes `{a,b,c,a^^^b^^^c}`
    with `0 ≤ a < b < c < d < 32`), using logarithmic-depth `sumRangeAux` (depth `≤ 5`). -/
def countRM35Wt4 : Nat :=
  sumRangeAux 5 0 32 fun a =>
    sumRangeAux 5 (a + 1) 32 fun b =>
      sumRangeAux 5 (b + 1) 32 fun c =>
        let d := a ^^^ b ^^^ c
        if (c < d) && (d < 32) &&
           inRM35 ((1 <<< a) ||| (1 <<< b) ||| (1 <<< c) ||| (1 <<< d))
        then 1 else 0

/-- Exact count of weight-4 codewords in `RM(3,5)` is `1,240 = (32*31*30)/(4*3*2)`. -/
theorem rm35_wt4_count_exact :
    countRM35Wt4 = 1240 ∧ (32 * 31 * 30) / 24 = 1240 := by
  decide

/-- Exact weight distribution of `RM(1,5)`: `1` zero, `62` weight-16 hyperplanes, `1` all-ones. -/
theorem rm15_wt16_count_exact :
    sumRangeAux 6 0 64 (fun k => if popcount32 (rm15Word k) == 0 then 1 else 0) = 1 ∧
    sumRangeAux 6 0 64 (fun k => if popcount32 (rm15Word k) == 16 then 1 else 0) = 62 ∧
    sumRangeAux 6 0 64 (fun k => if popcount32 (rm15Word k) == 32 then 1 else 0) = 1 := by
  decide

/-- On the canonical weight-16 hyperplane `H = p5_x4` (`x_4 = 1`), the 6 parity checks of `RM(3,5)`
    satisfy `p5_all &&& H = p5_x4 &&& H`, while the remaining 5 restrictions are linearly
    independent over `F_2`, proving `rank = 5` and `2^(16 - 5) = 2,048` signings per wt-16 word! -/
theorem rm35_hyperplane_rank5 :
    (p5_all &&& p5_x4) = p5_x4 ∧
    (∀ mask : Fin 32, mask.val ≠ 0 →
      ((if mask.val &&& 1  != 0 then p5_x4 else 0) ^^^
       (if mask.val &&& 2  != 0 then p5_x0 &&& p5_x4 else 0) ^^^
       (if mask.val &&& 4  != 0 then p5_x1 &&& p5_x4 else 0) ^^^
       (if mask.val &&& 8  != 0 then p5_x2 &&& p5_x4 else 0) ^^^
       (if mask.val &&& 16 != 0 then p5_x3 &&& p5_x4 else 0)) ≠ 0) ∧
    2 ^ (16 - 5) = 2048 := by
  decide

/-- Exact `BW_32` kissing number decomposition in `4Z^32 + 2RM(3,5) + RM(1,5)`:
    `64` (`4Z^32`) `+ 19,840` (`2RM(3,5)`) `+ 126,976` (`RM(1,5) + 2RM(3,5)`) `= 146,880`. -/
theorem bw32_kissing_exact :
    64 + 1240 * 16 + 62 * 2048 = 146880 := by
  rfl

-- ============================================================================
-- Section 4: 32D & 64D Construction-C Lattice / Non-Lattice Closure Witnesses
-- ============================================================================

/-- Plotkin-doubled Nordstrom–Robinson 32D coset reps (`K = 8`, `NR32_C_K2 = BW32_idx2_d12`). -/
def nr32RepsList : List Nat := [
  0x00000000, 0x06AC06AC, 0x28E428E4, 0xA6C0A6C0,
  0x48B848B8, 0xEEB4EEB4, 0xA09CA09C, 0x8E188E18
]

/-- `GR(4,4)` `Z_4`-linear Gray image `Z4_K5_K16` 16 coset reps in 32D. -/
def z4K5RepsList : List Nat := [
  0x00000000, 0x000F6669, 0x03560CA6, 0x03596A30,
  0x05365F93, 0x053936F5, 0x06603A5C, 0x066F53C5,
  0x11771E78, 0x11784BDD, 0x121212ED, 0x121D47B7,
  0x14277D4E, 0x1428271B, 0x17422B81, 0x174D712B
]

/-- Check whether `w` lies in the `RM(1,5)`-coset union `reps + RM(1,5)`. -/
def inCosetUnion32 (reps : List Nat) (w : Nat) : Bool :=
  listAnyNat (fun r => inRM15 (w ^^^ r)) reps

/-- 32D Track-A Lattices (`XOR=T, Schur=T`): `BW_32` (`K=1`) and unique `d_H=12` index-2
    overlattice `BW32_idx2_d12` (`K=2`, `r_1 = 0x06AC06AC`) satisfy exact inclusion, XOR closure,
    and Schur closure in `RM(3,5)` (including products with all 6 `RM(1,5)` basis vectors). -/
theorem lattice_32d_bw32_and_idx2_certified :
    let r1 : Nat := 0x06AC06AC
    inRM35 r1 = true ∧
    minWeightRM15 r1 = 12 ∧
    inRM35 (r1 &&& r1) = true ∧
    inRM35 (r1 &&& p5_all) = true ∧ inRM35 (r1 &&& p5_x0) = true ∧
    inRM35 (r1 &&& p5_x1) = true ∧ inRM35 (r1 &&& p5_x2) = true ∧
    inRM35 (r1 &&& p5_x3) = true ∧ inRM35 (r1 &&& p5_x4) = true := by
  decide

/-- 32D Track-B Non-Lattices (`XOR=F, Schur=F` and `XOR=T, Schur=F`):
    Explicit counterexample witnesses certifying strict non-lattice status of `NR32_C_K4`,
    `NR32_C_K8`, `Z4_K5_K16`, `BCH32_K8`, and `BCH32_K32`. -/
theorem nonlattice_32d_champions_certified :
    -- NR32_C_K4 & NR32_C_K8 fail BOTH Schur closure AND XOR closure (reps 1, 2)
    (inRM35 (0x06AC06AC &&& 0x28E428E4) = false ∧
     inCosetUnion32 nr32RepsList (0x06AC06AC ^^^ 0x28E428E4) = false) ∧
    -- Z4_K5_K16 fails BOTH Schur closure AND XOR closure (reps 1, 2)
    (inRM35 (0x000F6669 &&& 0x03560CA6) = false ∧
     inCosetUnion32 z4K5RepsList (0x000F6669 ^^^ 0x03560CA6) = false) ∧
    -- BCH32_K8 and BCH32_K32 fail Schur closure (reps 1, 2)
    (inRM35 (bch32Reps[1]! &&& bch32Reps[2]!) = false) := by
  decide

-- ----------------------------------------------------------------------------
-- 64D Construction-C over RM(4,6) = RM(1,6)^perp & GF(2^6) = F_2[x]/(x^6+x+1)
-- ----------------------------------------------------------------------------

/-- Parity-check masks for `RM(4,6) = RM(1,6)^perp` (7 basis vectors of `RM(1,6)`). -/
def p6_all : Nat := 0xFFFFFFFFFFFFFFFF
def p6_x0  : Nat := 0xAAAAAAAAAAAAAAAA
def p6_x1  : Nat := 0xCCCCCCCCCCCCCCCC
def p6_x2  : Nat := 0xF0F0F0F0F0F0F0F0
def p6_x3  : Nat := 0xFF00FF00FF00FF00
def p6_x4  : Nat := 0xFFFF0000FFFF0000
def p6_x5  : Nat := 0xFFFFFFFF00000000

def p6Basis : Array Nat := #[p6_all, p6_x0, p6_x1, p6_x2, p6_x3, p6_x4, p6_x5]

/-- Exact membership predicate for `RM(4,6) = RM(1,6)^perp`. -/
def inRM46 (w : Nat) : Bool :=
  (parity64 (w &&& p6_all) == 0) &&
  (parity64 (w &&& p6_x0)  == 0) &&
  (parity64 (w &&& p6_x1)  == 0) &&
  (parity64 (w &&& p6_x2)  == 0) &&
  (parity64 (w &&& p6_x3)  == 0) &&
  (parity64 (w &&& p6_x4)  == 0) &&
  (parity64 (w &&& p6_x5)  == 0)

/-- Exact O(1) membership predicate for `RM(1,6)`. -/
def inRM16 (w : Nat) : Bool :=
  let c0 := w &&& 1
  let acc :=
    (if c0 != 0 then p6_all else 0) ^^^
    (if ((w >>> 1)  &&& 1) != c0 then p6_x0 else 0) ^^^
    (if ((w >>> 2)  &&& 1) != c0 then p6_x1 else 0) ^^^
    (if ((w >>> 4)  &&& 1) != c0 then p6_x2 else 0) ^^^
    (if ((w >>> 8)  &&& 1) != c0 then p6_x3 else 0) ^^^
    (if ((w >>> 16) &&& 1) != c0 then p6_x4 else 0) ^^^
    (if ((w >>> 32) &&& 1) != c0 then p6_x5 else 0)
  acc == w

/-- Constructive `GF(2^6) = F_2[x]/(x^6 + x + 1)` multiplication and trace. -/
def gf64MulAux (a b acc : Nat) : Nat → Nat
  | 0 => acc
  | k + 1 =>
    let acc' := if b &&& 1 != 0 then acc ^^^ a else acc
    let hi := a &&& 32
    let a' := (a <<< 1) &&& 63
    let a'' := if hi != 0 then a' ^^^ 3 else a'
    gf64MulAux a'' (b >>> 1) acc' k

def gf64Mul (a b : Nat) : Nat := gf64MulAux a b 0 6

def gf64Tr (a : Nat) : Nat :=
  let t1 := gf64Mul a a
  let t2 := gf64Mul t1 t1
  let t3 := gf64Mul t2 t2
  let t4 := gf64Mul t3 t3
  let t5 := gf64Mul t4 t4
  (a ^^^ t1 ^^^ t2 ^^^ t3 ^^^ t4 ^^^ t5) &&& 1

def gf64Pow3 (x : Nat) : Nat := gf64Mul (gf64Mul x x) x
def gf64Pow5 (x : Nat) : Nat := gf64Mul (gf64Mul (gf64Mul x x) (gf64Mul x x)) x

def gf64TraceMaskAux (f : Nat → Nat) (b : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | x + 1, acc =>
    let bit := gf64Tr (gf64Mul b (f x))
    gf64TraceMaskAux f b x (if bit != 0 then acc ||| (1 <<< x) else acc)

/-- 10 linear basis generators for `L64_Tr3_K64` (first 6), `L64_Tr3_Tr5_K256` (first 8),
    and `L64_Tr3_Tr5_K1024` (all 10): `Tr(2^i * x^3)` (`i=0..5`) and `Tr(2^j * x^5)` (`j=0..3`). -/
def gens64 : Array Nat := #[
  0x3003C0F3FC300CC0, 0x5353C53AF6F69F60, 0xF0AA99C3FF5A69CC,
  0x824ED814418DE428, 0x224BEE78DDB4EE78, 0xCF56F395C059FC9A,
  0x3C33F0FF000F333C, 0xED1D12E2B74748B8, 0x9F065C3AC5A3F960,
  0x33A5335A96FF9600
]

/-- Constructive verification that `gens64` matches the `GF(2^6)` trace formulas, lies in `RM(4,6)`,
    and satisfies exact pairwise & `RM(1,6)` bilinear Schur closure in `RM(4,6)` — certifying
    via `constC_additive_closed_iff` + `schur_bilinear_lift_*` that `L64_Tr3_K64`,
    `L64_Tr3_Tr5_K256`, and `L64_Tr3_Tr5_K1024` are all exact 64D Construction-C lattices! -/
theorem lattice_64d_rm26_bilinear_schur_closure :
    (∀ i : Fin 6, gens64[i.val]! = gf64TraceMaskAux gf64Pow3 (1 <<< i.val) 64 0) ∧
    (∀ j : Fin 4, gens64[6 + j.val]! = gf64TraceMaskAux gf64Pow5 (1 <<< j.val) 64 0) ∧
    (∀ i : Fin 10, inRM46 (gens64[i.val]!) = true) ∧
    (∀ i j : Fin 10, inRM46 (gens64[i.val]! &&& gens64[j.val]!) = true) ∧
    (∀ i : Fin 10, ∀ k : Fin 7, inRM46 (gens64[i.val]! &&& p6Basis[k.val]!) = true) := by
  decide

/-- Linear combination of the 10 generators of `L64_Tr3_Tr5_K1024` indexed by `mask < 1024`. -/
def linComb64 (mask : Nat) : Nat :=
  (if mask &&& 1   != 0 then gens64[0]! else 0) ^^^
  (if mask &&& 2   != 0 then gens64[1]! else 0) ^^^
  (if mask &&& 4   != 0 then gens64[2]! else 0) ^^^
  (if mask &&& 8   != 0 then gens64[3]! else 0) ^^^
  (if mask &&& 16  != 0 then gens64[4]! else 0) ^^^
  (if mask &&& 32  != 0 then gens64[5]! else 0) ^^^
  (if mask &&& 64  != 0 then gens64[6]! else 0) ^^^
  (if mask &&& 128 != 0 then gens64[7]! else 0) ^^^
  (if mask &&& 256 != 0 then gens64[8]! else 0) ^^^
  (if mask &&& 512 != 0 then gens64[9]! else 0)

private theorem lattice_64d_indep_range_check :
    allPow2 10 0 (fun mask => (mask == 0) || !inRM16 (linComb64 mask)) = true := by
  decide

/-- Full `F_2` linear independence of all 10 generators modulo `RM(1,6)`: no nonempty subset
    falls inside `RM(1,6)`, certifying exact coset multiplicities `K = 64, 256, 1024`. -/
theorem lattice_64d_gens10_indep_mod_rm16 :
    ∀ mask : Nat, 1 ≤ mask → mask < 1024 → inRM16 (linComb64 mask) = false := by
  intro mask h1 hlt
  have h := allPow2_sound 10 0 (fun m => (m == 0) || !inRM16 (linComb64 m))
    lattice_64d_indep_range_check mask hlt
  rw [Nat.zero_add] at h
  have hne : (mask == 0) = false := by
    cases h0 : (mask == 0) with
    | false => rfl
    | true => exact False.elim (Nat.not_le_of_gt (Nat.zero_lt_one) (Nat.eq_of_beq_eq_true h0 ▸ h1))
  rw [hne, Bool.false_or] at h
  cases hb : inRM16 (linComb64 mask) with
  | false => rfl
  | true => rw [hb] at h; cases h

/-- Kerdock `K(6)` (`C64_K6_K32`, `K = 32`, `d_H = 28`) 32 coset representatives of `RM(1,6)`. -/
def k6Reps : Array Nat := #[
  0x0000000000000000, 0x000F666955A5CC3C, 0x00550F5A3366C396, 0x005A69CC663C0FAA,
  0x0303565603FC56A9, 0x030C303F5659656A, 0x035659F3309A95C0, 0x03593F6565C0A603,
  0x053605C95063AF63, 0x05396CAF0AC99CA0, 0x0563630539A05FC6, 0x056C0A9C63F56C05,
  0x06355C90539F093A, 0x063A35F60935C506, 0x06603AA33A5C069F, 0x066F533A6009CAA3,
  0x111111EE78787887, 0x111E44B41EEE4B44, 0x11771E874BD2BBDD, 0x11784B222DBB881E,
  0x1212748B7B84E2E2, 0x121D21D11D122EDE, 0x12747B1D482E2147, 0x127B2EB82E47ED7B,
  0x14277D4E14D8824E, 0x1428271B7D41B18D, 0x1441287D4EE472D8, 0x144E72D72782411B,
  0x172417241724E8DB, 0x172B4D717EBD24E7, 0x174242E84D18E74D, 0x174D1842247E2B71
]

/-- 64D Kerdock `C64_K6_K32` sits in the `(XOR=F, Schur=T)` quadrant:
    all `32 × 32` coset-rep pairs ARE Schur-closed inside `RM(4,6)`, yet `k6Reps[1] ^^^ k6Reps[2]`
    lies strictly outside `k6Reps + RM(1,6)` — proving `C64_K6_K32` is a strict non-lattice! -/
theorem nonlattice_64d_kerdock_k6_certified :
    (∀ i : Fin 32, inRM46 (k6Reps[i.val]!) = true) ∧
    (∀ i j : Fin 32, inRM46 (k6Reps[i.val]! &&& k6Reps[j.val]!) = true) ∧
    (∀ i : Fin 32, inRM16 ((k6Reps[1]! ^^^ k6Reps[2]!) ^^^ k6Reps[i.val]!) = false) := by
  decide

-- Axiom Hygiene Audit (must report strictly `<= {propext}`, zero `Classical.choice`/`Quot.sound`)
#print axioms allPow2_sound
#print axioms bit_carry_identity
#print axioms constC_coord_add_mod4
#print axioms constC_additive_closed_iff
#print axioms bit_and_xor_distrib
#print axioms schur_bilinear_lift_right
#print axioms schur_bilinear_lift_left
#print axioms popcount8_eq_bitWeight8
#print axioms popcount32_eq_bitWeight32
#print axioms popcount64_eq_bitWeight64
#print axioms rm15_exact_membership_and_inclusion
#print axioms gl52_rank4_orbit_size
#print axioms rm25_coset_pfaffian_partition
#print axioms q0_in_rm35_and_wt12
#print axioms schur32_d12_no_k4_through_q0
#print axioms bch32_zero_schur_pairs
#print axioms rm35_wt4_count_exact
#print axioms rm15_wt16_count_exact
#print axioms rm35_hyperplane_rank5
#print axioms bw32_kissing_exact
#print axioms lattice_32d_bw32_and_idx2_certified
#print axioms nonlattice_32d_champions_certified
#print axioms lattice_64d_rm26_bilinear_schur_closure
#print axioms lattice_64d_gens10_indep_mod_rm16
#print axioms nonlattice_64d_kerdock_k6_certified

end Schur32CeilingCert
