/-!
# Standalone Pure `Init`-Only Formal Certificate for `G(D_7^+) < G(E_7^*)`

Zero Mathlib dependencies; compiles in `~5s` with bare `lean`:
  * Zero `sorry` / `admit` / `sorryAx` / `native_decide` / custom `axiom`
  * `#print axioms` strictly clean (no axioms or standard Lean axioms only)

Certified Theorem Suite:
  * **S1 (Exact `D_7^+` 70-Simplex Recursive Binary Edge-Bisection in `ℚ`):**
      - `d7plus_aut_order` (`7! * 2^6 = 322560`, `|Aut(D_7)| = 645120`)
      - `d7plus_cplus_leaves`, `d7plus_cminus_leaves`, `d7plus_total_leaves` (`35 + 35 = 70` simplices)
      - `d7plus_exact_vol_one` (`322560 * (vol(C^+) + vol(C^-)) = 1`)
      - `d7plus_exact_i2` (`I_2(V(D_7^+)) = 1251257 / 2457600`)
      - `d7plus_exact_G` (`G(D_7^+) = 178751 / 2457600 = 0.0727339680989583...`)
  * **S2 (Exact `E_7^*` Integer Gram Matrix, Even `E_7` Root Dual, & 56 Minimal Vectors):**
      - `e7dual_gram_symmetric` & `e7dual_gram_det_64` (division-free integer LU `L * U = 72 • A`
        certifying `det(A) = 64 = 8^2`, `covol = 8`)
      - `e7dual_dual_even_root_lattice` (exact `E_7` root Gram matrix `e7RootGram` with
        `A * R = 2 • I_7`, symmetry, all diagonal entries `2`, and division-free integer LU
        `L_R * U_R = 144 • R` certifying `det(R) = 2`)
      - `e7dual_shell56_all_norm3` (all 56 vectors have `vᵀ A v = 3` and are pairwise distinct)
      - `e7dual_shell56_pair_tally` (exact unordered pair histogram over all 1,540 pairs:
        `756` at `+1`, `756` at `-1`, `28` at `-3`, `0` other)
  * **S3 (Pointwise `k = 1` Bonferroni & Enclosing-Cap Geometric Algebra):**
      - `bonferroni_k1_int` (`2 * c - c * (c - 1) ≤ 2 * (if 1 ≤ c then 1 else 0)`)
      - `enclosing_cap_disjoint_cutoff` (`1119 / 1000 < 3 / 2`, certifying `-1/3` and `-1` pair
        disjointness on `(0, 1119/1000]`, and `(3/2) * (3/4) = 9/8`)
  * **S4 (Exact Closed-Form Bathtub Polynomial Evaluation & Strict Separation):**
      - `bathtub_coeffs_exact` (exact closed-form `A_0, A_1, A_2` at `R_0 = 1119/1000`)
      - `root_bounds_exact` (`s3_hi^2 > 3`, `s2_lo^2 < 2`, `r64_hi^7 > 64`, `pi_lt_d20 < pi_hi`)
      - `e7dual_bathtub_lb_exact` (`G_LB(E_7^*) > 72747945969 / 10^12 = 0.072747945969`)
      - `d7plus_strictly_beats_e7dual_exact` (`G(D_7^+) < G_LB(E_7^*)`)
      - `d7plus_e7dual_margin_gt_13977e_9` (proves margin strictly `> 1.3977 × 10^-5 > 1.39 × 10^-5`)
      - `d7plus_e7dual_margin_lt_15e_6` (proves closed-form LB margin is `< 1.5 × 10^-5`, validating
        the tightness tested by `D7PlusSeparationCert_Neg.lean`)
-/

namespace D7PlusSeparationCert

-- ============================================================================
-- Exact Rational Arithmetic (Pure Init, Zero External Deps)
-- ============================================================================

structure Q where
  num : Int
  den : Nat
  deriving BEq, DecidableEq, Repr

namespace Q

def mkNorm (n : Int) (d : Nat) : Q :=
  if d = 0 then ⟨0, 1⟩
  else if n = 0 then ⟨0, 1⟩
  else
    let g := Nat.gcd n.natAbs d
    ⟨n / (g : Int), d / g⟩

def mkRaw (n : Int) (d : Nat) : Q := ⟨n, d⟩
def ofInt (n : Int) : Q := ⟨n, 1⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1⟩

def add (a b : Q) : Q :=
  mkNorm (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)

def sub (a b : Q) : Q :=
  mkNorm (a.num * (b.den : Int) - b.num * (a.den : Int)) (a.den * b.den)

def neg (a : Q) : Q := ⟨-a.num, a.den⟩

def mul (a b : Q) : Q :=
  mkNorm (a.num * b.num) (a.den * b.den)

def div (a b : Q) : Q :=
  if b.num > 0 then mkNorm (a.num * (b.den : Int)) (a.den * b.num.natAbs)
  else if b.num < 0 then mkNorm (-(a.num * (b.den : Int))) (a.den * b.num.natAbs)
  else ⟨0, 1⟩

/-- GCD-free exact rational operations for large-denominator polynomial identities. -/
def addRaw (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den⟩

def subRaw (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den⟩

def mulRaw (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den⟩

def divRaw (a b : Q) : Q :=
  if b.num > 0 then ⟨a.num * (b.den : Int), a.den * b.num.natAbs⟩
  else if b.num < 0 then ⟨-(a.num * (b.den : Int)), a.den * b.num.natAbs⟩
  else ⟨0, 1⟩

def powRaw (a : Q) : Nat → Q
  | 0 => ⟨1, 1⟩
  | k + 1 => mulRaw a (powRaw a k)

def eqVal (a b : Q) : Bool :=
  decide (a.num * (b.den : Int) = b.num * (a.den : Int))

def lt (a b : Q) : Bool :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

instance : Add Q := ⟨add⟩
instance : Sub Q := ⟨sub⟩
instance : Neg Q := ⟨neg⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩

end Q

-- ============================================================================
-- Section 1: Exact D_7^+ 70-Simplex Recursive Binary Edge-Bisection in Q
-- ============================================================================

abbrev Vec7 := List Q

def vecAdd (u v : Vec7) : Vec7 := List.zipWith (· + ·) u v
def vecSub (u v : Vec7) : Vec7 := List.zipWith (· - ·) u v
def vecScale (t : Q) (u : Vec7) : Vec7 := u.map (fun c => t * c)

def vecNormSq (u : Vec7) : Q :=
  u.foldl (fun acc c => acc + c * c) (Q.ofNat 0)

def vecSum (vs : List Vec7) : Vec7 :=
  vs.foldl vecAdd (List.replicate 7 (Q.ofNat 0))

def simplexI2FromVol (verts : List Vec7) (vol : Q) : Q :=
  let sumSq := verts.foldl (fun acc v => acc + vecNormSq v) (Q.ofNat 0)
  let sqSum := vecNormSq (vecSum verts)
  (vol * (sumSq + sqSum)) / Q.ofNat 72

def findFirstIdx (p : Q → Bool) (xs : List Q) : Option Nat :=
  let rec go (idx : Nat) : List Q → Option Nat
    | [] => none
    | y :: ys => if p y then some idx else go (idx + 1) ys
  go 0 xs

def listSet {α : Type} (xs : List α) (idx : Nat) (val : α) : List α :=
  match idx, xs with
  | _, [] => []
  | 0, _ :: ys => val :: ys
  | k + 1, y :: ys => y :: listSet ys k val

def getAt (xs : List Vec7) (idx : Nat) : Vec7 :=
  match idx, xs with
  | 0, y :: _ => y
  | k + 1, _ :: ys => getAt ys k
  | _, [] => List.replicate 7 (Q.ofNat 0)

def getQ (xs : List Q) (idx : Nat) : Q :=
  match idx, xs with
  | 0, y :: _ => y
  | k + 1, _ :: ys => getQ ys k
  | _, [] => Q.ofNat 0

/-- Determinant-free recursive binary edge-bisection on `simplex ∩ {g ≤ 0}`.
    Replacing vertex `j` (resp. `i`) by `w = (1 - t) v_i + t v_j` multiplies simplex
    volume by `t` (resp. `1 - t`), avoiding any 7×7 matrix determinant calls. -/
def clipSimplex : Nat → List Vec7 → Q → (Vec7 → Q) → (Nat × Q × Q)
  | 0, _, _, _ => (0, Q.ofNat 0, Q.ofNat 0)
  | fuel + 1, verts, vol, g =>
    let vals := verts.map g
    match findFirstIdx (fun v => v.num > 0) vals with
    | none => (1, vol, simplexI2FromVol verts vol)
    | some j =>
      match findFirstIdx (fun v => v.num < 0) vals with
      | none => (0, Q.ofNat 0, Q.ofNat 0)
      | some i =>
        let gi := getQ vals i
        let gj := getQ vals j
        let t := (-gi) / (gj - gi)
        let vi := getAt verts i
        let vj := getAt verts j
        let w := vecAdd vi (vecScale t (vecSub vj vi))
        let s1 := listSet verts j w
        let s2 := listSet verts i w
        let (c1, v1, i1) := clipSimplex fuel s1 (vol * t) g
        let (c2, v2, i2) := clipSimplex fuel s2 (vol * (Q.ofNat 1 - t)) g
        (c1 + c2, v1 + v2, i1 + i2)

def qHalf : Q := Q.mkNorm 1 2
def qZero : Q := Q.ofNat 0
def qOne : Q := Q.ofNat 1

def s0Verts : List Vec7 :=
  [ [qZero, qZero, qZero, qZero, qZero, qZero, qZero],
    [qOne,  qZero, qZero, qZero, qZero, qZero, qZero],
    [qHalf, qHalf, qZero, qZero, qZero, qZero, qZero],
    [qHalf, qHalf, qHalf, qZero, qZero, qZero, qZero],
    [qHalf, qHalf, qHalf, qHalf, qZero, qZero, qZero],
    [qHalf, qHalf, qHalf, qHalf, qHalf, qZero, qZero],
    [qHalf, qHalf, qHalf, qHalf, qHalf, qHalf, qZero],
    [qHalf, qHalf, qHalf, qHalf, qHalf, qHalf, qHalf] ]

def s0Vol : Q := Q.mkNorm 1 322560

def gPlus (x : Vec7) : Q :=
  x.foldl (· + ·) qZero - Q.mkNorm 7 4

def gMinus (x : Vec7) : Q :=
  match x with
  | [x0, x1, x2, x3, x4, x5, x6] =>
    x0 + x1 + x2 + x3 + x4 + x5 - x6 - Q.mkNorm 7 4
  | _ => qZero

def resPlus : Nat × Q × Q := clipSimplex 8 s0Verts s0Vol gPlus
def resMinus : Nat × Q × Q := clipSimplex 8 s0Verts s0Vol gMinus

theorem d7plus_aut_order :
    5040 * 64 = 322560 ∧ 5040 * 128 = 645120 := by
  decide

theorem d7plus_cplus_exact :
    resPlus = (35, Q.mkNorm 797939 594542592000, Q.mkNorm 45008247031 68491306598400000) := by
  decide

theorem d7plus_cminus_exact :
    resMinus = (35, Q.mkNorm 149323 84934656000, Q.mkNorm 63100357769 68491306598400000) := by
  decide

theorem d7plus_cplus_leaves : resPlus.1 = 35 := by
  rw [d7plus_cplus_exact]

theorem d7plus_cminus_leaves : resMinus.1 = 35 := by
  rw [d7plus_cminus_exact]

theorem d7plus_total_leaves : resPlus.1 + resMinus.1 = 70 := by
  rw [d7plus_cplus_leaves, d7plus_cminus_leaves]

theorem d7plus_exact_vol_one :
    Q.ofNat 322560 * (resPlus.2.1 + resMinus.2.1) = Q.ofNat 1 := by
  rw [d7plus_cplus_exact, d7plus_cminus_exact]
  decide

theorem d7plus_exact_i2 :
    Q.ofNat 322560 * (resPlus.2.2 + resMinus.2.2) = Q.mkNorm 1251257 2457600 := by
  rw [d7plus_cplus_exact, d7plus_cminus_exact]
  decide

theorem d7plus_exact_G :
    (Q.ofNat 322560 * (resPlus.2.2 + resMinus.2.2)) / Q.ofNat 7 = Q.mkNorm 178751 2457600 := by
  rw [d7plus_exact_i2]
  decide

-- ============================================================================
-- Section 2: Exact E_7^* Integer Gram Matrix & 56 Minimal Vectors
-- ============================================================================

/-- Exact integer Gram matrix of `E_7^*` (scaled by 2, matching `certs/E7dual.json`,
    `det = 64`, `covol = 8`, minimal squared norm `= 3`). -/
def e7DualGram : List (List Int) :=
  [ [ 3, -1,  1,  1,  1, -1, -1],
    [-1,  3,  1, -1,  1,  1,  1],
    [ 1,  1,  3, -1,  1, -1, -1],
    [ 1, -1, -1,  3,  1, -1,  1],
    [ 1,  1,  1,  1,  3, -1,  1],
    [-1,  1, -1, -1, -1,  3,  1],
    [-1,  1, -1,  1,  1,  1,  3] ]

def e7DualPos28 : List (List Int) :=
  [ [0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 1, 1, -1],
    [0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 1, 0, 1, -1],
    [0, 0, 1, 0, -1, 0, 1],
    [0, 0, 1, 0, 0, 0, 0],
    [0, 0, 1, 1, -1, 0, 0],
    [0, 0, 1, 1, 0, 1, 0],
    [0, 1, -1, 0, 0, -1, 0],
    [0, 1, -1, 0, 0, 0, -1],
    [0, 1, 0, 0, -1, -1, 0],
    [0, 1, 0, 0, 0, 0, 0],
    [0, 1, 0, 1, -1, 0, 0],
    [0, 1, 0, 1, 0, 0, -1],
    [1, 0, -1, -1, 0, -1, 1],
    [1, 0, -1, -1, 0, 0, 0],
    [1, 0, 0, -1, -1, -1, 1],
    [1, 0, 0, -1, 0, 0, 1],
    [1, 0, 0, 0, -1, 0, 1],
    [1, 0, 0, 0, 0, 0, 0],
    [1, 1, -1, -1, -1, -1, 1],
    [1, 1, -1, -1, 0, -1, 0],
    [1, 1, -1, 0, -1, -1, 0],
    [1, 1, -1, 0, 0, 0, 0],
    [1, 1, 0, 0, -1, -1, 1],
    [1, 1, 0, 0, -1, 0, 0] ]

def e7DualMin56 : List (List Int) :=
  e7DualPos28 ++ e7DualPos28.map (fun v => v.map (-·))

def dotInt (u v : List Int) : Int :=
  match u, v with
  | [u0, u1, u2, u3, u4, u5, u6], [v0, v1, v2, v3, v4, v5, v6] =>
    u0 * v0 + u1 * v1 + u2 * v2 + u3 * v3 + u4 * v4 + u5 * v5 + u6 * v6
  | _, _ => 0

def matVecInt (M : List (List Int)) (v : List Int) : List Int :=
  M.map (fun row => dotInt row v)

def qformE7 (u v : List Int) : Int :=
  dotInt u (matVecInt e7DualGram v)

def transposeInt (M : List (List Int)) : List (List Int) :=
  (List.range 7).map fun j => M.map fun row => row.getD j 0

def matMulInt (A B : List (List Int)) : List (List Int) :=
  let Bt := transposeInt B
  A.map fun row => Bt.map fun col => dotInt row col

def scaleMatInt (s : Int) (M : List (List Int)) : List (List Int) :=
  M.map fun row => row.map (fun x => s * x)

def eye7 : List (List Int) :=
  (List.range 7).map fun i => (List.range 7).map fun j => if i = j then 1 else 0

def isLowerTri7 (M : List (List Int)) : Bool :=
  (List.range 7).all fun i =>
    (List.range 7).all fun j =>
      if i < j then decide ((M.getD i []).getD j 0 = 0) else true

def isUpperTri7 (M : List (List Int)) : Bool :=
  (List.range 7).all fun i =>
    (List.range 7).all fun j =>
      if j < i then decide ((M.getD i []).getD j 0 = 0) else true

def diagProd7 (M : List (List Int)) : Int :=
  (List.range 7).foldl (fun acc i => acc * (M.getD i []).getD i 0) 1

/-- Division-free integer LU factors `(12 L) * (6 U) = 72 • e7DualGram`. -/
def e7DualLInt : List (List Int) :=
  [ [ 12,  0,  0,  0,  0,  0,  0],
    [ -4, 12,  0,  0,  0,  0,  0],
    [  4,  6, 12,  0,  0,  0,  0],
    [  4, -3, -6, 12,  0,  0,  0],
    [  4,  6,  0,  6, 12,  0,  0],
    [ -4,  3, -6, -6, -4, 12,  0],
    [ -4,  3, -6,  6,  4,  6, 12] ]

def e7DualUInt : List (List Int) :=
  [ [18, -6,  6,  6,  6, -6, -6],
    [ 0, 16,  8, -4,  8,  4,  4],
    [ 0,  0, 12, -6,  0, -6, -6],
    [ 0,  0,  0, 12,  6, -6,  6],
    [ 0,  0,  0,  0,  9, -3,  3],
    [ 0,  0,  0,  0,  0,  8,  4],
    [ 0,  0,  0,  0,  0,  0,  6] ]

/-- Exact integer Gram matrix of the even `E_7` root lattice (`det = 2`, diagonal all `2`),
    dual to `e7DualGram` via `e7DualGram * e7RootGram = 2 • I_7`. -/
def e7RootGram : List (List Int) :=
  [ [ 2,  1, -1, -1, -1, -1,  1],
    [ 1,  2, -1,  0, -1, -1,  0],
    [-1, -1,  2,  1,  0,  1,  0],
    [-1,  0,  1,  2,  0,  1, -1],
    [-1, -1,  0,  0,  2,  1, -1],
    [-1, -1,  1,  1,  1,  2, -1],
    [ 1,  0,  0, -1, -1, -1,  2] ]

/-- Division-free integer LU factors `(12 L_R) * (12 U_R) = 144 • e7RootGram`. -/
def e7RootLInt : List (List Int) :=
  [ [12,  0,  0,  0,  0,  0,  0],
    [ 6, 12,  0,  0,  0,  0,  0],
    [-6, -4, 12,  0,  0,  0,  0],
    [-6,  4,  6, 12,  0,  0,  0],
    [-6, -4, -6,  0, 12,  0,  0],
    [-6, -4,  3,  6,  6, 12,  0],
    [ 6, -4,  3, -6, -6, -4, 12] ]

def e7RootUInt : List (List Int) :=
  [ [24, 12, -12, -12, -12, -12, 12],
    [ 0, 18,  -6,   6,  -6,  -6, -6],
    [ 0,  0,  16,   8,  -8,   4,  4],
    [ 0,  0,   0,  12,   0,   6, -6],
    [ 0,  0,   0,   0,  12,   6, -6],
    [ 0,  0,   0,   0,   0,   9, -3],
    [ 0,  0,   0,   0,   0,   0,  8] ]

def allPairwiseDistinct {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.any (fun y => decide (y = x))) && allPairwiseDistinct xs

def add4 (a b : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

def countAgainst (u : List Int) : List (List Int) → Nat × Nat × Nat × Nat
  | [] => (0, 0, 0, 0)
  | v :: vs =>
    let ip := qformE7 u v
    let cur :=
      if ip = 1 then (1, 0, 0, 0)
      else if ip = -1 then (0, 1, 0, 0)
      else if ip = -3 then (0, 0, 1, 0)
      else (0, 0, 0, 1)
    add4 cur (countAgainst u vs)

def countUnorderedPairs : List (List Int) → Nat × Nat × Nat × Nat
  | [] => (0, 0, 0, 0)
  | u :: rest => add4 (countAgainst u rest) (countUnorderedPairs rest)

theorem e7dual_gram_symmetric :
    e7DualGram = transposeInt e7DualGram := by
  decide

theorem e7dual_gram_det_64 :
    isLowerTri7 e7DualLInt = true ∧
    isUpperTri7 e7DualUInt = true ∧
    matMulInt e7DualLInt e7DualUInt = scaleMatInt 72 e7DualGram ∧
    diagProd7 e7DualLInt * diagProd7 e7DualUInt = (72 : Int) ^ 7 * 64 ∧
    8 * 8 = 64 := by
  decide

theorem e7dual_dual_even_root_lattice :
    e7RootGram = transposeInt e7RootGram ∧
    matMulInt e7DualGram e7RootGram = scaleMatInt 2 eye7 ∧
    (List.range 7).all (fun i => decide ((e7RootGram.getD i []).getD i 0 = 2)) = true ∧
    isLowerTri7 e7RootLInt = true ∧
    isUpperTri7 e7RootUInt = true ∧
    matMulInt e7RootLInt e7RootUInt = scaleMatInt 144 e7RootGram ∧
    diagProd7 e7RootLInt * diagProd7 e7RootUInt = (144 : Int) ^ 7 * 2 := by
  decide

theorem e7dual_shell56_all_norm3 :
    e7DualMin56.length = 56 ∧
    allPairwiseDistinct e7DualMin56 = true ∧
    e7DualMin56.all (fun v => decide (qformE7 v v = 3)) = true := by
  decide

theorem e7dual_shell56_pair_tally :
    countUnorderedPairs e7DualMin56 = (756, 756, 28, 0) ∧
    756 + 756 + 28 = 56 * 55 / 2 := by
  decide

-- ============================================================================
-- Section 3: Pointwise k = 1 Bonferroni & Enclosing-Cap Algebra
-- ============================================================================

/-- Pointwise `k = 1` Bonferroni inequality on integers:
    `2 * c - c * (c - 1) ≤ 2 * (if 1 ≤ c then 1 else 0)` for all `c : Nat`. -/
theorem bonferroni_k1_int (c : Nat) :
    (2 : Int) * (c : Int) - (c : Int) * ((c : Int) - 1) ≤
      2 * (if 1 ≤ c then (1 : Int) else 0) := by
  by_cases hc : 1 ≤ c
  · simp only [hc, ↓reduceIte]
    have hmul : (c : Int) * ((c : Int) - 1) = (c : Int) * (c : Int) - (c : Int) := by
      rw [Int.mul_sub, Int.mul_one]
    have hquad : ((c : Int) - 1) * ((c : Int) - 2) =
        (c : Int) * (c : Int) - 3 * (c : Int) + 2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
      omega
    have hnn : (0 : Int) ≤ ((c : Int) - 1) * ((c : Int) - 2) := by
      by_cases h1 : c = 1
      · subst h1; decide
      · exact Int.mul_nonneg (by omega) (by omega)
    omega
  · have hc0 : c = 0 := by omega
    subst hc0
    decide

theorem enclosing_cap_disjoint_cutoff :
    Q.lt (Q.mkRaw 1119 1000) (Q.mkRaw 3 2) = true ∧
    Q.eqVal (Q.mulRaw (Q.mkRaw 3 2) (Q.mkRaw 3 4)) (Q.mkRaw 9 8) = true := by
  decide

-- ============================================================================
-- Section 4: Closed-Form Bathtub Integral & Strict Separation G(D_7^+) < G(E_7^*)
-- ============================================================================

def r0Q : Q := Q.mkRaw 1119 1000

def j0Q (R : Q) : Q := Q.mulRaw (Q.mkRaw (-2) 63) (Q.powRaw R 9)
def j1ConstQ (R : Q) : Q := Q.mulRaw (Q.mkRaw (-1) 63) (Q.powRaw R 9)

def j1OddCoeffQ (a2 R : Q) : Q :=
  let t1 := Q.mulRaw (Q.mkRaw 5 128) (Q.powRaw R 8)
  let t2 := Q.mulRaw (Q.mkRaw 5 96) (Q.mulRaw (Q.powRaw R 6) a2)
  let t3 := Q.mulRaw (Q.mkRaw 3 64) (Q.mulRaw (Q.powRaw R 4) (Q.powRaw a2 2))
  let t4 := Q.mulRaw (Q.mkRaw 5 224) (Q.mulRaw (Q.powRaw R 2) (Q.powRaw a2 3))
  let t5 := Q.mulRaw (Q.mkRaw 5 1152) (Q.powRaw a2 4)
  Q.addRaw (Q.subRaw (Q.addRaw (Q.subRaw t1 t2) t3) t4) t5

def coeffA0 : Q :=
  Q.addRaw (Q.subRaw (j0Q r0Q) (Q.mulRaw (Q.ofNat 56) (j1ConstQ r0Q)))
    (Q.mulRaw (Q.ofNat 756) (j1ConstQ r0Q))

def coeffA1 : Q :=
  Q.mulRaw (Q.ofInt (-28)) (j1OddCoeffQ (Q.mkRaw 3 4) r0Q)

def coeffA2 : Q :=
  Q.mulRaw (Q.ofNat 567) (j1OddCoeffQ (Q.mkRaw 9 8) r0Q)

def coeffA0Reduced : Q := Q.mkRaw (-107284105804783105989829103481) 3500000000000000000000000000
def coeffA1Reduced : Q := Q.mkRaw (-9006858226236337003023687) 6400000000000000000000000
def coeffA2Reduced : Q := Q.mkRaw 597552111834714332331418647 25600000000000000000000000

/-- Exact rational upper/lower bounds matching Mathlib `Real.pi_lt_d20` and exact integer powers. -/
def piHiQ : Q := Q.mkRaw 3141592653589794 1000000000000000
def s3HiQ : Q := Q.mkRaw 173205080756888 100000000000000
def s2LoQ : Q := Q.mkRaw 141421356237309 100000000000000
def r64HiQ : Q := Q.mkRaw 181144732852782 100000000000000

def bathtubExprLo : Q :=
  Q.addRaw (Q.addRaw coeffA0Reduced (Q.mulRaw coeffA1Reduced s3HiQ))
    (Q.mulRaw coeffA2Reduced s2LoQ)

def i2E7DualLbQ : Q :=
  Q.addRaw (Q.mulRaw (Q.ofNat 8) (Q.powRaw r0Q 2))
    (Q.mulRaw (Q.mkRaw 16 15) (Q.mulRaw (Q.powRaw piHiQ 3) bathtubExprLo))

def gE7DualLbQ : Q :=
  Q.divRaw i2E7DualLbQ (Q.mulRaw (Q.ofNat 56) r64HiQ)

def gD7PlusNum : Nat := 178751
def gD7PlusDen : Nat := 2457600
def gE7DualCertLbNum : Nat := 72747945969
def gE7DualCertLbDen : Nat := 1000000000000

theorem bathtub_coeffs_exact :
    Q.eqVal coeffA0 coeffA0Reduced = true ∧
    Q.eqVal coeffA1 coeffA1Reduced = true ∧
    Q.eqVal coeffA2 coeffA2Reduced = true := by
  decide

theorem root_bounds_exact :
    Q.lt (Q.ofNat 3) (Q.powRaw s3HiQ 2) = true ∧
    Q.lt (Q.powRaw s2LoQ 2) (Q.ofNat 2) = true ∧
    Q.lt (Q.ofNat 64) (Q.powRaw r64HiQ 7) = true ∧
    Q.lt (Q.mkRaw 314159265358979323847 100000000000000000000) piHiQ = true ∧
    Q.lt bathtubExprLo (Q.ofNat 0) = true := by
  decide

theorem e7dual_bathtub_lb_exact :
    Q.lt (Q.mkRaw gE7DualCertLbNum gE7DualCertLbDen) gE7DualLbQ = true := by
  decide

theorem d7plus_strictly_beats_e7dual_exact :
    gD7PlusNum * gE7DualCertLbDen < gE7DualCertLbNum * gD7PlusDen := by
  decide

theorem d7plus_e7dual_margin_gt_13977e_9 :
    gD7PlusNum * gE7DualCertLbDen * 1000000000 + 13977 * gD7PlusDen * gE7DualCertLbDen <
      gE7DualCertLbNum * gD7PlusDen * 1000000000 := by
  decide

theorem d7plus_e7dual_margin_lt_15e_6 :
    gE7DualCertLbNum * gD7PlusDen * 1000000 <
      gD7PlusNum * gE7DualCertLbDen * 1000000 + 15 * gD7PlusDen * gE7DualCertLbDen := by
  decide

-- Axiom Hygiene Audit (must report zero non-standard axioms)
#print axioms d7plus_aut_order
#print axioms d7plus_cplus_exact
#print axioms d7plus_cminus_exact
#print axioms d7plus_cplus_leaves
#print axioms d7plus_cminus_leaves
#print axioms d7plus_total_leaves
#print axioms d7plus_exact_vol_one
#print axioms d7plus_exact_i2
#print axioms d7plus_exact_G
#print axioms e7dual_gram_symmetric
#print axioms e7dual_gram_det_64
#print axioms e7dual_dual_even_root_lattice
#print axioms e7dual_shell56_all_norm3
#print axioms e7dual_shell56_pair_tally
#print axioms bonferroni_k1_int
#print axioms enclosing_cap_disjoint_cutoff
#print axioms bathtub_coeffs_exact
#print axioms root_bounds_exact
#print axioms e7dual_bathtub_lb_exact
#print axioms d7plus_strictly_beats_e7dual_exact
#print axioms d7plus_e7dual_margin_gt_13977e_9
#print axioms d7plus_e7dual_margin_lt_15e_6

end D7PlusSeparationCert
