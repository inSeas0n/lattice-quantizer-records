/-!
# Negative-Control Certificate for `Schur32CeilingCert`

MUST fail to compile (`lean` exit code != 0).
Attempts to claim that a `K = 4`, `d_H = 12` Schur-closed linear subcode exists through `q_0`
in `RM(2,5)/RM(1,5)` (contradicting the 32D Schur `d_H = 12` Ceiling Theorem).
-/

namespace Schur32CeilingCertNeg

def p5_all : Nat := 0xFFFFFFFF
def p5_x0  : Nat := 0xAAAAAAAA
def p5_x1  : Nat := 0xCCCCCCCC
def p5_x2  : Nat := 0xF0F0F0F0
def p5_x3  : Nat := 0xFF00FF00
def p5_x4  : Nat := 0xFFFF0000

def popcount8 (x : Nat) : Nat :=
  let y := x &&& 0xFF
  let y := (y &&& 0x55) + ((y >>> 1) &&& 0x55)
  let y := (y &&& 0x33) + ((y >>> 2) &&& 0x33)
  (y &&& 0x0F) + ((y >>> 4) &&& 0x0F)

def popcount32 (x : Nat) : Nat :=
  popcount8 x + popcount8 (x >>> 8) + popcount8 (x >>> 16) + popcount8 (x >>> 24)

def inRM35 (w : Nat) : Bool :=
  (popcount32 (w &&& p5_all) % 2 == 0) &&
  (popcount32 (w &&& p5_x0)  % 2 == 0) &&
  (popcount32 (w &&& p5_x1)  % 2 == 0) &&
  (popcount32 (w &&& p5_x2)  % 2 == 0) &&
  (popcount32 (w &&& p5_x3)  % 2 == 0) &&
  (popcount32 (w &&& p5_x4)  % 2 == 0)

/-- FALSE claim: `BCH32_K32` reps `r_1 = 0x6A596556` and `r_2 = 0x78BB4B88` are Schur-closed
    inside `RM(3,5)` (in reality, `0 / 465` pairs in `BCH(32,11,12)` are Schur-closed). -/
theorem impossible_bch32_schur_closed :
    inRM35 (0x6A596556 &&& 0x78BB4B88) = true := by
  decide

end Schur32CeilingCertNeg
