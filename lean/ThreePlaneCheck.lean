import ThreeMinimal

namespace FP.Three
open Descent Rank.Cubic

set_option maxRecDepth 8192
set_option maxHeartbeats 25000000

/- Fifty copies of a 50-bit word, spaced 59 bits apart. The bit in
position 60i is then precisely bit i of the original word. -/
def stretch : ℕ → ℕ
| 0 => 0
| n+1 => 1 + 2^59 * stretch n

def selector := (2^(60*50) - 1) / (2^60 - 1)

def testPart (x base : ℕ) : Bool :=
  (List.range 27).all fun j =>
    ((x >>> j) &&& selector) ==
      ((((plane j >>> base) % 2^50) * stretch 50) &&& selector)

def planeCheck (base : ℕ) : List ℕ → Bool
| [] => true
| x :: xs => (testPart x base && testPart (x >>> 3000) (base+50)) &&
    planeCheck (base+100) xs

theorem plane_data : planeCheck 0 chunks = true := by decide +kernel

def ascending (lower : ℕ) : ℕ → ℕ → Bool
| 0, _ => true
| n+1, x => decide (lower ≤ mask x) && ascending (mask x + 1) n (x >>> 60)

def orderedRows (lower : ℕ) : List ℕ → Bool
| [] => true
| x :: xs => ascending lower 100 x && orderedRows (mask (x >>> (60*99)) + 1) xs

theorem ordered_data : orderedRows 0 chunks = true := by decide +kernel

theorem add_check : ∀ x y : F, lookup addData (encode x).val (encode y).val =
    (encode (x+y)).val := by decide +kernel

theorem mul_check : ∀ x y : F, lookup mulData (encode x).val (encode y).val =
    (encode (x*y)).val := by decide +kernel

theorem frob_check : ∀ x : F, ∀ m : Fin 3,
    lookup frobData (encode x).val m.val = (encode (x^(3^m.val))).val := by decide +kernel

end FP.Three
