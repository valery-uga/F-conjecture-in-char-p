import FiveTripleBits
import FiveVerifyTemplate

/-! Group all 24 images of the second centre into the same packed
comparison. Each block of the matrix runs through the signed third
centres in the given interval. -/
namespace FP.Five.Test.Triple.Matrix
open FP.Five.Order FP.Five.Verify Centers
set_option maxHeartbeats 15000000
set_option maxRecDepth 10000

def stack (n : ℕ) (f : G → ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => slab (f (Fin.ofNat 24 (23-m))) 0 n ||| (stack n f m <<< (56*n))

def table (u n : ℕ) :=
  let z := slab seed u n
  let g (q : G) (e : Bool) := Batch.expected z n q e ||| (z &&& stripe n (65535*2^40))
  stack (2*n) (fun q => g q false ||| (g q true <<< (56*n))) 24

def get (i : ℕ) (q : G) := digit (table 0 43) (i+Batch.shift 43 q false)

def arm (n i j : ℕ) (q : G) :=
  let x := get i 0 % 2^40
  let y := get j q % 2^40
  if (x &&& y) = 0 ∨ (x &&& reverse y) = 0 ∨ (y &&& reverse x) = 0 ∨
      reverse (x ||| y) = 0 then 0
  else stripe n (get j q)

def special (u i j : ℕ) :=
  u = 33 ∧ ((i = 4 ∧ j = 33) ∨ (i = 23 ∧ j = 25) ∨ (i = 25 ∧ j = 33))

instance (u i j : ℕ) : Decidable (special u i j) := by unfold special; infer_instance

def grid (u n i j : ℕ) := Packed.marked (24*(48*n)) (stripe (24*(48*n)) (get i 0))
  (stack (48*n) (arm (48*n) i j) 24) (stack (48*n) (fun _ => table u n) 24)

instance (u n i j : ℕ) : Decidable (grid u n i j) := by unfold grid; infer_instance

def row (u n i : ℕ) := ∀ j : Fin (u+n), i ≤ j.val → ¬ special u i j.val → grid u n i j.val

instance (u n i : ℕ) : Decidable (row u n i) := by unfold row; infer_instance

theorem template0 : ∀ q e, Batch.template (table 0 43) 0 43 q e := by decide +kernel
theorem template1 : ∀ q e, Batch.template (table 24 9) 24 9 q e := by decide +kernel
theorem template2 : ∀ q e, Batch.template (table 33 2) 33 2 q e := by decide +kernel
theorem template3 : ∀ q e, Batch.template (table 35 8) 35 8 q e := by decide +kernel

end FP.Five.Test.Triple.Matrix
