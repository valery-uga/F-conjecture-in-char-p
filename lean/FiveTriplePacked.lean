import FiveVerifySquare

/-! Parallel exclusion of signed third centres. The two strict distance
inequalities for each pair are compared in the six low 18-bit fields.
If at least one comparison fails, that lane's bit 18 is set. -/
namespace FP.Five.Test.Triple.Packed
open FP.Five.Order FP.Five.Verify Centers

def rejects (n d r w : ℕ) :=
  (d+r+(w ^^^ stripe n 262143)+stripe n 1) ||| (d+r+w+stripe n (262144-56212))

def marked (n x y z : ℕ) :=
  let d := packedW (x ^^^ y ^^^ z) n
  let a := rejects n d (field z n) (packedW (x ^^^ y) n)
  let b := rejects n d (field y n) (packedW (x ^^^ z) n)
  let c := rejects n d (field x n) (packedW (y ^^^ z) n)
  ((a ||| b ||| c) &&& stripe n 262144) = stripe n 262144

instance (n x y z : ℕ) : Decidable (marked n x y z) := by unfold marked; infer_instance

def lane (i : Early) (q : G) := earlyMask i q + (radius (embed i)).toNat * 2^40
def col (i : Early) := rep (embed i) + (radius (embed i)).toNat * 2^40

def check (i j : Early) (q : G) :=
  let x := rep (embed i)
  let y := earlyMask j q
  if (x &&& y) = 0 ∨ (x &&& reverse y) = 0 ∨ (y &&& reverse x) = 0 ∨
      reverse (x ||| y) = 0 then True
  else marked 1152 (stripe 1152 (col i)) (stripe 1152 (lane j q)) template

instance (i j : Early) (q : G) : Decidable (check i j q) := by
  unfold check
  dsimp only
  infer_instance

def Row (i : Early) := ∀ j : Early, i ≤ j → ∀ q, check i j q

instance (i : Early) : Decidable (Row i) := by unfold Row; infer_instance

end FP.Five.Test.Triple.Packed
