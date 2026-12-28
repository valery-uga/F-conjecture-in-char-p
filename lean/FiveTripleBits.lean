import FiveTriplePacked

namespace FP.Five.Test.Triple.Packed
open FP.Five.Order FP.Five.Verify Centers

private theorem bound (n x : ℕ) {i : ℕ} (hi : i<n) : digit (packedW x n) i ≤ 56212 := by
  have := packed x n hi
  have := raw_bound (digit x i)
  omega

private theorem comp (n x : ℕ) {i : ℕ} (hi : i<n) :
    digit (packedW x n ^^^ stripe n 262143) i = 262143-digit (packedW x n) i := by
  rw [bxor,at_stripe hi (by decide),invert (by have := bound n x hi; omega)]

private theorem reject_lt (n d r w : ℕ) {i : ℕ} (hi : i<n)
    (p : (rawWeight (digit d i) + offset r i) < rawWeight (digit w i))
    (q : (rawWeight (digit d i) + offset r i) < 56212 - rawWeight (digit w i)) :
    digit (rejects n (packedW d n) (field r n) (packedW w n)) i < 2^18 := by
  let t := packedW d n + field r n
  let u := packedW w n ^^^ stripe n 262143
  have a {j} (hj : j<n) : digit t j = digit (packedW d n) j + offset r j := by
    unfold t; rw [Order.add (n:=n) _ hj,at_field r hj]
    intro k hk
    rw [at_field r hk]
    have := bound n d hk
    have := offset_lt r k
    omega
  have b {j} (hj : j<n) : digit (t+u) j =
      digit (packedW d n) j + offset r j + (262143-digit (packedW w n) j) := by
    unfold u
    rw [Order.add (n:=n) _ hj,a hj,comp _ _ hj]
    intro k hk
    rw [a hk,comp _ _ hk]
    have := bound n d hk
    have := offset_lt r k
    omega
  have f {j} (hj : j<n) : digit (t+packedW w n) j =
      digit (packedW d n) j + offset r j + digit (packedW w n) j := by
    rw [Order.add (n:=n) _ hj,a hj]
    intro k hk
    rw [a hk]
    have := bound n d hk
    have := bound n w hk
    have := offset_lt r k
    omega
  have := packed d n hi
  have := packed w n hi
  change digit ((t+u+stripe n 1) ||| (t+packedW w n+stripe n (262144-56212))) i < _
  rw [dor]
  apply Nat.or_lt_two_pow
  · rw [Order.add (n:=n) _ hi,b hi,at_stripe hi (by decide)]
    · omega
    · intro k hk
      rw [b hk,at_stripe hk (by decide)]
      have := bound n d hk
      have := offset_lt r k
      omega
  · rw [Order.add (n:=n) _ hi,f hi,at_stripe hi (by decide)]
    · omega
    · intro k hk
      rw [f hk,at_stripe hk (by decide)]
      have := bound n d hk
      have := bound n w hk
      have := offset_lt r k
      omega

def Close (x y z : ℕ) (i : ℕ) :=
  let d := rawWeight (digit (x ^^^ y ^^^ z) i)
  d + offset z i < rawWeight (digit (x ^^^ y) i) ∧
  d + offset z i < 56212 - rawWeight (digit (x ^^^ y) i) ∧
  d + offset y i < rawWeight (digit (x ^^^ z) i) ∧
  d + offset y i < 56212 - rawWeight (digit (x ^^^ z) i) ∧
  d + offset x i < rawWeight (digit (y ^^^ z) i) ∧
  d + offset x i < 56212 - rawWeight (digit (y ^^^ z) i)

theorem no_close {n x y z i : ℕ} (t : marked n x y z) (hi : i < n) : ¬ Close x y z i := by
  rintro ⟨p,q,r,s,u,v⟩
  let d := packedW (x ^^^ y ^^^ z) n
  let a := rejects n d (field z n) (packedW (x ^^^ y) n)
  let b := rejects n d (field y n) (packedW (x ^^^ z) n)
  let c := rejects n d (field x n) (packedW (y ^^^ z) n)
  have ax : digit a i < 2^18 := reject_lt n _ _ _ hi p q
  have bx : digit b i < 2^18 := reject_lt n _ _ _ hi r s
  have cx : digit c i < 2^18 := reject_lt n _ _ _ hi u v
  have small : digit (a ||| b ||| c) i < 2^18 := by
    rw [dor,dor]
    exact Nat.or_lt_two_pow (Nat.or_lt_two_pow ax bx) cx
  have f := congrArg (fun w => digit w i) t
  change digit ((a ||| b ||| c) &&& stripe n 262144) i = digit (stripe n 262144) i at f
  rw [Order.band,at_stripe hi (by decide)] at f
  exact (not_le.mpr small) (f.ge.trans Nat.and_le_left)

end FP.Five.Test.Triple.Packed
