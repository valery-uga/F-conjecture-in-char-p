import FiveBuckets

/-! Packed, machine-independent lower bounds for entire families of
distance tests. The 56-bit lane carries the price in units of 1. -/
namespace FP.Five.Test
open Finset FP.Five.Order

def bitPlane (x n : ℕ) (v : V) := (x >>> v.val) &&& stripe n 1
def packedW (x n : ℕ) := ∑ v, bitPlane x n v * (weightAt v).toNat

def allFar (x n y t : ℕ) : Prop :=
  (((packedW (x ^^^ stripe n y) n + field x n + stripe n (131072-t)) &&&
    stripe n 131072) = stripe n 131072)

instance (x n y t : ℕ) : Decidable (allFar x n y t) := by unfold allFar; infer_instance


theorem plane (x n : ℕ) (v : V) {i : ℕ} (hi : i < n) :
    digit (bitPlane x n v) i = if (digit x i).testBit v.val then 1 else 0 := by
  rw [bitPlane,Order.band,at_stripe hi (by decide),
      show (1:ℕ) = 2^1-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  have k := v.isLt
  unfold digit
  rw [Nat.testBit_mod_two_pow,decide_eq_true (by omega : v.val < 56),Bool.true_and,
      Nat.testBit_eq_decide_div_mod_eq,← Nat.shiftRight_add,Nat.add_comm v.val,
      Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ v.val]
  simp
  split <;> omega

theorem times {x n m : ℕ} (hx : ∀ i < n, digit x i ≤ 1) (hm : m ≤ 2162)
    {i : ℕ} (hi : i < n) : digit (x*m) i = digit x i * m := by
  induction m generalizing i with
  | zero => simp [digit]
  | succ m ih =>
    rw [Nat.mul_succ,Nat.mul_succ,Order.add (n:=n) _ hi,ih (by omega) hi]
    intro j hj
    rw [ih (by omega) hj]
    have := hx j hj
    have := Nat.mul_le_mul_right m this
    omega

theorem partial_sum (x n : ℕ) (s : Finset V) {i : ℕ} (hi : i < n) :
    (digit (∑ v ∈ s,bitPlane x n v * (weightAt v).toNat) i : ℤ) =
      ∑ v ∈ s, if (digit x i).testBit v.val then weightAt v else 0 := by
  have a (v : V) (j : ℕ) (hj : j<n) :
      (digit (bitPlane x n v * (weightAt v).toNat) j : ℤ) =
      if (digit x j).testBit v.val then weightAt v else 0 := by
    have h₁ : ∀ k < n, digit (bitPlane x n v) k ≤ 1 := by
      intro k hk; rw [plane x n v hk]; split <;> decide
    rw [times h₁ (by unfold weightAt; split <;> decide) hj,plane x n v hj]
    split <;> simp [Int.toNat_of_nonneg ((by decide : (0:ℤ) ≤ 1081).trans (positive v))]
  induction s using Finset.induction_on generalizing i with
  | empty => simp [digit]
  | @insert v s hv ih =>
    rw [sum_insert hv,sum_insert hv,Order.add (n:=n) _ hi,Nat.cast_add,a v i hi,ih hi]
    intro j hj
    have h : (∑ u ∈ s, if (digit x j).testBit u.val then weightAt u else (0:ℤ)) ≤ 86480 := by
      have h₁ : s.card ≤ 40 := (card_le_univ s).trans_eq (Fintype.card_fin 40)
      calc
        _ ≤ ∑ _u ∈ s, (2162:ℤ) := sum_le_sum (by intro u _; unfold weightAt; split_ifs <;> decide)
        _ ≤ 86480 := by simp; omega
    have t := a v j hj
    have := ih hj
    have : weightAt v ≤ 2162 := by unfold weightAt; split <;> decide
    split at t <;> omega

theorem packed (x n : ℕ) {i : ℕ} (hi : i < n) :
    (digit (packedW x n) i : ℤ) = rawWeight (digit x i) := partial_sum x n univ hi

theorem raw_bound (x : ℕ) : rawWeight x ≤ 56212 := by
  rw [← raw_eq]
  have := wt_compl (set x)
  have pos : 0 ≤ wt (set x)ᶜ := by
    unfold wt Centers.weight; apply sum_nonneg; intro v _
    have := positive v
    split <;> omega
  omega

theorem far {x n y t i : ℕ} (f : allFar x n y t) (h : i < n)
    (hy : y < 2^56) (ht : t ≤ 131072) :
    (t : ℤ) ≤ rawWeight (digit x i ^^^ y) + offset x i := by
  let a := packedW (x ^^^ stripe n y) n
  have p {j} (hj : j<n) : (digit a j : ℤ) = rawWeight (digit x j ^^^ y) := by
    unfold a
    rw [packed _ _ hj,bxor,at_stripe hj hy]
  have q {j} (hj : j<n) : digit (a + field x n) j = digit a j + offset x j := by
    rw [Order.add (n:=n) _ hj,at_field x hj]
    intro k hk
    rw [at_field x hk]
    have := p hk
    have := raw_bound (digit x k ^^^ y)
    have := offset_lt x k
    omega
  have d := congrArg (fun w => digit w i) f
  change digit (((a + field x n + stripe n (131072-t)) &&& stripe n 131072)) i =
      digit (stripe n 131072) i at d
  rw [Order.band,at_stripe h (by decide),Order.add (n:=n) _ h,q h,at_stripe h (by omega)] at d
  · have := p h
    have : ((digit a i + offset x i + (131072-t)) &&& 131072) ≤ digit a i + offset x i + (131072-t) := Nat.and_le_left
    omega
  intro k hk
  rw [q hk,at_stripe hk (by omega)]
  have := p hk
  have := raw_bound (digit x k ^^^ y)
  have := offset_lt x k
  omega

end FP.Five.Test
