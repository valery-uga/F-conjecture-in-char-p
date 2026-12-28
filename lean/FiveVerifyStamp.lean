import FiveVerifyFast
namespace FP.Five.Verify.All
open FP.Five.Order Batch Test

/-- Pair the permuted mask with the radius of its own lane. -/
def stamp (p : Packet) :=
  (result p &&& stripe 131072 full) ||| (routed p &&& stripe 131072 (65535*2^40))

theorem join_word (x y : ℕ) (hy : y < 2^56) :
    (x &&& full) ||| (y &&& (65535*2^40)) = x%2^40 + (y >>> 40)*2^40 := by
  have eq : y &&& (65535*2^40) = (y >>> 40)*2^40 := by
    rw [← Nat.shiftLeft_eq,← Nat.shiftLeft_eq]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
        show (65535:ℕ) = 2^16 - 1 by decide,
        Nat.testBit_two_pow_sub_one]
    by_cases h : 40 ≤ i
    · rw [Nat.add_sub_of_le h]
      by_cases b : i < 56
      · simp [h,show i-40<16 by omega]
      · have t := hy.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (not_lt.mp b))
        simp [Nat.testBit_lt_two_pow t]
    · simp [h]
  rw [eq,show full = 2^40-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mul_comm (y >>> 40),Nat.add_comm, Nat.or_comm]
  exact (Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt x (by decide : (0:ℕ)<2^40)) _).symm

theorem stamp_valid (p : Packet) : Valid (stamp p) := by
  intro i
  by_cases hi : i < 131072
  · have t : digit (stamp p) i =
        digit (result p) i % 2^40 + offset (routed p) i * 2^40 := by
      rw [stamp,dor,Order.band,Order.band,at_stripe hi (by decide),at_stripe hi (by decide),
          join_word _ _ (digit_lt _ _)]
      rfl
    have f : set (digit (stamp p) i) = set (digit (result p) i) := by
      rw [← mask_low (digit (stamp p) i), show full=2^40-1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod,t,Nat.add_mul_mod_self_right,Nat.mod_mod]
      exact (by simpa only [full,Nat.and_two_pow_sub_one_eq_mod] using mask_low (digit (result p) i))
    rw [f]
    refine (result_price p i hi).trans_eq ?_
    unfold offset
    rw [t]; simp only [offset,Nat.shiftRight_eq_div_pow]
    omega
  · have t : digit (stamp p) i = 0 := by
      rw [stamp,dor,Order.band,Order.band,
        high (x:=stripe 131072 full) (n:=131072) (by decide +kernel) (not_lt.mp hi),
        high (x:=stripe 131072 (65535*2^40)) (n:=131072) (by decide +kernel) (not_lt.mp hi)]
      simp
    rw [t,zero]; omega

/-- Compact valid lanes can be copied into any larger vector by a
sequence of shifts. The last selector sets every unused entry to zero. -/
def scatter (settings value : ℕ) :=
  let s := step (fun k x =>
      let j := 19-k
      pick 960140 (settings >>> j) (x <<< (56*2^j)) x) value 20
  pick 960140 (settings >>> 20) s 0

theorem scatter_valid (settings value : ℕ) (h : Valid value) :
    Valid (scatter settings value) := by
  have z : Valid 0 := by intro i; simp [offset,digit,zero]
  apply copy _ z
  apply step_ok _ h
  intro k x hx
  exact copy (shift_l hx _) hx _ _

end FP.Five.Verify.All
