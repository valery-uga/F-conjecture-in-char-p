import FiveVerifyStamp
import FiveVerifyReadSparse

/-! All 480070 representatives versus one oriented center of price 14029.
The two flags are the intersection and the complement of the union.
When the sum of their weights suffices, both certificates are zero. -/
namespace FP.Five.Verify.All
open FP.Five.Order Batch Test

abbrev Data := Packet × ℕ

def complete (p : Data) := scatter p.1.2.2 p.2

def plan (x t : ℕ) :=
  let a := slab t 0 480070
  let b := slab t 480070 480070
  let u := stripe 480070 x
  test 480070 (offer 480070 (u &&& seed) a a)
    (offer 480070 ((u ||| seed) ^^^ stripe 480070 full) b b) 14029 seed

instance (x t : ℕ) : Decidable (plan x t) := by unfold plan; infer_instance

def Row (x : ℕ) := ∀ j : I,
  h (set x ∩ set (rep j)) + h (set x ∪ set (rep j)) ≤ 14029 + radius j

theorem lookup (i : I) :
    set (digit seed i.val) = set (rep i) ∧ (offset seed i.val : ℤ) = radius i := by
  have h : rep i < 2^40 := Nat.mod_lt _ (by decide)
  rw [offset,seed_at]
  constructor
  · rw [← mask_low (rep i + (radius i).toNat * 2^40),full,
      Nat.and_two_pow_sub_one_eq_mod,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]
  rw [Nat.shiftRight_eq_div_pow]
  have := radius_range i
  omega

theorem sound {x : ℕ} (p : Data) (hx : x < 2^56) (s : stamp p.1 = p.2)
    (cert : plan x (complete p)) : Row x := by
  have u : Valid (complete p) := scatter_valid _ _ (s ▸ stamp_valid p.1)
  intro j
  have wa (k : ℕ) : h (set (digit (slab (complete p) k 480070) j.val)) ≤
      (offset (slab (complete p) k 480070) j.val : ℤ) := by
    rw [offset,slab_at _ _ _ j.isLt]; exact u _
  have c := compare (fits_offer _ _ _ _) (fits_offer _ _ _ _) (by decide : 14029≤65535)
    cert j.isLt
  have y := offer_price 480070 (stripe 480070 x &&& seed) _ _ j.isLt (wa 0)
  have z := offer_price 480070 ((stripe 480070 x ||| seed) ^^^ stripe 480070 full)
    _ _ j.isLt (wa 480070)
  rw [Order.band,at_stripe j.isLt hx,and_set,(lookup j).1] at y
  rw [bxor,dor,at_stripe j.isLt hx,at_stripe j.isLt (by decide : full < 2^56),
      show (x ||| digit seed j.val) ^^^ full = reverse (x ||| digit seed j.val) from rfl,
      reverse_set,or_set,(lookup j).1,Test.symm] at z
  have := (lookup j).2
  omega

end FP.Five.Verify.All
