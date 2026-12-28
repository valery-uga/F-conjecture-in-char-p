import FiveVerifyMux
namespace FP.Five.Verify
open FP.Five.Order Test

def source := rows.1 ||| (rows.2 <<< (56*24))
def bases := stripe 24 (14029*2^40) ||| (stripe (480070-24) (15086*2^40) <<< (56*24))
def seed := source + bases

theorem dor (x y i : ℕ) : digit (x ||| y) i = digit x i ||| digit y i := by
  rw [digit,Nat.shiftRight_eq_div_pow,Nat.or_div_two_pow,Nat.or_mod_two_pow]
  simp only [digit,Nat.shiftRight_eq_div_pow]

theorem high {x n i : ℕ} (h : x >>> (56*n) = 0) (e : n ≤ i) : digit x i = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [Nat.add_comm,← dright,h]; simp [digit]

theorem source_at (i : I) : digit source i.val = lane i := by
  rw [source,dor,dleft]
  by_cases e : i.val < 24
  · simp only [if_neg (not_le.mpr e),Nat.or_zero]
    simp [digit,lane,e]
  · rw [if_pos (not_lt.mp e),high (n:=24) (by decide +kernel) (not_lt.mp e),Nat.zero_or]
    simp [digit,lane,e]

def base (i : I) : ℕ := if i.val < 24 then 14029 else 15086

theorem base_at (i : I) : digit bases i.val = base i * 2^40 := by
  rw [bases,dor,dleft,base]
  by_cases e : i.val < 24
  · rw [if_neg (not_le.mpr e),if_pos e,Nat.or_zero,at_stripe e (by decide)]
  · rw [if_pos (not_lt.mp e),if_neg e,high (n:=24) (by decide +kernel) (not_lt.mp e),
      Nat.zero_or,at_stripe (by have := i.isLt; omega) (by decide)]

theorem rad_at (i : I) : radius i = (base i : ℤ) + ((lane i / 2^40 : ℕ) : ℤ) := by
  unfold radius base
  rw [Nat.shiftRight_eq_div_pow]

theorem seed_at (i : I) : digit seed i.val = rep i + (radius i).toNat * 2^40 := by
  rw [seed,Order.add (n:=480070) _ i.isLt,source_at,base_at,rep,rad_at]
  · omega
  intro j hj
  let k : I := ⟨j,hj⟩
  change digit source k.val + digit bases k.val < _
  rw [source_at,base_at]
  have h := (radius_range k).2
  rw [rad_at] at h
  omega

theorem seed_valid : Valid seed := by
  intro i
  by_cases hi : i < 480070
  · let k : I := ⟨i,hi⟩
    have e : digit seed i % 2^40 = rep k := by
      have := seed_at k
      have t : rep k < 2^40 := Nat.mod_lt _ (by decide)
      change digit seed k.val % 2^40 = _
      omega
    have f : set (digit seed i) = set (rep k) := by
      rw [← e]
      ext v
      change (digit seed i).testBit v.val = true ↔ (digit seed i % 2^40).testBit v.val = true
      rw [Nat.testBit_mod_two_pow,decide_eq_true v.isLt,Bool.true_and]
    rw [f]
    refine (rep_le _).trans ?_
    change radius k ≤ ((digit seed k.val >>> 40 : ℕ) : ℤ)
    rw [seed_at,Nat.shiftRight_eq_div_pow]; omega
  · have e := high (x:=seed) (n:=480070) (by decide +kernel) (not_lt.mp hi)
    rw [e,zero]; omega

end FP.Five.Verify
