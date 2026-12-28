import compiled.FivePairData
import compiled.FivePop
import compiled.FiveBucket

/-! Interpretation of every price and distance computed by FivePairFast.
No requirement is imposed on the proposed witness indices. -/
namespace FP.Five.Compiled

set_option maxHeartbeats 3000000

theorem repr_eq (i : I) : repr40 data i.val = rep i := by
  simpa only [repr40,data,Sweep.base,Sweep.centre,Sweep.mask40] using Sweep.base_eq i
theorem charge_eq (i : I) : (charge data i.val : ℤ) = radius i := by
  simpa only [charge,data,Sweep.rad,Sweep.centre] using Sweep.rad_eq i
theorem perm_eq (i : I) (q : G) :
    applyPerm data (repr40 data i.val) q = word i q := by
  simpa only [applyPerm,slice,repr40,data,Sweep.image,Sweep.byte,Sweep.base,Sweep.centre,Sweep.mask40] using Sweep.image_eq i q

theorem turn_eq (b : Bool) (x : ℕ) : turn b x = flip b x := rfl
theorem flip_lt (b : Bool) {x : ℕ} (h : x < 2^40) : flip b x < 2^40 := by
  cases b
  · exact h
  · exact Nat.xor_lt_two_pow h (by decide : full < 2^40)

theorem mask_lt (k : Index) : mask k < 2^40 := by
  rcases k with ⟨_|⟨i,q⟩,b⟩
  · exact flip_lt b (by decide : 0 < 2^40)
  · exact flip_lt b (Sweep.word_lt i q)

theorem ask_eq (x : ℕ) (hx : x < 2^40) (k : Index) :
    (ask data x k : ℤ) = rawPrice x k := by
  have hw := pop_eq (x ^^^ mask k) (Nat.xor_lt_two_pow hx (mask_lt k))
  rw [rawPrice,weight_eq,←hw]
  rcases k with ⟨_|⟨i,q⟩,b⟩ <;>
    simp only [ask,mask,turn_eq,perm_eq,rad,Nat.cast_add,Nat.cast_zero,Nat.cast_mul,
      Nat.cast_ofNat,charge_eq]

theorem best_exists (book : Hints) (x : ℕ) (hx : x < 2^40) :
    ∃ k, (best data book x : ℤ) = rawPrice x k := by
  unfold best
  rcases min_choice (min (ask data x (none,false)) (ask data x (none,true))) (ask data x (guess book x)) with l|l
  · rw [l]
    rcases min_choice (ask data x (none,false)) (ask data x (none,true)) with t|t
    · rw [t]; exact ⟨_,ask_eq x hx (none,false)⟩
    · rw [t]; exact ⟨_,ask_eq x hx (none,true)⟩
  · rw [l]; exact ⟨_,ask_eq x hx (guess book x)⟩

theorem distance_eq (x : ℕ) (hx : x < 2^40) (j : I) (q : G) :
    ((distance (UInt64.ofNat x) (Sweep.packCell j.val (word j q))).toNat : ℤ) =
      units (x ^^^ word j q) := by
  have hw := Sweep.word_lt j q
  have e : Sweep.packCell j.val (word j q) &&& (2^40-1) = word j q := by
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact (Sweep.unpack_cell j q).2
  rw [distance,show (1099511627775 : UInt64) = UInt64.ofNat (2^40-1) by decide,
      ←UInt64.ofNat_and,e,←UInt64.ofNat_xor,pop_eq _ (Nat.xor_lt_two_pow hx hw)]

end FP.Five.Compiled
