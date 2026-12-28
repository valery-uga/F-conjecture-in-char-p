import compiled.FivePairBound

/-! The implication from a pure Lean Boolean computation to the full
ordered pair condition, including every orbit image and both signs. -/
namespace FP.Five.Compiled
open Test

set_option maxHeartbeats 3000000

theorem rep_lt (i : I) : rep i < 2^40 := Nat.mod_lt _ (by decide)
theorem floor_eq (p : Band) : data.low.getD p.val 0 = (lo p).toNat := by
  simp only [data,Sweep.at_array _ _ _ p.isLt]
theorem key_eq (x : ℕ) : data.key x = key x := rfl
theorem group_eq (i : I) : (charge data i.val-1)/1081-12 = (band i).val := by
  have := charge_eq i
  have := band_eq i
  have := lower i
  omega

theorem keys_mem (t m : ℕ) (ht : t < 14) (hm : m < 4096)
    (h : bits12 m ≤ (t : ℤ)) : m ∈ data.keys.getD t #[] := by
  simp only [data,Sweep.at_array _ _ _ ht]
  simp [hm,h]

theorem not_subset_word (x y : ℕ) (h : 1081 ≤ wt (set x \ set y)) :
    x &&& y ≠ x := by
  intro e
  have m := congrArg set e
  rw [and_set] at m
  have s : set x ⊆ set y := by
    intro v hv
    exact (show v ∈ set x ∩ set y from m.symm ▸ hv).2
  rw [Set.sdiff_eq_empty.mpr s] at h
  simp [wt,Centers.weight] at h

theorem not_nested_pair (x y : ℕ) (a b : ℤ)
    (h : HardPair (set x) (set y) a b) : ¬ ((x &&& y) = x ∨ (x &&& y) = y) := by
  rintro (e|e)
  · exact not_subset_word _ _ h.2.2.2.2.2.1 e
  · rw [Nat.and_comm] at e
    exact not_subset_word _ _ h.2.2.2.2.2.2.1 e

def Pass (i j : I) (q : G) (b : Bool) : Prop :=
  let x := rep i
  let y := flip b (word j q)
  ∃ k l, rawPrice (x &&& y) k + rawPrice (x ||| y) l ≤ radius i + radius j

theorem accept_sound (book : Hints) (i j : I) (ij : i ≤ j) (q : G) (b : Bool)
    (d : UInt64) (admit : radius i + radius j + 1081*d.toNat < 56212)
    (hard : HardPair (set (rep i)) (set (flip b (word j q))) (radius i) (radius j))
    (test : accept data book i.val (rep i) (charge data i.val) b
      (Sweep.packCell j.val (word j q)) d = true) : Pass i j q b := by
  have order : ¬j.val < i.val := not_lt.mpr ij
  have charge_i := charge_eq i
  have charge_j := charge_eq j
  have t : ¬ 56212 ≤ charge data i.val + charge data j.val + 1081*d.toNat := by omega
  have unpack : Sweep.packCell j.val (word j q) % 1099511627776 = word j q :=
    (Sweep.unpack_cell j q).2
  have nested := not_nested_pair _ _ _ _ hard
  simp only [accept,(Sweep.unpack_cell j q).1,order,if_false,t,unpack,turn_eq,nested,
    decide_eq_true_eq] at test
  have h₁ := rep_lt i
  have h₂ := flip_lt b (Sweep.word_lt j q)
  obtain ⟨k,kp⟩ := best_exists book (rep i &&& flip b (word j q))
    (lt_of_le_of_lt Nat.and_le_left h₁)
  obtain ⟨l,lp⟩ := best_exists book _ (Nat.or_lt_two_pow h₁ h₂)
  exact ⟨k,l,by omega⟩

end FP.Five.Compiled
