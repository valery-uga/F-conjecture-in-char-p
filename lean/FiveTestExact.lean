import FiveTestDistance
import FiveTestBounds

/-! Exact kernel checks for the two crossing cases of the first family.
The two signed orbits of each diagonal require just four packed scans. -/
namespace FP.Five.Test
open Centers
set_option maxHeartbeats 4000000

def Floor (x : Set V) := ∀ i : I, ∀ g : G, ∀ b : Bool,
    28058 ≤ radius i + dist x (orient b (orbit i g))

theorem double {x u v : ℕ} (hu : u < 2^40) (hv : v < 2^40)
    (f : ∀ g : G,
      (∀ j : V, x.testBit (act g j).val = u.testBit j.val) ∨
      (∀ j : V, x.testBit (act g j).val = v.testBit j.val))
    (a : lowerCheck u 28058) (b : lowerCheck (reverse u) 28058)
    (c : lowerCheck v 28058) (d : lowerCheck (reverse v) 28058) : Floor (set x) := by
  have e (s : ℕ) (hs : s < 2^40)
      (p : lowerCheck s 28058) (q : lowerCheck (reverse s) 28058) :
      LowerBound (set s) 28058 ∧ LowerBound (set s)ᶜ 28058 := by
    have t : reverse s < 2^40 := Nat.xor_lt_two_pow hs (by decide)
    rw [← reverse_set]
    exact ⟨lowered (by omega) (by decide) p,lowered (by omega) (by decide) q⟩
  apply orbit_lower
  intro g
  rcases orbit_test f g with h|h
  · rw [h]; exact e _ hu a b
  · rw [h]; exact e _ hv c d

theorem floor₁ : Floor (set 590826964095) := by
  apply double (u:=590826964095) (v:=625186701951) <;> decide +kernel

theorem floor₂ : Floor (set 508684664192) := by
  apply double (u:=508684664192) (v:=474324925312) <;> decide +kernel

def Short (x y : Set V) : Prop :=
  h (x ∩ y) + h (x ∪ y) ≤ 28058 ∧
  h (x \ y) + h (y \ x) ≤ 28058 ∧
  flags h x y ≤ 28058 + h (diff x y)

theorem diagonal_lower {x : ℕ} (a : Floor (set x))
    (b : rawWeight x = 28106) : 28058 ≤ h (set x) := by
  obtain ⟨⟨_|⟨i,g⟩,e⟩,he⟩ := cost.attain (set x)
  · change h (set x) = 0 + dist (set x) (orient e ∅) at he
    rw [he,dist_empty,zero_add]
    have t := wt_compl (set x)
    rw [← raw_eq] at b
    cases e <;> simp only [orient,Bool.false_eq_true,if_true,if_false] <;> omega
  · change h (set x) = radius i + dist (set x) (orient e (orbit i g)) at he
    rw [he]
    exact a i g e

theorem four_prices (x y : ℕ) (i j k l : Index)
    (m : rawPrice (x &&& y) i + rawPrice (x ||| y) j ≤ 28058)
    (n : rawPrice (x &&& reverse y) k + rawPrice (y &&& reverse x) l ≤ 28058)
    (d : 28058 ≤ h (set (x ^^^ y))) : Short (set x) (set y) := by
  rw [raw_price,raw_price,and_set,or_set] at m
  rw [raw_price,raw_price,minus_set,minus_set] at n
  rw [xor_set] at d
  have t := (add_le_add (upper _ i) (upper _ j)).trans m
  have u := (add_le_add (upper _ k) (upper _ l)).trans n
  exact ⟨t,u,by unfold flags; omega⟩

theorem crossing₁ : Short (set 153388102923) (set 730793292148) := by
  apply four_prices _ _ (none,false) (some (27,4),true) (some (4,0),false) (some (4,10),false)
  · decide +kernel
  · decide +kernel
  · exact diagonal_lower floor₁ (by decide +kernel)

theorem crossing₂ : Short (set 153388102923) (set 368718334091) := by
  apply four_prices _ _ (none,false) (some (25,4),true) (some (1,0),false) (some (1,16),false)
  · decide +kernel
  · decide +kernel
  · exact diagonal_lower floor₂ (by decide +kernel)

end FP.Five.Test
