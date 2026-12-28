import ThreeTestLookup

/-!
Semantics of a batch of residual pair inequalities. The masks are supplied
in two arrays of 27 bit planes. All seven heights must come from checked
orbits. The comparison includes the stated bound 137 exactly.
-/
namespace FP.Three.PairCheck
open Descent Rank.Cubic Finset Net
open scoped symmDiff

def combine (x y : Wires) (f : ℕ → ℕ → ℕ) : Wires :=
  (List.range 27).map fun i => f (Net.get x i) (Net.get y i)

theorem pic_combine (x y : Wires) (f : ℕ → ℕ → ℕ) (i : ℕ) (a : F) :
    encode a ∈ picture (combine x y f) i ↔
      (f (Net.get x (encode a).val) (Net.get y (encode a).val)).testBit i := by
  rw [pic_encode, combine, Net.get, List.getElem?_eq_getElem (by simp [encsmall]),
      Option.getD_some, List.getElem_map, List.getElem_range]

theorem pic_diff (x y : Wires) (i : ℕ) :
    picture (combine x y fun a b => a ^^^ b) i = picture x i ∆ picture y i := by
  ext t
  rcases cases_label t with rfl|⟨a,rfl⟩
  · simp [mem_symmDiff]
  · rw [pic_combine]
    simp only [mem_symmDiff,pic_encode,Nat.testBit_xor]
    cases (Net.get x (encode a).val).testBit i <;> cases (Net.get y (encode a).val).testBit i <;> simp

theorem pic_both (x y : Wires) (i : ℕ) :
    picture (combine x y fun a b => a &&& b) i = picture x i ∩ picture y i := by
  ext t
  rcases cases_label t with rfl|⟨a,rfl⟩
  · simp
  · rw [pic_combine]
    simp [Nat.testBit_and,pic_encode]

theorem pic_left (x y : Wires) (i : ℕ) :
    picture (combine x y fun a b => a ^^^ (a &&& b)) i = picture x i \ picture y i := by
  ext t
  rcases cases_label t with rfl|⟨a,rfl⟩
  · simp
  · rw [pic_combine]
    simp only [mem_sdiff,pic_encode,Nat.testBit_xor,Nat.testBit_and]
    cases (Net.get x (encode a).val).testBit i <;> cases (Net.get y (encode a).val).testBit i <;> simp

theorem pic_right (x y : Wires) (i : ℕ) :
    picture (combine x y fun a b => b ^^^ (a &&& b)) i = picture y i \ picture x i := by
  ext t
  rcases cases_label t with rfl|⟨a,rfl⟩
  · simp
  · rw [pic_combine]
    simp only [mem_sdiff,pic_encode,Nat.testBit_xor,Nat.testBit_and]
    cases (Net.get x (encode a).val).testBit i <;> cases (Net.get y (encode a).val).testBit i <;> simp

theorem pic_union (x y : Wires) (i : ℕ) :
    picture (combine x y fun a b => a ||| b) i = picture x i ∪ picture y i := by
  ext t
  rcases cases_label t with rfl|⟨a,rfl⟩
  · simp
  · rw [pic_combine]
    simp [Nat.testBit_or,pic_encode]

def flags (c : ℕ → Wires) := add (add (c 3) (c 4) 0) (add (c 5) (c 6) 0) 0
def sides (c : ℕ → Wires) (p : ℕ) :=
  add (add (c 0) (c 1) 0) (add (c 2) [p,0,0,Net.valid,0,0,0,Net.valid] 0) 0

theorem flags_eq (c : ℕ → Wires) (i : ℕ) : bitsAt i (flags c) =
    bitsAt i (c 3) + bitsAt i (c 4) + bitsAt i (c 5) + bitsAt i (c 6) := by
  simp only [flags,add_eq,Nat.zero_testBit, if_neg Bool.false_ne_true]
  omega

theorem sides_eq (c : ℕ → Wires) (p i : ℕ) (hi : i < 64200) : bitsAt i (sides c p) =
    bitsAt i (c 0) + bitsAt i (c 1) + bitsAt i (c 2) + 136 +
    (if p.testBit i then 1 else 0) := by
  have v : Net.valid.testBit i := by
    rw [Net.valid,Nat.testBit_two_pow_sub_one,decide_eq_true hi]
  simp only [sides,add_eq,bitsAt,bit0,v,Nat.zero_testBit,
    if_neg Bool.false_ne_true,if_true]
  omega

def violations (c : ℕ → Wires) (p n : ℕ) := cmp (flags c) (sides c p) 0 &&& (2^n-1)

theorem test_violations (c : ℕ → Wires) (p n i : ℕ) :
    (violations c p n).testBit i ↔ bitsAt i (sides c p) < bitsAt i (flags c) ∧ i < n := by
  rw [violations,Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  simp [cmp_eq]

end FP.Three.PairCheck

