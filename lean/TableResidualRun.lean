import TableResidualCover
import TableSquaresCode
/-! Checking the instructions of one binary subdivision tree.
Instructions are 24-bit words. The low 3 bits specify an action,
the next five a coordinate and the remaining bits the second child. -/
namespace FP.Table.Residual.Tree
open Uniform Ties Loop.Global FP.Table.Prime FP.Table.Count Sq
variable {p : ℕ} [Fact p.Prime]
local notation "V" => Blocks.Label (ZMod p)
local notation "n" => 2*(p+1)
local notation "C" => Packing.code (bits p)

theorem above (Y : Mask V) {i : ℕ} (hi : n ≤ i) : (C Y).testBit i = false :=
  Nat.testBit_lt_two_pow ((code_lt Y).trans_le (Nat.pow_le_pow_right (by decide) hi))

def erase (x y : ℕ) := x ^^^ (x &&& y)

theorem code_join (X Y : Mask V) : C (join X Y) = C X ||| C Y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < n
  · obtain ⟨x,rfl⟩ := pos_onto (p:=p) i hi
    simp only [code_bit,join]
  · simp only [above _ (le_of_not_gt hi),Bool.or_false]

theorem code_minus (X Y : Mask V) : C (minus X Y) = erase (C X) (C Y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [erase,Nat.testBit_xor,Nat.testBit_and]
  by_cases hi : i < n
  · obtain ⟨x,rfl⟩ := pos_onto (p:=p) i hi
    simp only [code_bit,minus]
    cases X x <;> cases Y x <;> rfl
  · simp [above _ (le_of_not_gt hi)]

theorem code_empty : C (fun _ => false) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · obtain ⟨x,rfl⟩ := pos_onto (p:=p) i hi
    simp only [code_bit,Nat.zero_testBit]
  · simp [above _ (le_of_not_gt hi)]

theorem code_single (a : V) : C (mask {a}) = 2^pos a := Binary.singleton _ _

def score (f : ℕ → ℤ) (b y : ℕ) := f b + f y - f (b ||| y)

def test (f : ℕ → ℤ) (width b tape : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | depth+1, pc, l, r, e =>
    let u := (tape >>> (24*pc)) % (2^24)
    let op := u%8
    let k := 2^((u/8%32)%width)
    if op = 0 then decide (score f b l ≤ 0) else
    if op = 1 then decide (score f b r ≤ 0) else
    if op = 2 then decide (score f b l + score f b r ≤ score f b e) else
    if op = 3 then (l == r) &&
      test f width b tape depth (pc+1) (erase l k) r e else
    if op = 4 then
      test f width b tape depth (pc+1) (erase l k) r e &&
      test f width b tape depth (u/256) l (erase r k) (e ||| k)
    else
      test f width b tape depth (pc+1) (erase r k) l e &&
      test f width b tape depth (u/256) r (erase l k) (e ||| k)

variable {f : ℕ → ℤ} {h : Mask (Blocks.Label (ZMod p)) → ℤ}
variable (hf : ∀ X : Mask (Blocks.Label (ZMod p)), f ((bits p).code X) = h X)
include hf in
theorem score_eq (B Y : Mask V) : score f (C B) (C Y) = G h B Y := by
  rw [score,←code_join,hf,hf,hf]
  rfl

include hf in
theorem sound (sq : ∀ X, Squares h X) (B : Mask V)
    (tape depth : ℕ) (L R E : Mask V) (hl : Apart B L) (hr : Apart B R) (pc : ℕ)
    (ok : test f n (C B) tape depth pc (C L) (C R) (C E)) :
    Cover h B L R E := by
  induction depth generalizing pc L R E with
  | zero => contradiction
  | succ depth ih =>
    let u := (tape >>> (24*pc)) % (2^24)
    let a := atIndex p ((u/8%32)%n)
    have hk : C (mask {a}) = 2^((u/8%32)%n) :=
      (code_single a).trans (congrArg (2^·) (pos_atIndex (Nat.mod_lt _ (by omega))))
    dsimp only [u] at hk
    rw [test] at ok
    simp only [score_eq hf,←hk] at ok
    split_ifs at ok
    · exact left sq hl (of_decide_eq_true ok)
    · exact cover_swap (left sq hr (of_decide_eq_true ok))
    · exact upper sq hl hr (of_decide_eq_true ok)
    · obtain ⟨he,ok⟩ := Bool.and_eq_true _ _ |>.mp ok
      obtain rfl := (bits p).unique (beq_iff_eq.mp he)
      apply shared a
      apply ih _ _ _ (crop hl _) hr (pc+1)
      rwa [code_minus]
    · obtain ⟨x,y⟩ := Bool.and_eq_true _ _ |>.mp ok
      apply branch a
      · apply ih _ _ _ (crop hl _) hr (pc+1)
        rwa [code_minus]
      · apply ih _ _ _ hl (crop hr _) (u/256)
        rwa [code_minus,code_join]
    · obtain ⟨x,y⟩ := Bool.and_eq_true _ _ |>.mp ok
      apply cover_swap
      apply branch a
      · apply ih _ _ _ (crop hr _) hl (pc+1)
        rwa [code_minus]
      · apply ih _ _ _ hr (crop hl _) (u/256)
        rwa [code_minus,code_join]

#print axioms sound
end FP.Table.Residual.Tree
