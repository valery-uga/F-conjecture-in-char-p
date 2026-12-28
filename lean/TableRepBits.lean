import TableCountFixed

/-! Simultaneous minimum and population count. Bit i of each word
belongs to row i. Arithmetic never carries into another row. -/
namespace FP.Table.RepHeight
open FP.Table.Count

def align : List ℕ → List ℕ → List (ℕ × ℕ)
  | [], y => y.map fun b => (0,b)
  | a::u, [] => (a,0) :: align u []
  | a::u, b::v => (a,b) :: align u v

theorem reads (i : ℕ) (x y : List ℕ) :
    readBits i ((align x y).map Prod.fst) = readBits i x ∧
    readBits i ((align x y).map Prod.snd) = readBits i y := by
  induction x generalizing y with
  | nil =>
    induction y with
    | nil => exact ⟨rfl,rfl⟩
    | cons b v ih =>
      have h : align [] (b::v) = (0,b)::align [] v := rfl
      rw [h]
      simp [readBits,ih.1,ih.2]
  | cons a u ih =>
    cases y with
    | nil => rw [align]; simp [readBits,(ih []).1,(ih []).2]
    | cons b v => rw [align]; simp [readBits,(ih v).1,(ih v).2]

theorem compared (i : ℕ) (l : List (ℕ × ℕ)) (c : ℕ) :
    (l.foldl (fun k z => gtBit z.1 z.2 k) c).testBit i = true ↔
    readBits i (l.map Prod.snd) < readBits i (l.map Prod.fst) ∨
    (readBits i (l.map Prod.snd) = readBits i (l.map Prod.fst) ∧ c.testBit i) := by
  induction l generalizing c with
  | nil => simp [readBits]
  | cons z l ih =>
    rw [List.foldl_cons,ih]
    simp only [List.map_cons,readBits,gtBit,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor]
    cases z.1.testBit i <;> cases z.2.testBit i <;> cases c.testBit i <;> simp <;> omega

def choose (c : ℕ) (z : ℕ × ℕ) := z.1 ^^^ ((z.1 ^^^ z.2) &&& c)

theorem chosen (i : ℕ) (l : List (ℕ × ℕ)) (c : ℕ) :
    readBits i (l.map (choose c)) =
      if c.testBit i then readBits i (l.map Prod.snd) else readBits i (l.map Prod.fst) := by
  induction l with
  | nil => simp
  | cons z l ih =>
    simp only [List.map_cons,readBits,choose,Nat.testBit_xor,Nat.testBit_and] at *
    rw [ih]
    cases z.1.testBit i <;> cases z.2.testBit i <;> cases c.testBit i <;> simp

def minRows (x y : List ℕ) :=
  let l := align x y
  l.map (choose (l.foldl (fun k z => gtBit z.1 z.2 k) 0))

theorem minRows_eq (i : ℕ) (x y : List ℕ) :
    readBits i (minRows x y) = min (readBits i x) (readBits i y) := by
  unfold minRows
  simp only [chosen,compared,(reads i x y).1,(reads i x y).2,Nat.zero_testBit,
    Bool.false_eq_true,and_false,or_false]
  split <;> omega

def counts {α : Type} (xs : List α) (f : α → ℕ) : List ℕ :=
  xs.foldr (fun a l => addOne (f a) l) []

theorem counts_eq {α : Type} (i : ℕ) (xs : List α) (f : α → ℕ) :
    readBits i (counts xs f) = (xs.map (fun a => ((f a).testBit i).toNat)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [counts,List.foldr_cons,carry]
    unfold counts at ih
    rw [ih,List.map_cons,List.sum_cons,add_comm]
    cases (f a).testBit i <;> rfl

end FP.Table.RepHeight
