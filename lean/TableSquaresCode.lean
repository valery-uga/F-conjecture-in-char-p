import TableSquaresArithmetic
import TableLoopGlobal

/-! The label numbering of §8.4 agrees with every truth-table coordinate. -/
namespace FP.Table.Sq
open Uniform Ties FP.Table.Prime FP.Table.Count Finset

variable {p : ℕ} [Fact p.Prime]
local notation "V" => Blocks.Label (ZMod p)
local notation "w" => 2*(p+1)
local notation "C" => Packing.code (bits p)

noncomputable def atIndex (p : ℕ) [Fact p.Prime] (i : ℕ) : Blocks.Label (ZMod p) :=
  if h : i < 2*(p+1) then (pos_onto (p := p) i h).choose else (none,true)

theorem atIndex_pos (x : V) : atIndex p (pos x) = x := by
  apply pos_inj
  rw [atIndex,dif_pos (pos_lt x)]
  exact (pos_onto (p := p) _ (pos_lt x)).choose_spec

theorem pos_atIndex {i : ℕ} (hi : i < w) : pos (atIndex p i) = i := by
  rw [atIndex,dif_pos hi]
  exact (pos_onto (p := p) _ hi).choose_spec

noncomputable def planeOf (X : Mask V) (i : ℕ) : ℕ := if X (atIndex p i) then 1 else 0

theorem planeAt (X : Mask V) (i : ℕ) : (planeOf X i).testBit 0 = X (atIndex p i) := by
  unfold planeOf
  cases X (atIndex p i) <;> rfl

theorem encode (X : Mask V) : C X = number (planeOf X) 0 (w) := by
  change (∑ x : V, Binary.value pos X x) = _
  apply sum_bij (fun x _ => pos x)
  · exact fun x _ => mem_range.mpr (pos_lt x)
  · exact fun _ _ _ _ he => pos_inj he
  · intro i hi
    exact ⟨atIndex p i,mem_univ _,pos_atIndex (mem_range.mp hi)⟩
  · intro x _
    rw [Binary.value,planeAt,atIndex_pos]

theorem code_lt (X : Mask V) : C X < 2^(w) := by
  rw [encode]
  exact low _ _ _

theorem number_bit (f : ℕ → ℕ) (n k : ℕ) (hk : k < n) :
    (number f 0 n).testBit k = (f k).testBit 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have he : number f 0 (n+1) =
        number f 0 n + if (f n).testBit 0 then 2^n else 0 := sum_range_succ _ _
    have hl := low f 0 n
    by_cases hn : k = n
    · subst k
      rw [he,Nat.testBit_eq_decide_div_mod_eq]
      cases (f n).testBit 0
      · simp [Nat.div_eq_of_lt hl]
      · simp [Nat.add_div_right _ (by positivity : 0 < 2^n),Nat.div_eq_of_lt hl]
    have h : k < n := by omega
    have hm : number f 0 (n+1) % 2^n = number f 0 n := by
      rw [he]
      split <;> simp [Nat.mod_eq_of_lt hl]
    rw [←ih h,←hm,Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and]

theorem code_bit (X : Mask V) (x : V) : (C X).testBit (pos x) = X x := by
  rw [encode,number_bit _ _ _ (pos_lt x),planeAt,atIndex_pos]

def edit (X : Mask V) (x : V) (b : Bool) : Mask V := fun y => if y = x then b else X y

theorem code_edit (X : Mask V) (x : V) (b : Bool) :
    C (edit X x b) + (if X x then 2^(pos x) else 0) =
      C X + (if b then 2^(pos x) else 0) := by
  change (∑ y, Binary.value pos (edit X x b) y) + _ = (∑ y, Binary.value pos X y) + _
  have he : ∑ y ∈ univ.erase x, Binary.value pos (edit X x b) y =
      ∑ y ∈ univ.erase x, Binary.value pos X y := by
    apply sum_congr rfl
    intro y hy
    simp only [Binary.value,edit,if_neg (mem_erase.mp hy).1]
  rw [←add_sum_erase _ _ (mem_univ x),←add_sum_erase univ (Binary.value pos X) (mem_univ x),he]
  simp only [Binary.value,edit,if_true]
  omega

omit [Fact p.Prime] in
theorem erase_eq (X : Mask V) (x : V) : minus X (mask {x}) = edit X x false := by
  funext y
  by_cases h : y = x <;> simp [minus,mask,edit,h]

theorem erase_code (X : Mask V) (x : V) (hx : X x) :
    C (minus X (mask {x})) + 2^(pos x) = C X := by
  rw [erase_eq]
  simpa only [hx,if_true,Bool.false_eq_true,↓reduceIte,add_zero] using code_edit X x false

noncomputable def readHeight (ps : List ℕ) (X : Mask V) : ℤ := readBits (C X) ps

theorem elementary (ps : List ℕ) (a b : V) (hc : Sq.check ps (w) (pos a) (pos b) = 0)
    (X : Mask V) (ha : X a) (hb : X b) (hne : a ≠ b) :
    readHeight ps X + readHeight ps (minus (minus X (mask {a})) (mask {b})) ≤
      readHeight ps (minus X (mask {a})) + readHeight ps (minus X (mask {b})) := by
  have h₁ := erase_code X a ha
  have h₂ := erase_code X b hb
  have hb' : minus X (mask {a}) b := by simp [minus,mask,hb,hne.symm]
  have h₃ := erase_code _ b hb'
  have hp := check_sound ps (w) _ _ hc (pos_lt a) (pos_lt b) (C X) (code_lt X)
    (by rwa [code_bit]) (by rwa [code_bit]) (by omega)
  rw [show C X - (2^pos a + 2^pos b) = C (minus (minus X (mask {a})) (mask {b})) by omega,
    show C X - 2^pos a = C (minus X (mask {a})) by omega,
    show C X - 2^pos b = C (minus X (mask {b})) by omega] at hp
  unfold readHeight
  exact_mod_cast hp

end FP.Table.Sq
