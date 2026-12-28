import TableCountGroup

/-! Bitwise comparison of all representatives at once. -/
namespace FP.Table.Count
open Uniform Ties Moves FP.Table.Prime Finset

def number (x : ℕ → ℕ) (i n : ℕ) : ℕ :=
  ∑ k ∈ range n, if (x k).testBit i then 2^k else 0

theorem low (x : ℕ → ℕ) (i n : ℕ) : number x i n < 2^n := by
  induction n with
  | zero => simp [number]
  | succ n ih =>
    unfold number at *
    rw [sum_range_succ,pow_succ]
    split <;> omega

theorem greater (x y : ℕ → ℕ) (i n : ℕ) :
    (gt x y n).testBit i = true ↔ number y i n < number x i n := by
  induction n with
  | zero => simp [gt,number]
  | succ n ih =>
    have hx := low x i n
    have hy := low y i n
    unfold number at *
    rw [gt,gtBit,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_xor,
      Nat.testBit_and,Nat.testBit_xor,sum_range_succ,sum_range_succ]
    cases a : (x n).testBit i <;> cases b : (y n).testBit i <;>
      simp [ih] <;> omega

namespace Data
variable (d : Data)

def value (i : ℕ) := number d.plane i d.n

theorem sorted (hs : d.strict = true) : StrictMono (fun i : Fin d.rows => d.value i) := by
  have step (i : ℕ) (hi : i+1 < d.rows) : d.value i < d.value (i+1) := by
    have hh := congrArg (fun r : ℕ => r.testBit i) (beq_iff_eq.mp hs)
    rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true (show i < d.rows-1 by omega),
      Bool.and_true,greater] at hh
    simp only [value,number,Nat.testBit_shiftRight,Nat.add_comm 1] at hh ⊢
    exact hh
  intro i j h
  change i.val < j.val at h
  have up (m : ℕ) (hm : i.val < m) (hl : m < d.rows) : d.value i < d.value m := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases he : i.val = m
      · subst m;exact step _ hl
      exact lt_trans (ih (by omega) (by omega)) (step m hl)
  exact up j h j.isLt

variable {d}
variable {p : ℕ} [Fact p.Prime]
local notation "V" => Blocks.Label (ZMod p)
def rep (d : Data) (i : Fin d.rows) : Mask V := fun x => (d.plane (pos x)).testBit i

variable (v : d.Verified p)
include v
theorem code_eq (X : Mask V) (f : ℕ → ℕ) (i : ℕ) (h : ∀ x, X x = (f (pos x)).testBit i) :
    (bits p).code X = number f i d.n := by
  change (∑ x : V, Binary.value pos X x) = _
  apply sum_bij (fun x _ => pos x)
  · intro x _
    rw [mem_range,v.len]
    exact pos_lt _
  · exact fun _ _ _ _ he => pos_inj he
  · intro j hj
    rw [mem_range,v.len] at hj
    obtain ⟨x,rfl⟩ := pos_onto j (p := p) hj
    exact ⟨x,mem_univ _,rfl⟩
  · intro x _
    rw [Binary.value,h]

theorem rep_code (i : Fin d.rows) : (bits p).code (rep d i) = d.value i :=
  code_eq v _ d.plane i (fun _ => rfl)

theorem unmoved (j : Fin d.num) (i : Fin d.rows) :
    (bits p).code (move (perm v j).symm (rep d i)) = number (d.image j) i d.n := by
  refine code_eq v _ _ _ (fun x => ?_)
  rw [image,name v j]
  rfl

theorem unmoved_neg (j : Fin d.num) (i : Fin d.rows) :
    (bits p).code (opposite (move (perm v j).symm (rep d i))) = number (d.negImage j) i d.n := by
  refine code_eq v _ _ _ (fun x => ?_)
  rw [negImage,image,name v j,Nat.testBit_xor,full,Nat.testBit_two_pow_sub_one,decide_eq_true i.isLt]
  simp [opposite,move,rep]

omit v [Fact p.Prime] in
theorem inverse_word {α : Type} [Fintype α] {G : Perm α → Prop} {σ : Perm α}
    (hw : Word G σ) : Word G σ.symm := by
  have iter (n : ℕ) : Word G ((σ : Equiv.Perm α)^n) := by
    induction n with
    | zero => rw [pow_zero];exact .empty
    | succ n ih => rw [pow_succ];exact hw.trans ih
  have t : (σ : Equiv.Perm α)^(orderOf (σ : Equiv.Perm α)-1) = (σ : Equiv.Perm α)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_succ,Nat.sub_add_cancel (orderOf_pos _),pow_orderOf_eq_one]
  change Word G ((σ : Equiv.Perm α)⁻¹)
  rw [←t];exact iter _

theorem minimal (i : Fin d.rows) : Leader (bits p) Gen (rep d i) := by
  intro σ hσ
  obtain ⟨j,hj⟩ := full_group v (inverse_word hσ)
  have h := (pass v j.isLt).2
  simp only [least,Bool.and_eq_true,beq_iff_eq] at h
  have he : σ = (perm v j).symm := by rw [hj,Equiv.symm_symm]
  rw [he,rep_code v,unmoved v,unmoved_neg v]
  constructor
  · apply le_of_not_gt
    intro lt
    have bad := (greater d.plane (d.image j) i d.n).mpr lt
    rw [h.1] at bad
    simp at bad
  · apply le_of_not_gt
    intro lt
    have bad := (greater d.plane (d.negImage j) i d.n).mpr lt
    rw [h.2] at bad
    simp at bad

end Data
end FP.Table.Count
