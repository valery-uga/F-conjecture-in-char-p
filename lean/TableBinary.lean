import TableRanks
import Mathlib.Data.Nat.ModEq

/-! The binary packing in §8.4. Positions run from zero, and the least
set bit is the element of least index in the given mask. -/
namespace FP.Table.Binary
open Uniform Ties Finset

variable {α : Type} [Fintype α]
def value (idx : α → ℕ) (X : Mask α) (x : α) := if X x then 2^(idx x) else 0
def code (idx : α → ℕ) (X : Mask α) := ∑ x, value idx X x

omit [Fintype α] in
theorem congruent (U : Finset α) (f g : α → ℕ) (n : ℕ)
    (h : ∀ x ∈ U, f x ≡ g x [MOD n]) : (∑ x ∈ U, f x) ≡ (∑ x ∈ U, g x) [MOD n] := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a U ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih (fun x hx => h x (mem_insert_of_mem hx)))

theorem unique {idx : α → ℕ} (hi : Function.Injective idx) : Function.Injective (code idx) := by
  classical
  intro X Y he
  have step (n : ℕ) : ∀ x, idx x < n → X x = Y x := by
    induction n with
    | zero => intros;omega
    | succ n ih =>
      intro x hx
      by_cases hl : idx x < n
      · exact ih _ hl
      have hn : idx x = n := by omega
      let U := univ.erase x
      have hm : (∑ y ∈ U, value idx X y) ≡ (∑ y ∈ U, value idx Y y) [MOD 2^(n+1)] := by
        apply congruent
        intro y hy
        have hne : idx y ≠ idx x := hi.ne (mem_erase.mp hy).1
        by_cases h : idx y < n
        · rw [value,value,ih _ h]
        have dz (Z : Mask α) : value idx Z y ≡ 0 [MOD 2^(n+1)] := by
          rw [Nat.modEq_zero_iff_dvd,value]
          split
          · exact pow_dvd_pow _ (by omega)
          · exact dvd_zero _
        exact (dz X).trans (dz Y).symm
      have hall : (value idx X x + ∑ y ∈ U, value idx X y) ≡
          (value idx Y x + ∑ y ∈ U, value idx Y y) [MOD 2^(n+1)] := by
        unfold U
        rw [add_sum_erase _ _ (mem_univ _),add_sum_erase _ _ (mem_univ _)]
        exact congrArg (fun r => r % 2^(n+1)) he
      have bound (Z : Mask α) : value idx Z x < 2^(n+1) := by
        rw [value,hn,pow_succ]
        have ht : 0 < 2^n := pow_pos (by decide) n
        split <;> omega
      have hval := (hm.add_right_cancel hall).eq_of_lt_of_lt (bound X) (bound Y)
      unfold value at hval
      cases h₁ : X x <;> cases h₂ : Y x <;> simp [h₁,h₂] at hval ⊢
      exact (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hval.symm
  exact funext (fun x => step (idx x+1) x (Nat.lt_succ_self _))

theorem disjoint (idx : α → ℕ) (X Y : Mask α) (ha : Apart X Y) :
    code idx (join X Y) = code idx X + code idx Y := by
  rw [code,code,code,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have h := ha x
  simp only [value,join]
  by_cases hx : X x <;> by_cases hy : Y x <;> simp [hx,hy] at h ⊢

theorem exists_low (idx : α → ℕ) (X : Mask α) (hx : Live X) :
    ∃ x, X x ∧ ∀ y, X y → idx x ≤ idx y := by
  let S := univ.filter (fun x => X x)
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy,hm⟩ := exists_min_image S idx ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  exact ⟨y,(mem_filter.mp hy).2,fun z hz => hm z (mem_filter.mpr ⟨mem_univ _,hz⟩)⟩

noncomputable def packing (base : α) (idx : α → ℕ) (hi : Function.Injective idx) : Packing α := by
  classical
  exact {
    code := code idx
    low := fun X => if hx : Live X then (exists_low idx X hx).choose else base
    inside := by intro X hx;rw [dif_pos hx];exact (exists_low idx X hx).choose_spec.1
    unique := unique hi
    disjoint := disjoint idx }

theorem singleton [DecidableEq α] (idx : α → ℕ) (x : α) :
    code idx (mask {x}) = 2^(idx x) := by
  rw [code,sum_eq_single x]
  · simp [value,mask]
  · intro y _ hy
    simp [value,mask,hy]
  · simp

end FP.Table.Binary
