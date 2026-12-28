import FiveRead
import Mathlib.Data.Finset.Basic
namespace FP.Five

abbrev V := Fin 40
abbrev G := Fin 24
abbrev I := Fin 480070
abbrev L := Fin 52
def rows : ℕ × ℕ := fiveRows
def lane (i : I) :=
  (if i.val < 24 then rows.1 >>> (56*i.val) else rows.2 >>> (56*(i.val-24))) % 2^56
def rep (i : I) := lane i % 2^40
def radius (i : I) : ℤ := (if i.val < 24 then 14029 else 15086) + ((lane i >>> 40 : ℕ) : ℤ)

theorem lower (i : I) : 14029 ≤ radius i := by
  unfold radius
  split <;> omega

theorem later (i : I) (h : 24 ≤ i.val) : 15086 ≤ radius i := by
  unfold radius
  split <;> omega

theorem first_row : rep 0 = 153388102923 ∧ radius 0 = 14029 := by decide +kernel
theorem final_row : rep 480069 = 14679591660 ∧ radius 480069 = 28098 := by decide +kernel

end FP.Five
