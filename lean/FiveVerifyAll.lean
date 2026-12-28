import FiveVerifyRow0
import FiveVerifyRow1
import FiveVerifyRow2
import FiveVerifyRow3
import FiveVerifyRow4
import FiveVerifyRow5
import FiveVerifyRow6
import FiveVerifyRow7
import FiveVerifyRectangle

/-! The four masks of the first orbit, with both orientations, suffice
for the entire first row. This avoids repeating all 24 group elements
in each of 480070 columns. -/
namespace FP.Five.Verify.All
open FP.Five.Test FP.Five.Verify.Batch

theorem variants (g : G) (b : Bool) : Row (flip b (word 0 g)) := by
  rcases first_case g with e|e|e|e <;> rw [e] <;> cases b
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7

theorem normalized (j : I) (q : G) (b : Bool) :
    h (set (rep 0) ∩ set (flip b (word j q))) +
    h (set (rep 0) ∪ set (flip b (word j q))) ≤ radius 0 + radius j := by
  have t := variants (inv q) b j
  rw [flip_set,word_set] at t
  rw [flip_set,word_set,first_row.2,← pull_pair (inv q),pull_orient,
    show pull (inv q) (orbit j q) = set (rep j) from pull_inv q _]
  cases b
  · exact t
  · have a (x y : Set V) :
        h (x ∩ yᶜ) + h (x ∪ yᶜ) = h (xᶜ ∩ y) + h (xᶜ ∪ y) := by
      rw [show x ∩ yᶜ = (xᶜ ∪ y)ᶜ by ext; simp,
          show x ∪ yᶜ = (xᶜ ∩ y)ᶜ by ext; simp; tauto,Test.symm,Test.symm,add_comm]
    exact (a _ _).trans_le t

theorem first (j : I) (q : G) (e : Bool) : Pair 0 j q e := by
  simp only [Pair,raw_price,and_set,or_set]
  exact bound_pair (normalized j q e)

theorem combined (i j : I) (h : i ≤ j) (range : i.val = 0 ∨ i.val < 72 ∧ j.val < 216)
    (q : G) (e : Bool) : Pair i j q e := by
  rcases range with hi|⟨hi,hj⟩
  · have t : i = 0 := Fin.ext hi
    rw [t]
    exact first j q e
  · exact Batch.early i j h hi hj q e

end FP.Five.Verify.All
