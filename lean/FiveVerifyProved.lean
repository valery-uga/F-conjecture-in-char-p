import FiveVerifyAll
import FiveVerifyRow8
import FiveVerifyRow9
import FiveVerifyRow10
import FiveVerifyRow11
import FiveVerifyRow12
import FiveVerifyRow13
import FiveVerifyRow14
import FiveVerifyRow15

/-! Closed pair-test domains for the characteristic-five table.
All indices in these statements count from zero. -/
namespace FP.Five.Verify.All
open FP.Five.Verify.Batch
set_option maxHeartbeats 3000000

def moved (x : ℕ) (g : G) :=
  pack (fun k => x.testBit (act g ⟨k%40,Nat.mod_lt _ (by decide)⟩).val) 40

theorem family26 (j : I) (q : G) (e : Bool) : Pair 26 j q e := by
  apply family _ j q e
  intro g b
  have t : rep 26 = 222107579659 ∧ radius 26 = 15086 := by decide +kernel
  have a : ∀ g b, flip b (moved 222107579659 g) = 222107579659 ∨
      flip b (moved 222107579659 g) = 877404048116 ∨
      flip b (moved 222107579659 g) = 730793292660 ∨
      flip b (moved 222107579659 g) = 368718335115 := by decide +kernel
  change Bound (flip b (moved (rep 26) g)) (radius 26)
  rw [t.1,t.2]
  rcases a g b with f|f|f|f <;> rw [f]
  · exact row8
  · exact row9
  · exact row10
  · exact row11

theorem family28 (j : I) (q : G) (e : Bool) : Pair 28 j q e := by
  apply family _ j q e
  intro g b
  have t : rep 28 = 187747841291 ∧ radius 28 = 15086 := by decide +kernel
  have a : ∀ g b, flip b (moved 187747841291 g) = 187747841291 ∨
      flip b (moved 187747841291 g) = 911763786484 ∨
      flip b (moved 187747841291 g) = 730793293172 ∨
      flip b (moved 187747841291 g) = 368718334603 := by decide +kernel
  change Bound (flip b (moved (rep 28) g)) (radius 28)
  rw [t.1,t.2]
  rcases a g b with f|f|f|f <;> rw [f]
  · exact row12
  · exact row13
  · exact row14
  · exact row15

theorem proved (i j : I) (h : i ≤ j)
    (range : i.val = 0 ∨ i.val = 26 ∨ i.val = 28 ∨ i.val < 72 ∧ j.val < 216)
    (q : G) (e : Bool) : Pair i j q e := by
  rcases range with a|a|a|a
  · exact combined i j h (Or.inl a) q e
  · rw [show i = 26 from Fin.ext a]
    exact family26 j q e
  · rw [show i = 28 from Fin.ext a]
    exact family28 j q e
  · exact combined i j h (Or.inr a) q e

/-- The ordered raw domain, before identifying stabilizers, testing the
distance threshold, or applying any other filters. -/
theorem size :
    (∑ i : Fin 72,
      ((if i.val = 0 ∨ i.val = 26 ∨ i.val = 28 then 480070 else 216) - i.val)
      * Fintype.card G * Fintype.card Bool) = 69722784 := by decide +kernel

end FP.Five.Verify.All
