import FiveVerifyData
import FiveVerifyGrid

/-! Kernel verification of all 24 × 24 × 24 × 2 ordered pair tests
among the families of radius at most 14,053, with all orientations. -/
namespace FP.Five.Verify
open FP.Five.Order
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem template_check : ∀ j : Early, ∀ q e,
    digit template (index (embed j) q e) % 2^40 = flip e (earlyMask j q) ∧
    (offset template (index (embed j) q e) : ℤ) = radius (embed j) := by decide +kernel

theorem template_correct (j : I) (hj : j.val < 24) (q : G) (e : Bool) :
    set (digit template (index j q e)) = set (flip e (word j q)) ∧
      (offset template (index j q e) : ℤ) = radius j := by
  let a : Early := ⟨j.val,hj⟩
  have t := template_check a q e
  refine ⟨?_,t.2⟩
  rw [flip_set,word_set]
  change _ = orient e (orbit (embed a) q)
  rw [← early,← t.1]
  ext v
  change (digit template (index j q e)).testBit v.val = true ↔
    (digit template (index j q e) % 2^40).testBit v.val = true
  rw [Nat.testBit_mod_two_pow,decide_eq_true v.isLt,Bool.true_and]

theorem tests : ∀ i : Fin 24, Grid selected witnesses template 24 24 i := by decide +kernel

theorem initial (i j : I) (hi : i.val < 24) (hj : j.val < 24) (q : G) (e : Bool) :
    let x := rep i
    let z := flip e (word j q)
    ∃ k l, rawPrice (x &&& z) k + rawPrice (x ||| z) l ≤ radius i + radius j :=
  grid (fun l h => price_bound l (by omega)) template_correct tests i j hi hj q e

end FP.Five.Verify
