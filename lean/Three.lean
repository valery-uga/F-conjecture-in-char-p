import ThreePairs
import ThreeCover

/-!
The 64,200 orbit representatives, weights, the block costs and the
lookup have now been verified. The remaining external computations are
the edge and square tests and the screened center-pair tests.
-/
namespace FP.Three

open Descent

theorem residual_inputs (C : Tests table) (P : Pairs table) : Inputs table.h :=
  inputs table C P

theorem characteristic_three (X : Numerical.Space) (C : Tests table) (P : Pairs table)
    (pairs : Fin 54 ≃ Rank.Cubic.F × Bool)
    (geometry : Intersections X (indexedBlock labels pairs)) :
    X.AtDegree (-4248000) :=
  witness X table C P pairs geometry

theorem degree_verified (pairs : Fin 54 ≃ Rank.Cubic.F × Bool) :
    (∑ t, corrected table.h (indexedBlock labels pairs t)) -
      (∑ i : V, (if i = 27 then (12 : ℤ) else 14) * corrected table.h {i}) = -4248000 := by
  have sign (u : Bool) : (if u then (1 : Rank.Cubic.F) else -1) = 1 ∨
      (if u then (1 : Rank.Cubic.F) else -1) = -1 := by cases u <;> simp
  have cards (t : Fin 54) : (indexedBlock labels pairs t).card = 13 := by
    rw [indexedBlock, Finset.card_map, block_card Rank.Cubic.card Rank.Cubic.char3 _ _ (sign _)]
  exact degree _ cards (fun t => block_price table _ _ (sign _)) (singleton_price table)

end FP.Three
