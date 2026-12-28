import Three

/-!
The separate edge inequalities in Tests.lip are unnecessary for the
characteristic-three witness. Complementing the second marginal in a
descent move bounds its error and the first marginal's error by a single
sum of elementary-square errors. The center definition still uses the
actual neighboring costs at threshold 550.
-/
namespace FP.Three
open Descent

theorem square_inputs (C : SquareTests table) (P : Pairs table) : SquareInputs table.h where
  symm := table.symmetry
  bounds := table.bounds
  squares := ⟨sigma, sigma_nonneg, sigma_total.le, C.squares⟩
  pairs := P.all_pairs

theorem characteristic_three_of_squares (X : Numerical.Space)
    (C : SquareTests table) (P : Pairs table)
    (pairs : Fin 54 ≃ Rank.Cubic.F × Bool)
    (geometry : Intersections X (indexedBlock labels pairs)) :
    X.AtDegree (-4248000) :=
  Descent.atDegreeOfSquares X Rank.Cubic.card Rank.Cubic.char3 labels pairs geometry
    (square_inputs C P) (singleton_price table) (block_price table)

end FP.Three
