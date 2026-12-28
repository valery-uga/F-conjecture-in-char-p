import ThreePairReduceSound
import ThreePairReduceSwap
import ThreeTestCenters

/-!
The remaining question is completeness of the enumeration. Either of the
following forms suffices. The first enumerates images of the second side.
The second allows adaptive transposition of the second and third sides.
Both end with membership in the same checked set of 7,820 ordered pairs.
-/
noncomputable section
namespace FP.Three
open Descent
open scoped symmDiff

structure PairCoverage : Prop where
  tests : ∀ i j : I, activeWord.testBit i.val → activeWord.testBit j.val → ordered i j →
    3 * price i < W → price i + 2 * price j < W →
    ∀ Y : S, (∃ g : G, act g (rep j) = Y) →
      let X := rep i
      let z := table.h (X ∆ Y)
      minimalAt X Y → beforeThird i j X Y → beforeFlags i j X Y z →
      afterFirstFlag table i j X Y z → (X,Y) ∈ PairCheck.rows

structure SplitCoverage (θ : Cut) : Prop where
  direct : ∀ i j : I, activeWord.testBit i.val → activeWord.testBit j.val → ordered i j →
    3 * price i < W → price i + 2 * price j < W →
    ∀ k, directRange θ i j k →
    ∀ Y : S, (∃ g : G, act g (rep j) = Y) →
      let X := rep i
      let z := table.h (X ∆ Y)
      (X ∩ Y).card = k → minimalAt X Y →
      beforeThird i j X Y → beforeFlags i j X Y z →
      afterFirstFlag table i j X Y z → (X,Y) ∈ PairCheck.rows
  transposed : ∀ i l : I, activeWord.testBit i.val → 3 * price i < W →
    ∀ y k, transposedRange θ i l y k →
    ∀ Z : S, (∃ g : G, act g (rep l) = Z) →
      let X := rep i
      let Y := X ∆ Z
      let j := table.index Y
      Y.card = y → (X ∩ Y).card = k → minimalAt X Y →
      activeWord.testBit j.val → ordered i j → price i + 2 * price j < W → θ i y k ≤ price j →
      beforeThird i j X Y → beforeFlags i j X Y (price l) →
      afterFirstFlag table i j X Y (price l) → (X,Y) ∈ PairCheck.rows


theorem PairCoverage.reduced (c : PairCoverage) : ReducedPairs table := by
  constructor
  intro i j a b h s t Y g
  dsimp only
  intro m u v w
  exact PairCheck.bound (c.tests i j ((active_iff _).mp a) ((active_iff _).mp b)
    h s t Y g m u v w)

theorem PairCoverage.toPairs (c : PairCoverage) (sq : SquareTests table) :
    Pairs table := c.reduced.toPairs sq

theorem SplitCoverage.split {θ : Cut} (c : SplitCoverage θ) : SplitPairs table θ := by
  constructor
  · intro i j a b h s t k r Y g
    dsimp only
    intro e m u v w
    exact PairCheck.bound (c.direct i j ((active_iff _).mp a) ((active_iff _).mp b)
      h s t k r Y g e m u v w)
  · intro i l a s y k r Z g
    dsimp only
    intro e d m b h t f u v w
    exact PairCheck.bound (c.transposed i l ((active_iff _).mp a)
      s y k r Z g e d m ((active_iff _).mp b) h t f u v w)

theorem SplitCoverage.toPairs {θ : Cut} (c : SplitCoverage θ) (sq : SquareTests table) :
    Pairs table := c.split.toPairs sq

theorem covered_inputs (sq : SquareTests table) (c : PairCoverage) :
    SquareInputs table.h := square_inputs sq (c.toPairs sq)

#print axioms covered_inputs
#print axioms SplitCoverage.toPairs
end FP.Three

