import compiled.Odd
import compiled.ThreeNative
import compiled.FiveComplete

/-!
The numerical statements with all the finite checks supplied.
The geometric hypotheses are the ones in MainResults.
-/
namespace FP.Paper.Checked
open Numerical

theorem smallChecks : SmallChecks := ⟨Three.Fast.pairs, Five.Compiled.reduced⟩

theorem theorem_1_1 {M : ℕ → ℕ → Space} (g : SmallGeometry M) :
    (M 2 33).AtDegree (-2) ∧ (M 3 28).AtDegree (-4248000) ∧
    (M 5 40).AtDegree (-96) ∧ (M 7 17).AtDegree (-1) :=
  Paper.theorem_1_1 g smallChecks

theorem corollary_1_3 {M : ℕ → ℕ → Space} (g : SmallGeometry M)
    (paired : ∀ (p : ℕ) [Fact p.Prime], 11 ≤ p →
      PairedMap.SurfaceFacts (M p (2*(p+1))) (ZMod p)) :
    Bound M 2 33 ∧ Bound M 3 28 ∧ Bound M 5 40 ∧ Bound M 7 17 ∧
    ∀ p : ℕ, p.Prime → 11 ≤ p → Bound M p (2*(p+1)) :=
  Paper.corollary_1_3 g smallChecks paired primeTests

#check theorem_1_1
#check theorem_1_2
#check corollary_1_3
#print axioms theorem_1_1
#print axioms theorem_1_2
#print axioms corollary_1_3

end FP.Paper.Checked
