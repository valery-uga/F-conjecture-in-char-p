import MainResults
import compiled.Order11
import compiled.Order13

/-! All computational inputs for the odd prime powers are proved. -/
namespace FP.Paper.Checked
open Numerical Uniform.Odd

theorem primeTests : PrimeTests :=
  ⟨Table.Residual.Crit11.allPairs, Table.Residual.Crit13.allPairs13⟩

theorem theorem_1_2 {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {X : Space} (g : PairedMap.SurfaceFacts X F) (hF : ringChar F ≠ 2)
    (hq : 11 ≤ Fintype.card F) :
    X.AtDegree (-2*((Fintype.card F:ℚ)+1)) :=
  Paper.theorem_1_2 g hF hq primeTests

#print axioms theorem_1_2
end FP.Paper.Checked
