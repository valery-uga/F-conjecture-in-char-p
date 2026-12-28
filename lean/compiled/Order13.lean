import TableEndpoint13
import TableResidualOne13
import compiled.Sweep13
import TableRemaining

/-! The specific order-13 correction satisfies all inequalities of §8.4. -/
namespace FP.Table
open Uniform FP.Table.Prime Moves Final
local instance orderThirteenPrime : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem result13_checked :
    Odd.Result ((Odd.metric odd13 (by rw [order13];decide)).divisor (table13 (bits 13))) := by
  have a := Residual.assemble13 Residual.Crit13.allPairs13 Residual.One13.all
  exact Count.P13.result (loops13 ⟨a,Endpoint.Q13.separation a.squares⟩)

#print axioms result13_checked
end FP.Table
