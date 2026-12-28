import TableEndpoint11
import compiled.Sweep11
import TableRemaining

/-! The specific order-11 correction satisfies all inequalities of §8.4. -/
namespace FP.Table
open Uniform FP.Table.Prime Moves Final
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem result11_checked :
    Odd.Result ((Odd.metric odd11 (by rw [order11];decide)).divisor (table11 (bits 11))) := by
  have a := Residual.assemble11 Residual.Crit11.allPairs
  exact Count.P11.result (loops11 ⟨a,Endpoint.Q11.separation a.squares⟩)

#print axioms result11_checked
end FP.Table
