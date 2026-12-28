import TableSquaresVerify11
import TableRepLookup

namespace FP.Table.Squares11
open Uniform RepHeight FP.Table.Prime
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def fast (m : ℕ) : ℤ := values m (planes.map (splitWord 32768 9))

theorem fast_eq (X : Uniform.Mask (Blocks.Label (ZMod 11))) :
    fast ((bits 11).code X) = height X := by
  rw [dense,fast,values_eq]
  rfl

end FP.Table.Squares11
