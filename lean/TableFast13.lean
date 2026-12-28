import TableSquares13
import TableRepLookup
import TableSquaresCode

namespace FP.Table.Squares13
open Uniform RepHeight FP.Table.Prime
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

def fast (m : ℕ) : ℤ := values m (planes.map (splitWord 131072 11))

theorem fast_read (X : Mask (Blocks.Label (ZMod 13))) :
    fast ((bits 13).code X) = Sq.readHeight planes X := by
  rw [fast,values_eq]
  rfl

end FP.Table.Squares13
