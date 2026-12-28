import TableCountData13
import TableCountNames
namespace FP.Table.Count.P13
open FP.Table.Prime

set_option maxRecDepth 12000
set_option maxHeartbeats 45000000

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem verify : d.Verified 13 :=
  identify odd13 (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) (by decide +kernel) order cert
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    4071 162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end FP.Table.Count.P13
