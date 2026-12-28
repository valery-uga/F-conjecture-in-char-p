import TableCountData11
import TableCountNames
namespace FP.Table.Count.P11
open FP.Table.Prime

set_option maxRecDepth 12000
set_option maxHeartbeats 45000000

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem verify : d.Verified 11 :=
  identify odd11 (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) (by decide +kernel) order cert
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    2547 115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end FP.Table.Count.P11
