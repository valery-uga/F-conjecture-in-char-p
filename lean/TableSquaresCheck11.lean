import TableSquaresCircuit
import TableSquares11
namespace FP.Table.Squares11
open Sq
set_option maxHeartbeats 10000000
set_option maxRecDepth 2048

theorem same : check planes 24 22 23 = 0 := by decide +kernel
theorem diff : check planes 24 22 0 = 0 := by decide +kernel
end FP.Table.Squares11
