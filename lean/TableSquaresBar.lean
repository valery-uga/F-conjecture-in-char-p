import TableSquaresCircuit
import TableSquares11
namespace FP.Table.Squares11
open Sq
set_option maxHeartbeats 10000000
set_option maxRecDepth 2048

private def col (i : ℕ) := planes[i]?.getD 0
private theorem g0 : [col 0, col 1, col 2].map (bar 24) = [col 0, col 1, col 2] := by decide +kernel
private theorem g1 : [col 3, col 4, col 5].map (bar 24) = [col 3, col 4, col 5] := by decide +kernel
private theorem g2 : [col 6, col 7, col 8].map (bar 24) = [col 6, col 7, col 8] := by decide +kernel
theorem complement : planes.map (bar 24) = planes := by
  have he : planes = [col 0, col 1, col 2] ++ [col 3, col 4, col 5] ++ [col 6, col 7, col 8] := by rfl
  rw [he,List.map_append,List.map_append,g0,g1,g2]
end FP.Table.Squares11
