import TableSquaresCircuit
import TableSquares11
namespace FP.Table.Squares11
open Sq
set_option maxHeartbeats 10000000
set_option maxRecDepth 2048

def ops2 : List (ℕ × ℕ) := [(0, 23), (1, 22), (4, 13), (5, 12), (6, 8), (7, 9), (10, 18), (11, 19), (14, 17), (15, 16), (20, 21)]
private def col (i : ℕ) := planes[i]?.getD 0
private theorem g0 : [col 0, col 1, col 2].map (fun x => wire 24 x ops2) = [col 0, col 1, col 2] := by decide +kernel
private theorem g1 : [col 3, col 4, col 5].map (fun x => wire 24 x ops2) = [col 3, col 4, col 5] := by decide +kernel
private theorem g2 : [col 6, col 7, col 8].map (fun x => wire 24 x ops2) = [col 6, col 7, col 8] := by decide +kernel
theorem gen2 : planes.map (fun x => wire 24 x ops2) = planes := by
  have he : planes = [col 0, col 1, col 2] ++ [col 3, col 4, col 5] ++ [col 6, col 7, col 8] := by rfl
  rw [he,List.map_append,List.map_append,g0,g1,g2]
end FP.Table.Squares11
