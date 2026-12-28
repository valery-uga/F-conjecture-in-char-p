import TableSquaresCircuit
import TableSquares11
namespace FP.Table.Squares11
open Sq
set_option maxHeartbeats 10000000
set_option maxRecDepth 2048

def ops3 : List (ℕ × ℕ) := [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13), (14, 15), (16, 17), (18, 19), (20, 21), (22, 23)]
private def col (i : ℕ) := planes[i]?.getD 0
private theorem g0 : [col 0, col 1, col 2].map (fun x => wire 24 x ops3) = [col 0, col 1, col 2] := by decide +kernel
private theorem g1 : [col 3, col 4, col 5].map (fun x => wire 24 x ops3) = [col 3, col 4, col 5] := by decide +kernel
private theorem g2 : [col 6, col 7, col 8].map (fun x => wire 24 x ops3) = [col 6, col 7, col 8] := by decide +kernel
theorem gen3 : planes.map (fun x => wire 24 x ops3) = planes := by
  have he : planes = [col 0, col 1, col 2] ++ [col 3, col 4, col 5] ++ [col 6, col 7, col 8] := by rfl
  rw [he,List.map_append,List.map_append,g0,g1,g2]
end FP.Table.Squares11
