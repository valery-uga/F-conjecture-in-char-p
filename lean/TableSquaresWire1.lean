import TableSquaresCircuit
import TableSquares11
namespace FP.Table.Squares11
open Sq
set_option maxHeartbeats 10000000
set_option maxRecDepth 2048

def ops1 : List (ℕ × ℕ) := [(2, 4), (3, 5), (4, 8), (5, 9), (6, 12), (7, 13), (8, 16), (9, 17), (10, 20), (11, 21), (12, 16), (13, 17), (14, 16), (15, 17), (16, 20), (17, 21), (18, 20), (19, 21), (22, 23)]
private def col (i : ℕ) := planes[i]?.getD 0
private theorem g0 : [col 0, col 1, col 2].map (fun x => wire 24 x ops1) = [col 0, col 1, col 2] := by decide +kernel
private theorem g1 : [col 3, col 4, col 5].map (fun x => wire 24 x ops1) = [col 3, col 4, col 5] := by decide +kernel
private theorem g2 : [col 6, col 7, col 8].map (fun x => wire 24 x ops1) = [col 6, col 7, col 8] := by decide +kernel
theorem gen1 : planes.map (fun x => wire 24 x ops1) = planes := by
  have he : planes = [col 0, col 1, col 2] ++ [col 3, col 4, col 5] ++ [col 6, col 7, col 8] := by rfl
  rw [he,List.map_append,List.map_append,g0,g1,g2]
end FP.Table.Squares11
