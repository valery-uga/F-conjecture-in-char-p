import TableRepLookup
import TableRepHeight11
import TableSquares11

namespace FP.Table.RepHeight
open FP.Table.Count FP.Table.Count.P11
set_option maxRecDepth 14000
set_option maxHeartbeats 44000000

private def accept := fits d (Squares11.planes.map (splitWord 32768 9)) repr11
private theorem chunk0 : (List.range' 0 255).all accept = true := by decide +kernel
private theorem chunk1 : (List.range' 255 255).all accept = true := by decide +kernel
private theorem chunk2 : (List.range' 510 255).all accept = true := by decide +kernel
private theorem chunk3 : (List.range' 765 255).all accept = true := by decide +kernel
private theorem chunk4 : (List.range' 1020 255).all accept = true := by decide +kernel
private theorem chunk5 : (List.range' 1275 255).all accept = true := by decide +kernel
private theorem chunk6 : (List.range' 1530 255).all accept = true := by decide +kernel
private theorem chunk7 : (List.range' 1785 255).all accept = true := by decide +kernel
private theorem chunk8 : (List.range' 2040 255).all accept = true := by decide +kernel
private theorem chunk9 : (List.range' 2295 255).all accept = true := by decide +kernel
private theorem chunk10 : (List.range' 2550 255).all accept = true := by decide +kernel
private theorem chunk11 : (List.range' 2805 255).all accept = true := by decide +kernel
private theorem chunk12 : (List.range' 3060 255).all accept = true := by decide +kernel
private theorem chunk13 : (List.range' 3315 97).all accept = true := by decide +kernel

theorem chunkAll : (List.range d.rows).all accept = true := by
  rw [List.range_eq_range']
  have join (i j k : ℕ) (h : (List.range' i j).all accept = true)
      (g : (List.range' (i+j) k).all accept = true) :
      (List.range' i (j+k)).all accept = true := by
    rw [← List.range'_append_1,List.all_append,h,g]
    rfl
  exact (join 0 255 3157 chunk0 (join 255 255 2902 chunk1 (join 510 255 2647 chunk2 (join 765 255 2392 chunk3 (join 1020 255 2137 chunk4 (join 1275 255 1882 chunk5 (join 1530 255 1627 chunk6 (join 1785 255 1372 chunk7 (join 2040 255 1117 chunk8 (join 2295 255 862 chunk9 (join 2550 255 607 chunk10 (join 2805 255 352 chunk11 (join 3060 255 97 chunk12 chunk13)))))))))))))

theorem lookup11 (i : Fin d.rows) :
    readBits (d.value i) Squares11.planes = readBits i.val repr11 :=
  certified (w:=32768) (n:=9) chunkAll i

#print axioms lookup11
end FP.Table.RepHeight
