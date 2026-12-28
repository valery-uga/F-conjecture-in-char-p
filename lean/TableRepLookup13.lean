import TableRepTest13
import TableRepSlice13

namespace FP.Table.RepHeight
open FP.Table.Count FP.Table.Count.P13 Access13

theorem lookup13 (i : Fin d.rows) :
    readBits (d.value i) Squares13.planes = readBits i.val repr13 := by
  have h := List.all_eq_true.mp Access13.chunkAll i.val (List.mem_range.mpr i.isLt)
  rw [accept,code_eq] at h
  exact correct h

#print axioms lookup13
end FP.Table.RepHeight
