import TableRepHeight
import TableRepData13

/-! All minimum costs and corrections on the representatives at order 13. -/
namespace FP.Table.RepHeight
open FP.Table.Count FP.Table.Count.P13 FP.Table.Prime Digits Final
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000

theorem costs13 : costs d (allLabels 13) = r13 ++ [0,0] := by decide +kernel

private def match13 (i : ℕ) := (18 * (readBits i r13 : ℤ) - coeff13 i == (readBits i repr13 : ℤ))

private theorem block0 : (List.range' 0 4000).all match13 = true := by decide +kernel
private theorem block1 : (List.range' 4000 4000).all match13 = true := by decide +kernel
private theorem block2 : (List.range' 8000 4000).all match13 = true := by decide +kernel
private theorem block3 : (List.range' 12000 4000).all match13 = true := by decide +kernel
private theorem block4 : (List.range' 16000 4000).all match13 = true := by decide +kernel
private theorem block5 : (List.range' 20000 4000).all match13 = true := by decide +kernel
private theorem block6 : (List.range' 24000 4000).all match13 = true := by decide +kernel
private theorem block7 : (List.range' 28000 3882).all match13 = true := by decide +kernel

theorem digits13 : (List.range d.rows).all match13 = true := by
  rw [List.range_eq_range']
  have join (i j k : ℕ) (h : (List.range' i j).all match13 = true)
      (g : (List.range' (i+j) k).all match13 = true) :
      (List.range' i (j+k)).all match13 = true := by
    rw [← List.range'_append_1,List.all_append,h,g]
    rfl
  exact (join 0 4000 27882 block0 (join 4000 4000 23882 block1 (join 8000 4000 19882 block2 (join 12000 4000 15882 block3 (join 16000 4000 11882 block4 (join 20000 4000 7882 block5 (join 24000 4000 3882 block6 block7)))))))

theorem repr13_eq (i : Fin d.rows) :
    (Odd.metric odd13 (by rw [order13]; decide)).h (table13 (bits 13)) (Data.rep d i) =
    (readBits i.val repr13 : ℤ) := by
  have he := beq_iff_eq.mp (List.all_eq_true.mp digits13 i.val (List.mem_range.mpr i.isLt))
  have h := cost_eq d (allLabels 13) (by decide +kernel) (by decide +kernel)
      odd13 (by decide +kernel) (by rw [order13];decide) i
  rw [costs13] at h
  have eq : readBits i (r13 ++ [0,0]) = readBits i r13 := by
    simp only [r13,List.cons_append,List.nil_append,readBits,Nat.zero_testBit,
      Bool.false_eq_true,if_false,mul_zero,add_zero]
  rw [eq] at h
  rw [Metric.h,h]
  change 18 * (readBits i r13 : ℤ) - coeff13 (Lookup.rank (bits 13) Moves.Gen (d.rep i)) = _
  rw [Endpoint.at_rank verify (by decide) (by decide +kernel) mass]
  exact he

#print axioms repr13_eq
end FP.Table.RepHeight
