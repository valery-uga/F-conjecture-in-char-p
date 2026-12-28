import TableRepHeight
import TableRepData11

/-! All minimum costs and corrections on the representatives at order 11. -/
namespace FP.Table.RepHeight
open FP.Table.Count FP.Table.Count.P11 FP.Table.Prime Digits Final
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000

theorem costs11 : costs d (allLabels 11) = r11 ++ [0] := by decide +kernel

private def match11 (i : ℕ) := (36 * (readBits i r11 : ℤ) - coeff11 i == (readBits i repr11 : ℤ))

theorem digits11 : (List.range d.rows).all match11 = true := by decide +kernel

theorem repr11_eq (i : Fin d.rows) :
    (Odd.metric odd11 (by rw [order11]; decide)).h (table11 (bits 11)) (Data.rep d i) =
    (readBits i.val repr11 : ℤ) := by
  have he := beq_iff_eq.mp (List.all_eq_true.mp digits11 i.val (List.mem_range.mpr i.isLt))
  have h := cost_eq d (allLabels 11) (by decide +kernel) (by decide +kernel)
      odd11 (by decide +kernel) (by rw [order11];decide) i
  rw [costs11] at h
  have eq : readBits i (r11 ++ [0]) = readBits i r11 := by
    simp only [r11,List.cons_append,List.nil_append,readBits,Nat.zero_testBit,
      Bool.false_eq_true,if_false,mul_zero,add_zero]
  rw [eq] at h
  rw [Metric.h,h]
  change 36 * (readBits i r11 : ℤ) - coeff11 (Lookup.rank (bits 11) Moves.Gen (d.rep i)) = _
  rw [Endpoint.at_rank verify (by decide) (by decide +kernel) mass]
  exact he

#print axioms repr11_eq
end FP.Table.RepHeight
