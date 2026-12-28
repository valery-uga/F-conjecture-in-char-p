import TableCountCover
import TableCountField11
import TableCountField13

/-! Exact counts of orbit leaders and the single block rank for both
tables. Only the representative inequality tests remain as finite
hypotheses in the resulting theorems. -/
namespace FP.Table.Count
open Uniform Ties Moves Lookup FP.Table.Prime Final Finset
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

namespace P11
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem mass : d.certifiedSum = 2^d.n := by decide +kernel
theorem target : d.value 3365 = 1398101 := by decide +kernel

theorem count : (before (bits 11) Gen 1398101).card = 3365 :=
  Data.exact_count verify (by decide) (by decide +kernel) mass 3365 (by decide) _ target

theorem blockRank : rank (bits 11) Gen (positive 11) = 3365 :=
  FP.Table.Prime.blockRank (m := 1398101) (by decide) count

theorem result (loops : System.Tests (bits 11) (system (ZMod 11))
      (Odd.metric odd11 (by rw [order11];decide)) (table11 (bits 11))) :
    Odd.Result ((Odd.metric odd11 (by rw [order11];decide)).divisor (table11 (bits 11))) :=
  result11 count loops
end P11

namespace P13
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem mass : d.certifiedSum = 2^d.n := by decide +kernel
theorem target : d.value 31726 = 22369621 := by decide +kernel

theorem count : (before (bits 13) Gen 22369621).card = 31726 :=
  Data.exact_count verify (by decide) (by decide +kernel) mass 31726 (by decide) _ target

theorem blockRank : rank (bits 13) Gen (positive 13) = 31726 :=
  FP.Table.Prime.blockRank (m := 22369621) (by decide) count

theorem result (loops : System.Tests (bits 13) (system (ZMod 13))
      (Odd.metric odd13 (by rw [order13];decide)) (table13 (bits 13))) :
    Odd.Result ((Odd.metric odd13 (by rw [order13];decide)).divisor (table13 (bits 13))) :=
  result13 count loops
end P13
end FP.Table.Count
