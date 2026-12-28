import TableRanks
import TableDigits

/-! The table theorem with the actual digit sequences. The remaining
finite inputs are the rank of a single block and the four families
of representative inequalities. -/

namespace FP.Table.Final
open Ties Uniform Blocks Finset Moves Lookup Digits
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "V" => Label F

noncomputable def table11 (o : Packing V) : Metric.Correction V :=
  correction o Gen 36 coeff11 (by decide) lo11 hi11
noncomputable def table13 (o : Packing V) : Metric.Correction V :=
  correction o Gen 18 coeff13 (by decide) lo13 hi13

theorem q11 (hF : ringChar F ≠ 2) (hq : Fintype.card F = 11) (o : Packing V)
    (hb : FirstBits o) (hblock : rank o Gen (mask (signedBlock (none,true))) = 3365)
    (loops : System.Tests o (system F) (Odd.metric hF (by omega)) (table11 o)) :
    Odd.Result ((Odd.metric hF (by omega)).divisor (table11 o)) :=
  formula o coeff11 hF (by omega) 36 (by decide) lo11 hi11
    (five o hF hb coeff11 first11 3365 block11 hblock) loops

theorem q13 (hF : ringChar F ≠ 2) (hq : Fintype.card F = 13) (o : Packing V)
    (hb : FirstBits o) (hblock : rank o Gen (mask (signedBlock (none,true))) = 31726)
    (loops : System.Tests o (system F) (Odd.metric hF (by omega)) (table13 o)) :
    Odd.Result ((Odd.metric hF (by omega)).divisor (table13 o)) :=
  formula o coeff13 hF (by omega) 18 (by decide) lo13 hi13
    (five o hF hb coeff13 first13 31726 block13 hblock) loops
end FP.Table.Final
