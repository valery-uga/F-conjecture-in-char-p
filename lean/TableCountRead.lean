import TableCountCalc
import Lean.Elab.Term
namespace FP.Table.Count
open Lean Elab Term

/-- Read untrusted integer witnesses only. None of the conclusions use
the correctness of this loader or the candidate generator. -/
elab "tableWitness" p:num k:num : term => do
  let data ← IO.FS.readFile s!"table_count{p.getNat}.txt"
  let some s := (data.splitOn "\n")[k.getNat]? | throwError "Missing integer"
  let mut a := 0
  let mut b := 0
  let mut n := 0
  for c in s.toList do
    let v := if c ≥ 'a' then c.toNat - 'a'.toNat + 10 else c.toNat - '0'.toNat
    b := 16*b + v
    n := n + 1
    if n == 128 then
      a := (a <<< 512) + b
      b := 0
      n := 0
  return mkRawNatLit ((a <<< (4*n)) + b)

end FP.Table.Count
