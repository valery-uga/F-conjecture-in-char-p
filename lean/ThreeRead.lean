import Lean.Elab.Term

/-! The reader emits data only. Each natural number stores one hundred
rows of p3/weights.txt, with 27 bits for the mask and 33 for the cost. -/
namespace FP.Three
open Lean Elab Term

elab "threeChunks" : term => do
  let text ← IO.FS.readFile "../p3/weights.txt"
  let lines := text.splitOn "\n"
  unless lines.head? == some "28 373573210 86476670 550 32000 64200" do
    throwError "Unexpected header in p3/weights.txt"
  let mut chunks : Array Nat := #[]
  let mut block := 0
  let mut i := 0
  for line in lines.drop 1 do
    if line == "" then continue
    let [some x, some r] := (line.splitOn " ").map String.toNat?
      | throwError "Invalid data row {line}"
    unless x < 2^27 && r < 2^33 do throwError "Data row out of range {line}"
    block := block + ((x + (r <<< 27)) <<< (60*i))
    i := i + 1
    if i == 100 then
      chunks := chunks.push block
      i := 0
      block := 0
  unless chunks.size == 642 && i == 0 do throwError "Unexpected table size"
  let mut e := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
  for n in chunks.reverse do
    e := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (mkRawNatLit n) e
  return e

end FP.Three
