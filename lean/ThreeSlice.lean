import Lean.Elab.Term

/-! A second view of the same data, with one bit plane per label. -/
namespace FP.Three
open Lean Elab Term

private partial def join (a : Array Nat) (i n : Nat) : Nat :=
  if n = 0 then 0 else if n = 1 then a[i]!
  else let k := n / 2
       join a i k + (join a (i+k) (n-k) <<< (100*k))

elab "threePlanes" : term => do
  let text ← IO.FS.readFile "../p3/weights.txt"
  let mut data := #[]
  for line in (text.splitOn "\n").drop 1 do
    if line == "" then continue
    let [some x,_] := (line.splitOn " ").map String.toNat?
      | throwError "Invalid p3 mask {line}"
    data := data.push x
  unless data.size == 64200 do throwError "Unexpected table size"
  let mut e := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
  for j in [:27] do
    let mut chunks := #[]
    for k in [:642] do
      let mut bits := 0
      for i in [:100] do
        bits := bits ||| (((data[k*100+i]! >>> (26-j)) &&& 1) <<< i)
      chunks := chunks.push bits
    e := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (mkRawNatLit (join chunks 0 642)) e
  return e

end FP.Three
