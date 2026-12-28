import Lean.Elab.Term
/-! Elaboration of the three natural number inputs of five_verify.txt.
The first two contain routing controls, the third a proposed repeated
orbit row. All assertions about the row and the tests are proved separately. -/
namespace FP.Five.Verify
open Lean Elab Term

private partial def packed (a : Array Nat) (i n : Nat) : Nat :=
  if n = 0 then 0
  else if n = 1 then a[i]!
  else
    let k := n/2
    packed a i k + (packed a (i+k) (n-k) <<< (56*k))

elab "fiveRouting" : term => do
  let src ← IO.FS.readFile "five_verify.txt"
  let mut data := #[]
  let mut a := #[]
  for line in src.splitOn "\n" do
    if line == "" then continue
    match (line.splitOn " ").map String.toNat? with
    | [some n] =>
      unless n == 480071 || n == 65536 || n == 1152 do throwError "Unexpected span"
      if a.size > 0 then data := data.push (packed a 0 a.size)
      a := Array.replicate n 0
    | [some i,some v] =>
      unless i < a.size && v < 2^56 do throwError "Bad routing value"
      a := a.set! i v
    | _ => throwError "Bad routing record"
  data := data.push (packed a 0 a.size)
  let [x,y,z] := data.toList | throwError "Expected three inputs"
  let n := Lean.mkConst ``Nat
  let prod := Lean.mkConst ``Prod [.zero,.zero]
  let op := Lean.mkConst ``Prod.mk [.zero,.zero]
  let w := mkApp4 op n n (mkRawNatLit y) (mkRawNatLit z)
  return mkApp4 op n (mkApp2 prod n n) (mkRawNatLit x) w
end FP.Five.Verify
