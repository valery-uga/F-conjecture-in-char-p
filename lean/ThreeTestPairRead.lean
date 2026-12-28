import ThreeTestLookup
namespace FP.Three.Net
open Lean Elab Term
private partial def join (b : ByteArray) (i n : Nat) : Nat :=
  if n ≤ 32 then Id.run do
    let mut v := 0
    for k in [:n] do
      v := (v <<< 8) ||| b[i+n-k-1]!.toNat
    return v
  else let k := n/2
       join b i k ||| (join b (i+k) (n-k) <<< (8*k))

elab "pairNetwork" j:num : term => do
  let b ← IO.FS.readBinFile (".lake/three-pairs-" ++ toString j.getNat ++ ".bin")
  unless b.size ≥ 91*8192 do throwError "missing routing hints"
  let mut e := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
  for i in [:91] do
    let n := join b ((90-i)*8192) 8192
    e := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (mkRawNatLit n) e
  return e



elab "readPairSide" col:num : term => do
  let text ← IO.FS.readFile ".lake/three-pairs.txt"
  let mut data : Array Nat := #[]
  for line in (text.splitOn "\n") do
    if line == "" then continue
    let [some x,some y] := (line.splitOn " ").map String.toNat?
      | throwError "Invalid pair {line}"
    unless x < 2^27 && y < 2^27 do throwError "Pair mask too large"
    data := data.push (if col.getNat = 0 then x else y)
  unless data.size == 7820 do throwError "Expected 7820 mask pairs"
  let mut e := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
  for j in [:27] do
    let mut v := 0
    for k in [:7820] do
      v := (v <<< 1) ||| ((data[7819-k]! >>> (26-j)) &&& 1)
    e := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (mkRawNatLit v) e
  return e
end FP.Three.Net
