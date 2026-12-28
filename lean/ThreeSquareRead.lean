import Lean.Elab.Term

/-!
Read candidate routing hints only. Every routing network can only copy
bits from one original row. The kernel checks both the actual destination
mask and the necessary price inequality.
-/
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

elab "routeHints" j:num : term => do
  let b ← IO.FS.readBinFile ".lake/three-routes.bin"
  unless b.size ≥ (j.getNat+1)*91*8192 do throwError "missing routing hints"
  let mut e := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
  for i in [:91] do
    let n := join b ((j.getNat*91 + (90-i))*8192) 8192
    e := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (mkRawNatLit n) e
  return e

private partial def flat (a : Array Nat) (i n : Nat) : Nat :=
  if n = 0 then 0 else if n = 1 then a[i]!
  else let k := n / 2
       flat a i k + (flat a (i+k) (n-k) <<< (100*k))

elab "priceBits" : term => do
  let text ← IO.FS.readFile "../p3/weights.txt"
  let mut data := #[]
  for line in (text.splitOn "\n").drop 1 do
    if line == "" then continue
    let [_,some h] := (line.splitOn " ").map String.toNat?
      | throwError "Invalid cost {line}"
    data := data.push h
  unless data.size == 64200 do throwError "Unexpected table size"
  let mut e := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
  for j in [:33] do
    let mut chunks := #[]
    for k in [:642] do
      let mut bits := 0
      for i in [:100] do
        bits := bits ||| (((data[k*100+i]! >>> (32-j)) &&& 1) <<< i)
      chunks := chunks.push bits
    e := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (mkRawNatLit (flat chunks 0 642)) e
  return e
end FP.Three.Net
