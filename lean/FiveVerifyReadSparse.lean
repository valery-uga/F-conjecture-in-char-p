import Lean.Elab.Term

/-! Compact switch data. The first word contains 3-byte (row,control)
pairs, closed by the out-of-range row 0xffffff. The table then gives 131072 seven-byte controls
and pairs of a three-byte destination and a seven-byte price witness. These are untrusted inputs to the arithmetic checker. -/
namespace FP.Five.Verify.All
open Lean Elab Term

private def read (b : ByteArray) (i w : Nat) : Nat := Id.run do
  let mut x := 0
  for k in [:w] do
    x := x ||| (b[i+k]!.toNat <<< (8*k))
  return x

private partial def pack (a : Array Nat) (i n : Nat) : Nat :=
  if n = 0 then 0
  else if n = 1 then a[i]!
  else
    let k := n/2
    pack a i k + (pack a (i+k) (n-k) <<< (56*k))

elab "fiveSparse " file:str : term => do
  let b ← IO.FS.readBinFile file.getString
  let mut a := Array.replicate 480071 0
  let mut i := 0
  while i+3 ≤ b.size do
    let v := read b i 3
    i := i+3
    if v == 0xffffff then break
    unless v < a.size && i+3 ≤ b.size do throwError "Bad route index"
    a := a.set! v (read b i 3)
    i := i+3
  let x := pack a 0 a.size
  unless b.size ≥ i+131072*7 && (b.size-i-131072*7)%10 == 0 do
    throwError "Invalid sparse lane data"
  let mut c := #[]
  for j in [:131072] do
    c := c.push (read b (i+j*7) 7)
  let y := pack c 0 131072
  i := i+131072*7
  let mut switches := Array.replicate 960140 0
  let mut entries := #[]
  while i < b.size do
    let target := read b i 3
    unless entries.size ≤ target && target < 960140 do throwError "Invalid destination"
    let diff := target - entries.size
    let mut j := entries.size
    for k in [:20] do
      let r := 19-k
      if diff.testBit r then
        j := j + (1 <<< r)
        switches := switches.set! j (switches[j]! ||| (1 <<< r))
    switches := switches.set! j (switches[j]! ||| (1 <<< 20))
    entries := entries.push (read b (i+3) 7)
    i := i+10
  let z := pack switches 0 switches.size
  let w := pack entries 0 entries.size
  let n := Lean.mkConst ``Nat
  let prod := Lean.mkConst ``Prod [.zero,.zero]
  let op := Lean.mkConst ``Prod.mk [.zero,.zero]
  let ans := mkApp4 op n n (mkRawNatLit y) (mkRawNatLit z)
  let p := mkApp4 op n (mkApp2 prod n n) (mkRawNatLit x) ans
  return mkApp4 op (mkApp2 prod n (mkApp2 prod n n)) n p (mkRawNatLit w)

end FP.Five.Verify.All
