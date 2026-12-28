import Lean.Elab.Term

/-! Compact switch data. The first word contains 3-byte (row,control)
pairs, closed by the out-of-range row 0xffffff. The other two words
use 7-byte lanes. These are untrusted inputs to the arithmetic checker. -/
namespace FP.Five.Verify.Batch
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

elab "fivePacket " file:str : term => do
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
  unless b.size > i+131072*7 && (b.size-i)%7 == 0 do throwError "Bad lane count"
  let mut c := #[]
  for j in [:(b.size-i)/7] do
    c := c.push (read b (i+j*7) 7)
  let y := pack c 0 131072
  let z := pack c 131072 (c.size-131072)
  let n := Lean.mkConst ``Nat
  let prod := Lean.mkConst ``Prod [.zero,.zero]
  let op := Lean.mkConst ``Prod.mk [.zero,.zero]
  let w := mkApp4 op n n (mkRawNatLit y) (mkRawNatLit z)
  return mkApp4 op n (mkApp2 prod n n) (mkRawNatLit x) w

end FP.Five.Verify.Batch
