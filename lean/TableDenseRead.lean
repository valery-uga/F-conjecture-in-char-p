import Lean.Elab.Term

/-! Read the eight untrusted planes as integer literals. The kernel
subsequently verifies the symmetries, representative values and squares. -/
namespace FP.Table.Squares13
open Lean Elab Term

private def word (a : ByteArray) (i : Nat) : Nat :=
  (a[i+0]!.toNat <<< 0) +
  (a[i+1]!.toNat <<< 8) +
  (a[i+2]!.toNat <<< 16) +
  (a[i+3]!.toNat <<< 24) +
  (a[i+4]!.toNat <<< 32) +
  (a[i+5]!.toNat <<< 40) +
  (a[i+6]!.toNat <<< 48) +
  (a[i+7]!.toNat <<< 56)

private partial def combine (a : ByteArray) (i n : Nat) : Nat :=
  if n = 8 then word a i
  else let k := n/2
       combine a i k + (combine a (i+k) k <<< (8*k))

elab "denseThirteen" : term => do
  let bytes ← IO.FS.readBinFile "table_squares13.bin"
  unless bytes.size == 8*33554432 do throwError "Invalid table size"
  let mut e := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
  for i in [0:8] do
    let v := combine bytes ((7-i)*33554432) 33554432
    e := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (mkRawNatLit v) e
  return e

end FP.Table.Squares13
