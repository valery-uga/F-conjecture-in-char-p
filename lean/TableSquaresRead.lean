import Lean.Elab.Term

/-! Untrusted dense bitplanes, read as integer literals. Divide-and-conquer
avoids a quadratic number of bit copies in the loader. -/
namespace FP.Table
open Lean Elab Term

private def readPacked (bytes : ByteArray) (i : Nat) : Nat → Nat
| 0 => bytes[i]!.toNat
| n+1 =>
  let low := readPacked bytes i n
  let high := readPacked bytes (i + 2^n) n
  low + (high <<< (8 * 2^n))

elab "squarePlanes" p:num : term => do
  let bytes ← IO.FS.readBinFile s!"table_squares{p.getNat}.bin"
  let k := 2*(p.getNat+1)-3
  unless bytes.size == 9 * 2^k do throwError "Invalid bitplane file size"
  let mut e := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
  for i in [0:9] do
    let w := readPacked bytes ((8-i)*2^k) k
    e := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (mkRawNatLit w) e
  return e
end FP.Table
