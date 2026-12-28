import Lean.Elab.Term

/-! Each byte is entered as a ten-bit lane, reserving two zero bits
for comparisons. The two sources are read independently. This elaborator
only emits numeral pairs, without proof terms. -/

namespace FP.Table.Digits
open Lean Elab Term

private partial def pack (a : Array Char) (start len : Nat) : Nat :=
  if len = 0 then 0 else if len = 1 then a[start]!.toNat else
    let k := len/2
    pack a start k + (pack a (start+k) (len-k) <<< (10*k))

elab "oddDigits" name:str : term => do
  let path := name.getString
  let src ← IO.FS.readFile ("../odd/" ++ path)
  let raw ← if path.endsWith ".cpp" then do
      let [_,tail] := src.splitOn "const string digits="
        | throwError "No unique correction array"
      let some digits := (tail.splitOn ";").head?
        | throwError "Missing array terminator"
      pure (digits.replace "\"" "")
    else pure src
  let arr := (raw.toList.filter (fun c => !c.isWhitespace)).toArray
  unless arr.all (fun c => c.toNat < 256) do throwError "Non-byte input"
  let w := pack arr 0 arr.size
  return mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Nat) (mkConst ``Nat)
    (mkRawNatLit arr.size) (mkRawNatLit w)

end FP.Table.Digits
