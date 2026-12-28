import Lean.Elab.Term
/-!
Read the unmodified p5 center data at elaboration. The result is a pair
of literal natural numbers, with 56 bits per record. No proof terms are
constructed by the reader. The first 24 rows are kept in a separate word
because only these rows enter the degree calculation.
-/
namespace FP.Five
open Lean Elab Term

private partial def packed (a : Array Nat) (i n : Nat) : Nat :=
  if n = 0 then 0
  else if n = 1 then a[i]!
  else
    let k := n/2
    packed a i k + (packed a (i+k) (n-k) <<< (56*k))

elab "fiveRows" : term => do
  let src ← IO.FS.readFile "../p5/centers40.txt"
  let lines := src.splitOn "\n"
  unless lines.head? == some "12 0 2 4 6 8 10 12 27 36 41 43 50 1081" do
    throwError "Unexpected p5 deletion or weight header"
  let mut rows := #[]
  let mut last := 0
  let mut total := 0
  for line in lines.drop 1 do
    if line == "" then continue
    let [some x,some r,some n] := (line.splitOn " ").map String.toNat?
      | throwError "Invalid row {line}"
    let base := if rows.size < 24 then 14029 else 15086
    unless x > 0 && x < 2^40-1 && r ≥ base && r ≥ last && r-base < 2^16 &&
        n > 0 && n ≤ 24 do throwError "Out-of-range center {line}"
    rows := rows.push (x + ((r-base) <<< 40))
    last := r
    total := total + n
  unless rows.size = 480070 && total = 11472372 do
    throwError "Unexpected center count or orbit-size sum"
  let h := packed rows 0 24
  let t := packed rows 24 (rows.size - 24)
  return mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Nat) (mkConst ``Nat)
    (mkRawNatLit h) (mkRawNatLit t)

end FP.Five
