import ThreeSquareNet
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

elab "doubleHints" j:num : term => do
  let b ← IO.FS.readBinFile (".lake/three-routes-" ++ toString j.getNat ++ ".bin")
  unless b.size ≥ 91*8192 do throwError "missing routing hints"
  let mut e := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
  for i in [:91] do
    let n := join b ((90-i)*8192) 8192
    e := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (mkRawNatLit n) e
  return e


def removeTwo (i j : ℕ) :=
  (List.range 27).map fun k => if k=i ∨ k=j then 0 else plane k &&& plane i &&& plane j

def twoOK (i j : ℕ) (u : Wires) : Bool :=
  let v := steps u
  (route v valid &&& valid == valid) &&
  (((List.range 27).map (fun k => route v (plane k))) ==
    relabelAll (generators.zip (u.drop 78)) (removeTwo i j))

def edgeValues (a : Wires) := cols.map (route (steps a))
def finiteCheck (i j : ℕ) (a b u : Wires) : Bool :=
  twoOK i j u &&
  (cmp (add cols (edgeValues u) 0)
    (add (add (edgeValues a) (edgeValues b) 0) (margins 2) 0) 0 &&& plane i &&& plane j == 0)

end FP.Three.Net
