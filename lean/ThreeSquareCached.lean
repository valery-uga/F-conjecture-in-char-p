import ThreeSquareMixed
import ThreeSquareDouble

/-! Cache the single-deletion columns once. These candidate values are
checked against the exact routing operations before being reused. -/
namespace FP.Three.Net
open Lean Elab Term

def hints : ℕ → Wires
| 0 => hint0
| 1 => hint1
| 2 => hint2
| 3 => hint3
| 4 => hint4
| 5 => hint5
| 6 => hint6
| 7 => hint7
| 8 => hint8
| 9 => hint9
| 10 => hint10
| 11 => hint11
| 12 => hint12
| 13 => hint13
| 14 => hint14
| 15 => hint15
| 16 => hint16
| 17 => hint17
| 18 => hint18
| 19 => hint19
| 20 => hint20
| 21 => hint21
| 22 => hint22
| 23 => hint23
| 24 => hint24
| 25 => hint25
| 26 => hint26
| _ => []

elab "singleColumns" j:num : term => do
  let mut e := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
  for n in (edgeValues (hints j.getNat)).reverse do
    e := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (mkRawNatLit n) e
  return e

def packed (i j : ℕ) (a b u : Wires) : Bool :=
  twoOK i j u &&
  (cmp (add cols (edgeValues u) 0)
    (add (add a b 0) (margins 2) 0) 0 &&& plane i &&& plane j == 0)

theorem finite_of_packed (i j : ℕ) (u : Wires) {a b : Wires}
    (ea : edgeValues (hints i) = a) (eb : edgeValues (hints j) = b)
    (ok : packed i j a b u) : finiteCheck i j (hints i) (hints j) u := by
  rw [finiteCheck, ea, eb]
  exact ok
end FP.Three.Net
