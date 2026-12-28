import ThreeStabCalc
import Lean.Elab.Term

/-! Computing a candidate here keeps it available as a small term for
later lemmas. ThreeStab checks that candidate in the kernel. -/
namespace FP.Three
open Lean Elab Term
elab "stabilizerBits" n:num : term => do
  let mut e := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
  for n in (counts (groupList.drop (702*n.getNat))).reverse do
    e := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (mkRawNatLit n) e
  return e
end FP.Three
