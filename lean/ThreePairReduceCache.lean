import ThreeTestPairHints

/-! The cached costs are hints until their equality to the routed
table columns is kernel checked. -/
namespace FP.Three.PairCheck
open Net Lean Elab Term

elab "pairColumns" j:num : term => do
  let mut e := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
  for n in (edgeValues (pairHints j.getNat)).reverse do
    e := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (mkRawNatLit n) e
  return e

end FP.Three.PairCheck

