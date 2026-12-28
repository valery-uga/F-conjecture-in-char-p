import TableOrdinary11
import TableOrdinary13
import TableResidualOne11
import TableResidual13

/-! Separate the two ordinary enumerations and the order-13
one-center family from the unconditional parts of the proof. -/
namespace FP.Table.Residual
open Uniform Ties FP.Table.Prime Moves Final Loop.Global
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

abbrev Ordinary11 := PairUnion.All Count.P11.d Squares11.fast Crit11.keep
abbrev Ordinary13 := PairUnion.All Count.P13.d Squares13.fast Crit13.keep

private theorem high11 : 7 ≤ Fintype.card (ZMod 11) := by rw [order11];decide
local notation "E11" => Odd.metric odd11 high11
private theorem high13 : 7 ≤ Fintype.card (ZMod 13) := by rw [order13];decide
local notation "E13" => Odd.metric odd13 high13
local notation "S11" => system (ZMod 11)
local notation "S13" => system (ZMod 13)

def Single13 := ∀ i A, (E13).At A ((S13).N i) →
  OneLoop (bits 13) Squares13.height A ((S13).N i)

theorem assemble11 (h : Ordinary11) :
    Remaining (bits 11) S11 E11 (table11 (bits 11)) where
  squares X _ := Squares11.squares X
  zero X ho _ _ _ R _ hr _ B _ hb _ := Crit11.zero h X ho R hr B hb
  one i A ha _ B bl hb C hc ne lt _ _ _ := One11.all i A ha B bl hb C hc ne lt
  nested _ _ hij _ _ ha _ hx _ _ _ hb _ := Q11.nested hij ha hx hb

theorem assemble13 (h : Ordinary13) (one : Single13) :
    Remaining (bits 13) S13 E13 (table13 (bits 13)) where
  squares X _ := Squares13.squares X
  zero X ho _ _ _ R _ hr _ B _ hb _ := Crit13.zero h X ho R hr B hb
  one i A ha _ B bl hb C hc ne lt _ _ _ := one i A ha B bl hb C hc ne lt
  nested _ _ hij _ _ ha _ hx hs _ live hb ne :=
    Q13.nested Squares13.squares hij ha hx hs live hb ne

#print axioms assemble11
#print axioms assemble13
end FP.Table.Residual
