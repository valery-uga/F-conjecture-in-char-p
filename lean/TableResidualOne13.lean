import TableResidualData13
import TableSquaresVerify13

/-! The entire one-center family for q=13. -/
namespace FP.Table.Residual.One13
open Uniform Uniform.Odd Ties Blocks FP.Table.Count FP.Table.Count.P13
open FP.Table.Prime Moves Final FP.Table.Squares13
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local notation "V" => Label (ZMod 13)
private theorem card : 7 ≤ Fintype.card (ZMod 13) := by rw [order13];decide
local notation "E" => Odd.metric odd13 card
local notation "S" => system (ZMod 13)
local notation "T" => table13 (bits 13)

theorem center (i : Bool) :
    (bits 13).code ((S).N i) = if i then 223696213 else 22369621 := by
  change (bits 13).code (sideAt (none,!i) i) = _
  rw [Endpoint.side_eq odd13 (by decide +kernel)]
  have eq : ∀ i : Bool, ∀ x : V,
      Endpoint.side (none,!i) i x = ((if i then 223696213 else 22369621 : ℕ)).testBit (pos x) := by
    decide +kernel
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 28
  · obtain ⟨x,rfl⟩ := pos_onto (p:=13) k hk
    rw [Sq.code_bit,eq]
  · rw [Tree.above _ (show 2*(13+1) ≤ k from by omega)]
    symm
    apply Nat.testBit_lt_two_pow
    exact lt_of_lt_of_le (b:=(2:ℕ)^28) (by split <;> decide)
      (Nat.pow_le_pow_right (by decide) (le_of_not_gt hk))

theorem all (i : Bool) (A : Mask V) (ha : (E).At A ((S).N i)) :
    OneLoop (bits 13) height A ((S).N i) := by
  have hs : ∀ X, height (opposite X) = height X := (E).h_symm T
  have hf : ∀ X, Page13.fast ((bits 13).code X) = height X := fun X => (Page13.fast_read X).trans (dense X).symm
  have bound := (room ha).1
  have hk : (E).k = 7 := by simp [Odd.metric]
  rw [hk] at bound
  simp only [system,side_card,order13] at bound
  cases i
  · apply Tree.one hf verify squares invariant hs (center false) _ remap0 verified0
    change countLabels (minus (sideAt (none,true) false) A) ≤ 3
    simp at bound
    omega
  · apply Tree.one hf verify squares invariant hs (center true) _ remap1 verified1
    change countLabels (minus (sideAt (none,false) true) A) ≤ 4
    simp at bound
    omega

#print axioms all
end FP.Table.Residual.One13
