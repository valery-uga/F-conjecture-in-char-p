import TableResidualData11
import TableSquaresVerify11

/-! The entire one-center family for q=11. -/
namespace FP.Table.Residual.One11
open Uniform Uniform.Odd Ties Blocks FP.Table.Count FP.Table.Count.P11
open FP.Table.Prime Moves Final FP.Table.Squares11
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local notation "V" => Label (ZMod 11)
private theorem card : 7 ≤ Fintype.card (ZMod 11) := by rw [order11];decide
local notation "E" => Odd.metric odd11 card
local notation "S" => system (ZMod 11)
local notation "T" => table11 (bits 11)

theorem center (i : Bool) :
    (bits 11).code ((S).N i) = if i then 13981013 else 1398101 := by
  change (bits 11).code (sideAt (none,!i) i) = _
  rw [Endpoint.side_eq odd11 (by decide +kernel)]
  have eq : ∀ i : Bool, ∀ x : V,
      Endpoint.side (none,!i) i x = ((if i then 13981013 else 1398101 : ℕ)).testBit (pos x) := by
    decide +kernel
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 24
  · obtain ⟨x,rfl⟩ := pos_onto (p:=11) k hk
    rw [Sq.code_bit,eq]
  · rw [Tree.above _ (show 2*(11+1) ≤ k from by omega)]
    symm
    apply Nat.testBit_lt_two_pow
    exact lt_of_lt_of_le (b:=(2:ℕ)^24) (by split <;> decide)
      (Nat.pow_le_pow_right (by decide) (le_of_not_gt hk))

theorem all (i : Bool) (A : Mask V) (ha : (E).At A ((S).N i)) :
    OneLoop (bits 11) height A ((S).N i) := by
  have hs : ∀ X, height (opposite X) = height X := (E).h_symm T
  have hf : ∀ X, fast ((bits 11).code X) = height X := fast_eq
  have bound := (room ha).1
  have hk : (E).k = 6 := by simp [Odd.metric]
  rw [hk] at bound
  simp only [system,side_card,order11] at bound
  cases i
  · apply Tree.one hf verify squares invariant hs (center false) _ remap0 verified0
    change countLabels (minus (sideAt (none,true) false) A) ≤ 2
    simp at bound
    omega
  · apply Tree.one hf verify squares invariant hs (center true) _ remap1 verified1
    change countLabels (minus (sideAt (none,false) true) A) ≤ 3
    simp at bound
    omega

#print axioms all
end FP.Table.Residual.One11
