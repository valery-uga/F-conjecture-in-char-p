import TableCriticalFilter
import TableResidualSubs

/-! Put the two smallest pair unions in the certified short lists.
Only relative positions matter, so just one group element is needed. -/
namespace FP.Table.Residual.PairUnion
open Uniform Ties Moves FP.Table.Residual.Tree FP.Table.Count FP.Table.Prime Finset
variable {p : ℕ} [Fact p.Prime]
local notation "V" => Blocks.Label (ZMod p)
local notation "C" => Packing.code (bits p)

def population (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => population m i + (m.testBit i).toNat

def evaluate (f : ℕ → ℤ) (n u v a b : ℕ) : Bool :=
  let x := u &&& v
  let k := population x n
  if 2*k ≤ a ∧ 2*(a+b) ≤ n + 2*k then
    let y := Tree.erase u v
    let z := Tree.erase v u
    decide (f (u ||| v) + f x + f y + f z ≤ f u + f v + f (y ||| z))
  else true

def run (d : Data) (f : ℕ → ℤ) (u v : ℕ × ℕ) (j : ℕ) :=
  evaluate f d.n u.1 (imageBits (d.row j) v.1 d.n) u.2 v.2

def All (d : Data) (f : ℕ → ℤ) (keep : List (ℕ × ℕ)) :=
  ∀ u ∈ keep, ∀ v ∈ keep, u.2 ≤ v.2 → u.2 + 2*v.2 ≤ d.n →
    ∀ j < d.num, run d f u v j = true

theorem pop_code {d : Data} (v : d.Verified p) (X : Mask V) :
    population (C X) d.n = countLabels X := by
  have h (k : ℕ) : population (C X) k = ∑ j ∈ range k, ((C X).testBit j).toNat := by
    induction k with
    | zero => simp [population]
    | succ k ih => rw [population,ih,sum_range_succ]
  rw [h]
  symm
  exact sum_bij (fun x _ => pos x) (fun x _ => mem_range.mpr (v.len ▸ pos_lt x))
    (fun _ _ _ _ he => pos_inj he)
    (fun j hj => by
      rw [mem_range,v.len] at hj
      obtain ⟨x,rfl⟩ := pos_onto j (p:=p) hj
      exact ⟨x,mem_univ _,rfl⟩)
    (fun x _ => by rw [Sq.code_bit])

theorem meet_code (X Y : Mask V) : C (meet X Y) = C X &&& C Y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 2*(p+1)
  · obtain ⟨x,rfl⟩ := pos_onto (p:=p) i hi
    rw [Sq.code_bit,Sq.code_bit,Sq.code_bit]
    rfl
  rw [above _ (by omega),above _ (by omega)]
  rfl

end FP.Table.Residual.PairUnion
