import TableResidual11
/-! Orbit heights used on the nontrivial nested cubes at order 13.
The minimum is checked against both cardinalities and every signed center. -/
namespace FP.Table.Residual.Q13
open Uniform Uniform.Odd Ties Blocks FP.Table.Count Moves Lookup Final FP.Table.Prime Digits
open FP.Table.Count.P13 Endpoint
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
theorem enough : 7 ≤ Fintype.card (ZMod 13) := by rw [order13]; decide
local notation "V" => Label (ZMod 13)
local notation "E" => Odd.metric odd13 enough
local notation "T" => table13 (bits 13)
local notation "S" => system (ZMod 13)
local notation "H" => Metric.h E T

theorem sym : (S).Symmetry E T :=
  Moves.symmetry odd13 enough
    (invariant (bits 13) Gen 18 coeff13 (by decide) lo13 hi13)

def point (a : ℕ) (x : V) := a.testBit (pos x)
def Minimum (X : Mask V) (m : ℕ) :=
  m ≤ countLabels X ∧ m ≤ countLabels (opposite X) ∧
  (∀ i : V, ∀ l : Bool, m ≤ 7+dist X (Endpoint.side i l)) ∧
  (m = countLabels X ∨ m = countLabels (opposite X) ∨
    ∃ i : V, ∃ l : Bool, m = 7+dist X (Endpoint.side i l))
instance (X : Mask V) (m : ℕ) : Decidable (Minimum X m) := by unfold Minimum; infer_instance

theorem minimum {X : Mask V} {m : ℕ} (h : Minimum X m) : (E).r X = m := by
  have hk : (E).k = 7 := by simp [Odd.metric]
  have ht : (-1 : ZMod 13) ≠ 1 := by decide +kernel
  apply le_antisymm
  · rcases h.2.2.2 with h₁|h₂|⟨i,l,he⟩
    · exact ((E).bound _).trans_eq h₁.symm
    · exact ((E).other_bound _).trans_eq h₂.symm
    have hh := (E).near X (sideAt i l) ((mem_center _).mpr ⟨i,l,rfl⟩)
    rwa [hk,side_eq odd13 ht,←he] at hh
  rcases (E).attains X with h₁|h₂|⟨Z,hz,he⟩
  · exact h.1.trans_eq h₁.symm
  · exact h.2.1.trans_eq h₂.symm
  obtain ⟨i,l,rfl⟩ := (mem_center _).mp hz
  apply le_trans _ he.ge
  rw [hk,side_eq odd13 ht]
  exact h.2.2.1 i l

theorem row (r : Fin d.rows) (m : ℕ) (v : ℤ)
    (h : Minimum (Data.rep d r) m) (cal : 18 * (m : ℤ) - coeff13 r = v) :
    H (Data.rep d r) = v := by
  rw [Metric.h,minimum h]
  change 18 * (m : ℤ) - coeff13 (rank (bits 13) Gen (Data.rep d r)) = _
  rw [at_rank verify (by decide) (by decide +kernel) mass]
  exact cal

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
theorem row14315 : H (Data.rep d ⟨14315,by decide⟩) = 230 :=
  row _ 13 _ (by decide +kernel) (by decide +kernel)

theorem row14323 : H (Data.rep d ⟨14323,by decide⟩) = 247 :=
  row _ 14 _ (by decide +kernel) (by decide +kernel)

theorem row15264 : H (Data.rep d ⟨15264,by decide⟩) = 213 :=
  row _ 12 _ (by decide +kernel) (by decide +kernel)

theorem row15276 : H (Data.rep d ⟨15276,by decide⟩) = 231 :=
  row _ 13 _ (by decide +kernel) (by decide +kernel)

theorem row18431 : H (Data.rep d ⟨18431,by decide⟩) = 177 :=
  row _ 10 _ (by decide +kernel) (by decide +kernel)

theorem row18493 : H (Data.rep d ⟨18493,by decide⟩) = 230 :=
  row _ 13 _ (by decide +kernel) (by decide +kernel)

theorem row19944 : H (Data.rep d ⟨19944,by decide⟩) = 231 :=
  row _ 13 _ (by decide +kernel) (by decide +kernel)

theorem row24915 : H (Data.rep d ⟨24915,by decide⟩) = 161 :=
  row _ 9 _ (by decide +kernel) (by decide +kernel)

theorem row24976 : H (Data.rep d ⟨24976,by decide⟩) = 214 :=
  row _ 12 _ (by decide +kernel) (by decide +kernel)

theorem row26549 : H (Data.rep d ⟨26549,by decide⟩) = 194 :=
  row _ 11 _ (by decide +kernel) (by decide +kernel)

theorem row27100 : H (Data.rep d ⟨27100,by decide⟩) = 178 :=
  row _ 10 _ (by decide +kernel) (by decide +kernel)

theorem row28001 : H (Data.rep d ⟨28001,by decide⟩) = 215 :=
  row _ 12 _ (by decide +kernel) (by decide +kernel)

theorem row29068 : H (Data.rep d ⟨29068,by decide⟩) = 230 :=
  row _ 13 _ (by decide +kernel) (by decide +kernel)

theorem row29128 : H (Data.rep d ⟨29128,by decide⟩) = 214 :=
  row _ 12 _ (by decide +kernel) (by decide +kernel)

theorem row29354 : H (Data.rep d ⟨29354,by decide⟩) = 230 :=
  row _ 13 _ (by decide +kernel) (by decide +kernel)

theorem row29386 : H (Data.rep d ⟨29386,by decide⟩) = 247 :=
  row _ 14 _ (by decide +kernel) (by decide +kernel)

theorem row29665 : H (Data.rep d ⟨29665,by decide⟩) = 197 :=
  row _ 11 _ (by decide +kernel) (by decide +kernel)

theorem row29707 : H (Data.rep d ⟨29707,by decide⟩) = 214 :=
  row _ 12 _ (by decide +kernel) (by decide +kernel)

theorem row29778 : H (Data.rep d ⟨29778,by decide⟩) = 214 :=
  row _ 12 _ (by decide +kernel) (by decide +kernel)

theorem row29902 : H (Data.rep d ⟨29902,by decide⟩) = 230 :=
  row _ 13 _ (by decide +kernel) (by decide +kernel)

theorem row29904 : H (Data.rep d ⟨29904,by decide⟩) = 230 :=
  row _ 13 _ (by decide +kernel) (by decide +kernel)

theorem row30259 : H (Data.rep d ⟨30259,by decide⟩) = 197 :=
  row _ 11 _ (by decide +kernel) (by decide +kernel)

theorem row30320 : H (Data.rep d ⟨30320,by decide⟩) = 143 :=
  row _ 8 _ (by decide +kernel) (by decide +kernel)

theorem row31285 : H (Data.rep d ⟨31285,by decide⟩) = 178 :=
  row _ 10 _ (by decide +kernel) (by decide +kernel)

theorem row31291 : H (Data.rep d ⟨31291,by decide⟩) = 161 :=
  row _ 9 _ (by decide +kernel) (by decide +kernel)

theorem row31372 : H (Data.rep d ⟨31372,by decide⟩) = 214 :=
  row _ 12 _ (by decide +kernel) (by decide +kernel)

theorem row31427 : H (Data.rep d ⟨31427,by decide⟩) = 214 :=
  row _ 12 _ (by decide +kernel) (by decide +kernel)

theorem row31728 : H (Data.rep d ⟨31728,by decide⟩) = 143 :=
  row _ 8 _ (by decide +kernel) (by decide +kernel)

end FP.Table.Residual.Q13
