import TableResidualGeometry
import TableResidualSupport
/-! At order 11 the middle difference is too small to support
a correction except for a single orbit. No placement of the
nested centers is feasible on that orbit. -/
namespace FP.Table.Residual
open Uniform Uniform.Odd Ties Blocks FP.Table.Count Moves Lookup Final FP.Table.Prime Digits Finset
variable {p : ℕ} [Fact p.Prime]
local notation "L" => Label (ZMod p)
def budget (p : ℕ) (i : Bool) := ((if i then p+2 else p)-(p/2+1))/2

def possible (R : Mask L) (y : L) (i j : Bool) :=
  (i = false ∨ j = true) ∧ countLabels (meet R (good y i)) ≤ budget p i ∧
  countLabels (minus R (good y j)) ≤ budget p (!j)
instance (R : Mask L) (y : L) (i j : Bool) : Decidable (possible R y i j) := by
  unfold possible;infer_instance

theorem possible_of {R : Mask L} {i j : Bool} {y : L} {A X : Mask L}
    (hij : i = false ∨ j = true)
    (h₁ : countLabels (minus (good y i) A) ≤ budget p i)
    (h₂ : countLabels (minus X (good y j)) ≤ ((if j then p else p+2)-(p/2+1))/2)
    (hr : minus X A = R) : possible R y i j := by
  subst R
  have hh := restricted (A:=A) (X:=X) (Z:=good y i) (W:=good y j)
  refine ⟨hij,(mono hh.1).trans h₁,(mono hh.2).trans ?_⟩
  cases j <;> exact h₂

omit [Fact p.Prime] in
theorem ad {A X : Mask L} : join A (opposite X) = opposite (minus X A) := by
  funext x
  cases hx : X x <;> cases ha : A x <;> simp [join,minus,opposite,ha,hx]

namespace Q11
open FP.Table.Count.P11
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private theorem enough : 7 ≤ Fintype.card (ZMod 11) := by rw [order11]; decide
local notation "E" => Odd.metric odd11 enough
local notation "T" => table11 (bits 11)
local notation "S" => system (ZMod 11)
local notation "H" => Metric.h E T

set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
theorem impossible : ∀ i j : Bool, ∀ y : Label (ZMod 11),
    ¬ possible (Data.rep d ⟨259,by decide⟩) y i j := by decide +kernel

theorem nested {i j : Bool} (hij : i = false ∨ j = true) {A X : Mask (Label (ZMod 11))}
    (ha : (E).At A ((S).N i)) (hx : (E).At X ((S).N j))
    {B : Mask (Label (ZMod 11))} (hb : sub B (minus X A)) :
    Loop.Global.Residual H A B (minus (minus X A) B) (opposite X) := by
  intro _ _ ht
  rw [ad,Metric.h_symm] at ht
  have hsize : countLabels (minus X A) ≤ 6 := by
    apply le_trans (bounds hij ha hx)
    split <;> decide
  have hk : (E).k = 6 := by simp [Odd.metric]
  have hpos := positive (show countLabels (minus X A) ≤ (E).k+1 from by omega) hb ht
  obtain ⟨σ,hw,r,hr,he⟩ := reach verify (by decide) (by decide +kernel) mass support11 hsize hpos
  simp [list11] at hr
  have h : r = ⟨259,by decide⟩ := Fin.ext hr
  subst r
  have sym : (S).Symmetry E T :=
    Moves.symmetry odd11 enough
      (invariant (bits 11) Gen 36 coeff11 (by decide) lo11 hi11)
  obtain ⟨y,h₁,h₂⟩ := after_move (by decide +kernel) sym ha hx hw
  exact (impossible i j y (possible_of (A := move σ A) (X := move σ X) hij h₁ h₂ he)).elim

#print axioms nested
end Q11
end FP.Table.Residual
