import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sections 2, 3 and 7. The geometric input to the contact formula consists of the
boundary multiplicities and the self-intersections of the marked sections.
The collision index is independent of the set of labels, so repeated contacts count. -/
namespace FP.Intersection
open Finset
variable {V P : Type} [DecidableEq V]
abbrev Height (V : Type) := Finset V → ℚ

def fDegree (h : Height V) (A B C D : Finset V) : ℚ :=
  h (A ∪ B) + h (A ∪ C) + h (A ∪ D) - (h A + h B + h C + h D)

theorem fTest [Fintype V] (h : Height V) (sym : ∀ X, h X = h (univ \ X))
    (A B C D : Finset V) (complement : univ \ (A ∪ D) = B ∪ C) :
    0 ≤ fDegree h A B C D ↔ h A + h B + h C + h D ≤ h (A ∪ B) + h (A ∪ C) + h (B ∪ C) := by
  unfold fDegree
  rw [sym (A ∪ D), complement, sub_nonneg]

theorem missingStar (g : Height V) (A B C : Finset V) :
    0 ≤ -g (A ∪ B) - g (A ∪ C) - g (B ∪ C) - (-g A - g B - g C - g (A ∪ B ∪ C)) ↔
    0 ≤ g (A ∪ B ∪ C) + g A + g B + g C - g (A ∪ B) - g (A ∪ C) - g (B ∪ C) := by
  constructor <;> intro h <;> linarith

variable [Fintype V] [Fintype P]
def multiplicity (Y : P → Finset V) (i : V) : ℚ :=
  ∑ p, if i ∈ Y p then (1 : ℚ) else 0

def liftedDegree (h : Height V) (Y : P → Finset V) (d : ℚ) :=
  (∑ p, h (Y p)) - ∑ i, h {i} * (multiplicity Y i - d)

theorem incidenceSum (h : Height V) (Y : P → Finset V) :
    (∑ i, h {i} * multiplicity Y i) = ∑ p, ∑ i ∈ Y p, h {i} := by
  simp only [multiplicity, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  simp

theorem contacts (h : Height V) (Y : P → Finset V) (d : ℚ) :
    liftedDegree h Y d = d * (∑ i, h {i}) +
      ∑ p, (h (Y p) - ∑ i ∈ Y p, h {i}) := by
  unfold liftedDegree
  simp only [mul_sub, sum_sub_distrib, incidenceSum, ← sum_mul]
  ring

theorem pairedDegree (h : Height V) (Y : P → Finset V) (q d : ℚ)
    (inc : ∀ i, multiplicity Y i = q + d) :
    liftedDegree h Y d = (∑ p, h (Y p)) - q * ∑ i, h {i} := by
  simp [liftedDegree, inc, mul_sum, mul_comm]

omit [DecidableEq V] in
theorem uniformDegree {Z : Type} [Fintype Z] (h : Height V)
    (pos neg pair : Z → Finset V) (q d M : ℚ)
    (n : (Fintype.card V : ℚ) = 2*(q+1)) (z : (Fintype.card Z : ℚ) = q+1)
    (odd : q = 2*d+1) (singles : ∀ i, h {i} = M)
    (blocks : ∀ i, h (pos i) = (d+1)*M-1 ∧ h (neg i) = (d+1)*M-1)
    (zeros : ∀ i, h (pair i) = 2*M) :
    (∑ i, (h (pos i) + h (neg i) + d * h (pair i))) - q * ∑ i, h {i} = -2*(q+1) := by
  simp only [fun i => (blocks i).1, fun i => (blocks i).2, singles, zeros, sum_const,
    card_univ, nsmul_eq_mul, n, z, odd]
  ring

theorem shift (a b c d ab ac bc r : ℤ) :
    (a-r) + (b-r) + (c-r) + (d-r) - (ab-r) - (ac-r) - (bc-r) =
    a+b+c+d-ab-ac-bc-r := by ring

/- Pullback arithmetic from the displayed incidence and coefficient tables.
These are checks of arithmetic, not of the tables themselves. -/
theorem degreeTwo : (32*6+16*4-32*8-2 : ℤ) = -2 := by decide

theorem degreeThree :
    (54*(2633951730-32000)-378*(373573210-32000)-12*(86476670-32000) : ℤ) =
      -4248000 := by decide

theorem degreeFive :
    (48*14053+4*14029+14*12*(2*1081)-28*25*1081-12*13*(2*1081) : ℤ) = -96 := by
  decide

theorem degreeSeven : (3*37-16*7 : ℤ) = -1 := by decide

theorem degreeTables :
    (24*215+12*5*72-11*24*36 : ℤ) = -24 ∧
    (28*125+14*6*36-13*28*18 : ℤ) = -28 := by decide

theorem scales :
    3*(1+1300*4003) = 15611703 ∧
    3*(1+612*(10^8+3)+4896*10^4) = 183746885511 := by decide

end FP.Intersection
