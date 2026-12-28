import Mathlib.Algebra.IsPrimePow
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-! Numerical implications in §§1–2. A curve is a test morphism, allowed
to be constant. No statements of existence of special divisors are postulated. -/
namespace FP.Numerical
structure Space where
  Divisor : Type
  Curve : Type
  degree : Divisor → Curve → ℚ
  IsF : Curve → Prop
  Constant : Curve → Prop
  degree_constant : ∀ D f, Constant f → degree D f = 0

namespace Space
variable (X Y : Space)

def FNef (D : X.Divisor) : Prop := ∀ F, X.IsF F → 0 ≤ X.degree D F
def Nef (D : X.Divisor) : Prop := ∀ f, 0 ≤ X.degree D f
def FConjecture : Prop := ∀ D, X.FNef D → X.Nef D
def AtDegree (t : ℚ) : Prop := ∃ D f, X.FNef D ∧ X.degree D f = t

theorem negative {D : X.Divisor} {f : X.Curve} (h : X.FNef D) (neg : X.degree D f < 0) :
    ¬ X.Constant f ∧ ¬ X.Nef D ∧ ¬ X.FConjecture := by
  refine ⟨fun hc => (ne_of_lt neg) (X.degree_constant D f hc),
    fun hn => (not_lt.mpr (hn f)) neg, ?_⟩
  exact fun fc => (not_lt.mpr (fc D h f)) neg

structure Forget where
  pull : X.Divisor → Y.Divisor
  push : Y.Curve → X.Curve
  tail : X.Curve → Y.Curve
  section_eq : ∀ f, push (tail f) = f
  projection : ∀ D g, Y.degree (pull D) g = X.degree D (push g)
  flags : ∀ F, Y.IsF F → X.Constant (push F) ∨ X.IsF (push F)

theorem moreMarks (π : Forget X Y) {t : ℚ} (w : X.AtDegree t) : Y.AtDegree t := by
  obtain ⟨D, f, hn, hf⟩ := w
  refine ⟨π.pull D, π.tail f, ?_, by rw [π.projection, π.section_eq, hf]⟩
  intro F hF
  rw [π.projection]
  rcases π.flags F hF with hc | h
  · exact le_of_eq (X.degree_constant D _ hc).symm
  · exact hn _ h

theorem fails {t : ℚ} (d : X.AtDegree t) (ht : t < 0) : ¬ X.FConjecture := by
  obtain ⟨D, f, hn, hf⟩ := d
  exact (X.negative hn (hf.trans_lt ht)).2.2

end Space

theorem oddOrders {q : ℕ} (pp : IsPrimePow q) (odd : q % 2 = 1) (lower : 11 ≤ q) :
    (25 < q ∨ q = 19 ∨ q = 23) ∨ (q = 25 ∨ q = 17) ∨ (q = 13 ∨ q = 11) := by
  have h15 : q ≠ 15 := by
    rintro rfl
    rw [isPrimePow_nat_iff_bounded_log_minFac] at pp
    norm_num at pp
    exact (by decide : ¬ ∃ k : ℕ, k ≤ Nat.log 2 15 ∧ 0 < k ∧ 15 = 3^k) pp
  have h21 : q ≠ 21 := by
    rintro rfl
    rw [isPrimePow_nat_iff_bounded_log_minFac] at pp
    norm_num at pp
    exact (by decide : ¬ ∃ k : ℕ, k ≤ Nat.log 2 21 ∧ 0 < k ∧ 21 = 3^k) pp
  omega

/- M p n denotes the space with n labels over the algebraic closure in characteristic p. -/
variable (M : ℕ → ℕ → Space)
def Fails (p n : ℕ) := 4 ≤ n ∧ ¬ (M p n).FConjecture

noncomputable def firstFailure (p : ℕ) (h : ∃ n, Fails M p n) : ℕ := by
  classical
  exact Nat.find h

def Bound (p n : ℕ) := ∃ h : ∃ t, Fails M p t, firstFailure M p h ≤ n

theorem bound {p n : ℕ} {t : ℚ} (hn : 4 ≤ n) (d : (M p n).AtDegree t) (ht : t < 0) :
    Bound M p n := by
  classical
  have bad : Fails M p n := ⟨hn, (M p n).fails d ht⟩
  exact ⟨⟨n, bad⟩, Nat.find_min' _ bad⟩

/-- Corollary 1.3 as an implication from the base-changed witnesses of 1.1 and 1.2. -/
theorem corollary
    (two : (M 2 33).AtDegree (-2))
    (three : (M 3 28).AtDegree (-4248000))
    (five : (M 5 40).AtDegree (-96))
    (seven : (M 7 17).AtDegree (-1))
    (odd : ∀ p : ℕ, p.Prime → 11 ≤ p →
      (M p (2*(p+1))).AtDegree (-2*((p : ℚ)+1))) :
    Bound M 2 33 ∧ Bound M 3 28 ∧ Bound M 5 40 ∧ Bound M 7 17 ∧
    ∀ p : ℕ, p.Prime → 11 ≤ p → Bound M p (2*(p+1)) := by
  refine ⟨bound M (by decide) two (by decide), bound M (by decide) three (by decide),
    bound M (by decide) five (by decide), bound M (by decide) seven (by decide), ?_⟩
  intro p prime hp
  exact bound M (by omega) (odd p prime hp) (by linarith [Nat.cast_nonneg (α := ℚ) p])

end FP.Numerical
