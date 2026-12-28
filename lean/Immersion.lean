import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebra of §3.2–3.3. Projective transformation equations are cross-multiplied.
The field K can be the algebraic closure. -/
namespace FP.Immersion
open Polynomial
variable {K I : Type} [Field K] [Fintype I]

theorem two_cancel (h2 : (2 : K) ≠ 0) {a : K} (ha : 2*a = 0) : a = 0 :=
  (mul_eq_zero.mp ha).resolve_left h2

theorem mobius (h2 : (2 : K) ≠ 0) (a b c e : K)
    (one : a+b=c+e) (minus : -a+b = -(-c+e)) :
    a=e ∧ b=c := by
  constructor <;> apply sub_eq_zero.mp <;> apply two_cancel h2
  · linear_combination one - minus
  · linear_combination one + minus

theorem opposite (h2 : (2 : K) ≠ 0) (a b x y : K)
    (pos : a*x+b=y*(b*x+a)) (neg : a*(-x)+b=(-y)*(b*(-x)+a)) :
    a*(x-y) = 0 ∧ b*(x*y-1) = 0 := by
  constructor <;> apply two_cancel h2
  · linear_combination pos - neg
  · linear_combination -pos - neg

theorem interior_injective (h2 : (2 : K) ≠ 0)
    {d : ℕ} (hd : d ≠ 0) (hq : 2*d < Fintype.card I)
    (s : I → K) (injective : Function.Injective s)
    (t u a b c e : K) (det : a*e-b*c ≠ 0)
    (one : a+b=c+e) (minus : -a+b = -(-c+e))
    (pos : ∀ i, a*(t-s i)^d + b = (u-s i)^d * (c*(t-s i)^d+e))
    (neg : ∀ i, a*(-(t-s i)^d) + b = (-(u-s i)^d) * (c*(-(t-s i)^d)+e)) :
    t = u := by
  have eqs := mobius h2 a b c e one minus
  rw [← eqs.1, ← eqs.2] at det pos neg
  have either := fun i => opposite h2 a b _ _ (pos i) (neg i)
  have bound (x : K) : ((C x - X)^d).natDegree ≤ d := by
    have dx : (C x - X).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    rw [natDegree_pow]
    simpa using Nat.mul_le_mul_left d dx
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by intro hb; simp [ha, hb] at det
    have inv (i : I) := sub_eq_zero.mp ((mul_eq_zero.mp (either i).2).resolve_left hb)
    have pol : (C t - X)^d * (C u - X)^d = (1 : K[X]) := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ injective
      · intro i
        simpa using inv i
      · apply max_lt
        · exact lt_of_le_of_lt (natDegree_mul_le.trans (add_le_add (bound t) (bound u))) (by omega)
        · simp; omega
    have := congrArg (eval t) pol
    simp [zero_pow hd] at this
  · have same (i : I) := sub_eq_zero.mp ((mul_eq_zero.mp (either i).1).resolve_left ha)
    have pol : (C t - X)^d = (C u - X)^d := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ injective
      · intro i
        simpa using same i
      · exact lt_of_le_of_lt (max_le (bound t) (bound u)) (by omega)
    have v := congrArg (eval t) pol
    simp only [eval_pow, eval_sub, eval_C, eval_X, sub_self, zero_pow hd] at v
    exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero v.symm)).symm

theorem interior_tangent (h2 : (2 : K) ≠ 0) (a b c x v : K) (hv : v ≠ 0)
    (one : a+b+c=0) (minus : a-b+c=0)
    (pos : a+b*x+c*x^2=v) (neg : a+b*(-x)+c*(-x)^2= -v) : False := by
  have hb : b = 0 := by apply two_cancel h2; linear_combination one - minus
  apply hv
  apply two_cancel h2
  linear_combination neg - pos + 2*x*hb

theorem genus_one_copy (r m k : ℤ) (hr : 1 ≤ r) (hm : 8 ≤ m) (hk : 0 < k)
    (genus : 0 ≤ 2*(1-r)+r*(r-1)*(-2-(m-6)*k)) : r = 1 := by
  have hn : 0 ≤ r*(r-1) := by nlinarith
  have hc : -2-(m-6)*k < 0 := by nlinarith
  linarith [mul_nonpos_of_nonneg_of_nonpos hn (le_of_lt hc)]

theorem resultant (m k : ℤ) (hm : 8 ≤ m) (hk : 0 < k)
    (zeros : m*k ≤ 8*k-4) : False := by nlinarith

end FP.Immersion
