import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Field.Basic

/-! §3.3. Binary quadratics have coordinates (a,b,c) with middle term bxy.
The resultant convention is the determinant of the 4 by 4 Sylvester matrix. -/
namespace FP.Pencil
variable {R : Type} [CommRing R]

structure Quad (R : Type) where
  a : R
  b : R
  c : R

def combine (u v : Quad R) (x y : R) : Quad R :=
  ⟨x*u.a+y*v.a, x*u.b+y*v.b, x*u.c+y*v.c⟩

def disc (u : Quad R) : R := u.b^2 - 4*u.a*u.c
def res (u v : Quad R) : R :=
  (u.a*v.c-u.c*v.a)^2 - (u.a*v.b-u.b*v.a)*(u.b*v.c-u.c*v.b)
def form (u v : Quad R) : Quad R :=
  ⟨disc u, 2*u.b*v.b-4*(u.a*v.c+u.c*v.a), disc v⟩
def value (u : Quad R) (x y : R) := u.a*x^2+u.b*x*y+u.c*y^2

theorem pencil_disc (u v : Quad R) (x y : R) :
    disc (combine u v x y) = value (form u v) x y := by
  simp only [combine, value, form, disc]
  ring

theorem square (m x y s t : R) :
    disc (⟨m*x*s,m*(x*t+y*s),m*y*t⟩ : Quad R) = (m*(x*t-y*s))^2 := by
  simp only [disc]
  ring

theorem discriminant (u v : Quad R) : disc (form u v) = 16*res u v := by
  simp only [form, disc, res]
  ring

theorem pencil_resultant (u v : Quad R) (x y s t : R) :
    res (combine u v x y) (combine u v s t) = (x*t-y*s)^2 * res u v := by
  have minor (a b c d : R) :
      (x*a+y*b)*(s*c+t*d) - (x*c+y*d)*(s*a+t*b) = (x*t-y*s)*(a*d-c*b) := by ring
  simp only [res, combine, minor]
  ring

theorem cross_ratio (u v : Quad R) (a b c d e f g h : R) :
    res (combine u v a b) (combine u v c d) * res (combine u v e f) (combine u v g h) *
    ((a*f-b*e)*(c*h-d*g))^2 =
    res (combine u v a b) (combine u v e f) * res (combine u v c d) (combine u v g h) *
    ((a*d-b*c)*(e*h-f*g))^2 := by
  simp only [pencil_resultant]
  ring

theorem interpolation [IsDomain R] (u : Quad R) (a b c d e f : R)
    (ac : a*d-b*c ≠ 0) (ae : a*f-b*e ≠ 0) (ce : c*f-d*e ≠ 0)
    (hu : value u a b = 0) (hv : value u c d = 0) (hw : value u e f = 0) :
    u.a = 0 ∧ u.b = 0 ∧ u.c = 0 := by
  have det := mul_ne_zero (mul_ne_zero ac ae) ce
  have elim (x : R) (hx : (a*d-b*c)*(a*f-b*e)*(c*f-d*e)*x = 0) : x = 0 :=
    (mul_eq_zero.mp hx).resolve_left det
  unfold value at hu hv hw
  refine ⟨elim _ ?_, elim _ ?_, elim _ ?_⟩
  · linear_combination d*f*(c*f-d*e)*hu - b*f*(a*f-b*e)*hv + b*d*(a*d-b*c)*hw
  · linear_combination -(c^2*f^2-d^2*e^2)*hu + (a^2*f^2-b^2*e^2)*hv - (a^2*d^2-b^2*c^2)*hw
  · linear_combination c*e*(c*f-d*e)*hu - a*e*(a*f-b*e)*hv + a*c*(a*d-b*c)*hw

theorem conjugates [IsDomain R] (x y u v : R) (s : x+y=u+v) (p : x*y=u*v) :
    x=u ∨ x=v := by
  have h : (x-u)*(x-v) = 0 := by linear_combination x*s-p
  simpa only [mul_eq_zero, sub_eq_zero] using h

theorem distinguish [IsDomain R] (x y r : R) (two : (2:R) ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (pos : r*x=x) (neg : r*y= -y) : False := by
  have hr := mul_right_cancel₀ hx (pos.trans (one_mul x).symm)
  rw [hr, one_mul] at neg
  have : 2*y = 0 := by linear_combination neg
  exact mul_ne_zero two hy this

theorem common_root [IsDomain R] (u v : Quad R) (x : R)
    (hu : value u x 1 = 0) (hv : value v x 1 = 0) : res u v = 0 := by
  have cu : u.c = -u.a*x^2-u.b*x := by
    unfold value at hu
    linear_combination hu
  have cv : v.c = -v.a*x^2-v.b*x := by
    unfold value at hv
    linear_combination hv
  rw [res, cu, cv]
  ring

theorem contact_degree (e k : ℤ) (he : 0 < e) (hk : 4 ≤ k) :
    0 < 2*(4*e*k-3*(2*e)-3*(e*(k-1))) := by nlinarith

end FP.Pencil
