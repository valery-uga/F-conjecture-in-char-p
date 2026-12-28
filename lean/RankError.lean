import RankInitial

/-!
Reduction of the lifted error column to a homogeneous column of degree 13.
The coefficient ring has 9 = 0 and both the reduction kernel and the
annihilator of 3 are 3 times the ring. No multiplicative choice of lifts
is needed.
-/
noncomputable section
namespace FP.Rank

variable {K O : Type*} [Field K] [CommRing O]

structure Lift (K O : Type*) [Field K] [CommRing O] where
  red : O →+* K
  lift : K → O
  section_eq : ∀ x, red (lift x) = x
  nine : (9 : O) = 0
  div : ∀ x, red x = 0 → ∃ y, x = 3 * y
  ann : ∀ x, 3 * x = 0 → red x = 0

def liftedNumerator (A : Lift K O) (r : Point K) :=
  (A.lift (time r) - A.lift (label r)) *
    ((A.lift (time r))^3 - (A.lift (label r))^3)^4 - A.lift (sign r)

def IsError (A : Lift K O) (err : Raw K) : Prop :=
  ∀ r, liftedNumerator A r = 3 * A.lift (err r)

theorem Lift.cubes (A : Lift K O) {x y : O} (eq : A.red x = A.red y) : x^3 = y^3 := by
  obtain ⟨c, h⟩ := A.div (x-y) (by rw [map_sub, eq, sub_self])
  rw [sub_eq_iff_eq_add.mp h]
  linear_combination (3*c^3 + 3*c^2*y + c*y^2) * A.nine

theorem Lift.unique (A : Lift K O) {x y : O} (eq : 3 * x = 3 * y) : A.red x = A.red y := by
  have e := A.ann (x-y) (by rw [mul_sub, eq, sub_self])
  rwa [map_sub, sub_eq_zero] at e

private theorem expand (n : (9 : O) = 0) (h a b : O) :
    (h^3+3*a) * (h^9+3*b)^4 = h^39 + 3 * (a*h^36 + b*h^30) := by
  have e : (h^9 + 3*b)^4 = h^36 + 3*b*h^27 := by
    linear_combination (b*h^27 + 6*b^2*h^18 + 12*b^3*h^9 + 9*b^4) * n
  rw [e]
  linear_combination a*b*h^27 * n

theorem cubic_numerator (A : Lift K O) (x y X Y ex ey : O)
    (hx : x - X^3 = 3 * ex) (hy : y - Y^3 = 3 * ey) (p : (3 : K) = 0) :
    (x-y)*(x^3-y^3)^4 =
      (X-Y)^39 + 3 * ((X*Y*(X-Y) + ex - ey)*(X-Y)^36 + (x*y*(x-y))*(X-Y)^30) := by
  have e : x-y = (X-Y)^3 + 3*(X*Y*(X-Y) + ex - ey) := by
    linear_combination hx - hy
  have ce : (x-y)^3 = ((X-Y)^3)^3 := by
    apply A.cubes
    rw [e, map_add, map_mul, map_ofNat, p, zero_mul, add_zero]
  have d : x^3-y^3 = (X-Y)^9 + 3*(x*y*(x-y)) := by
    rw [show (X-Y)^9 = ((X-Y)^3)^3 by ring, ← ce]
    ring
  exact (congrArg₂ (fun s t : O => s*t^4) e d).trans (expand A.nine _ _ _)

variable [Fintype K]

theorem Lift.cube_adjust (A : Lift K O) (size : Fintype.card K = 27) :
    ∃ a : K → O, ∀ x, A.lift x - (A.lift (x^9))^3 = 3 * a x := by
  have ex (x : K) := A.div (A.lift x - (A.lift (x^9))^3) (by
    rw [map_sub, map_pow, A.section_eq, A.section_eq, ← pow_mul, show 9*3 = Fintype.card K by omega,
      FiniteField.pow_card, sub_self])
  exact Classical.axiomOfChoice ex

omit [Fintype K] in
theorem Lift.sign_adjust (A : Lift K O) :
    ∃ b : K → O, ∀ s, s = 1 ∨ s = -1 → (A.lift s)^3 - A.lift s = 3 * b s := by
  have ex (s : K) : ∃ y, s = 1 ∨ s = -1 → (A.lift s)^3 - A.lift s = 3 * y := by
    by_cases h : s = 1 ∨ s = -1
    · obtain ⟨y, hy⟩ := A.div ((A.lift s)^3 - A.lift s) (by
        rw [map_sub, map_pow, A.section_eq]
        rcases h with rfl | rfl <;> ring)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun hh => (h hh).elim⟩
  exact Classical.axiomOfChoice ex


omit [Fintype K] in
theorem Lift.error_exists (A : Lift K O) (p : (3 : K) = 0) :
    ∃ err, IsError A err := by
  have ex (r : Point K) : ∃ e, liftedNumerator A r = 3 * A.lift e := by
    have red : A.red (liftedNumerator A r) = 0 := by
      have cube (x y : K) : x^3-y^3 = (x-y)^3 := by linear_combination (x^2*y - x*y^2)*p
      simp only [liftedNumerator, map_sub, map_mul, map_pow, A.section_eq, cube, gap_eq, sign]
      ring
    obtain ⟨e, he⟩ := A.div _ red
    use A.red e
    obtain ⟨c, hc⟩ := A.div (e - A.lift (A.red e)) (by rw [map_sub, A.section_eq, sub_self])
    rw [he]
    linear_combination 3 * hc + c * A.nine
  exact Classical.axiomOfChoice ex

end FP.Rank
