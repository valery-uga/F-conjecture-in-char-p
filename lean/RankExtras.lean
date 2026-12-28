import RankInitial

/-!
Polynomial parts of t⁻ᵈ xᵢ(t)². The identity (X−a)²⁶ = (X²⁷−a²⁷)/(X−a)
in characteristic three permits a direct calculation of these eleven columns.
-/
noncomputable section
namespace FP.Rank

open Polynomial Module

variable {K : Type*} [Field K]

def geom (a : K) : ℕ → K[X]
| 0 => 0
| n+1 => X * geom a n + C (a^n)

theorem geom_mul (a : K) (n : ℕ) :
    (X - C a) * geom a n = X^n - C (a^n) := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, pow_succ, pow_succ, map_mul]
    linear_combination X * ih

theorem geom_shift (a : K) (m d k : ℕ) :
    (geom a (m+d)).coeff (k+d) = (geom a m).coeff k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, geom, coeff_add, coeff_X_mul, ih, coeff_C]
    simp

private theorem cube_sub {R : Type*} [CommRing R] (p : (3 : R) = 0) (x y : R) :
    (x-y)^3 = x^3 - y^3 := by linear_combination (-x^2*y+x*y^2) * p

theorem geom27 (p : (3 : K) = 0) (a : K) : (X - C a)^26 = geom a 27 := by
  have pp : (3 : K[X]) = 0 := by
    have h := congrArg (C : K →+* K[X]) p
    rw [map_ofNat, map_zero] at h
    exact h
  apply mul_left_cancel₀ (X_sub_C_ne_zero a)
  rw [geom_mul, ← pow_succ', show (26 + 1 : ℕ) = 3 * 3 * 3 by decide,
    pow_mul, pow_mul, cube_sub pp, cube_sub pp, cube_sub pp, ← pow_mul, ← pow_mul,
    ← pow_mul, ← pow_mul, ← map_pow]

def square (i : K) : K[X] := ((X - C i)^13 - X^13)^2

def polynomialPart (i : K) (d : ℕ) : K[X] :=
  geom i (27-d) - C (2 : K) * (X - C i)^13 * X^(13-d) + X^(26-d)

/-- Coefficient k is exactly coefficient k+d in the original square. -/
theorem part_coeff (p : (3 : K) = 0) (i : K) (d : ℕ) (hd : d ≤ 13) (k : ℕ) :
    (polynomialPart i d).coeff k = (square i).coeff (k+d) := by
  have sq : square i =
      geom i 27 - C (2 : K) * (X - C i)^13 * X^13 + X^26 := by
    have ident (x y : K[X]) : (x^13 - y^13)^2 = x^26 - 2*x^13*y^13 + y^26 := by ring
    rw [square, ← geom27 p i, map_ofNat, ident]
  have offset (r : K[X]) (n : ℕ) (h : d ≤ n) :
      (r * X^n).coeff (k+d) = (r * X^(n-d)).coeff k := by
    have e : r * X^n = r * X^(n-d) * X^d := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]
    rw [e, coeff_mul_X_pow]
  have gs := geom_shift i (27-d) d k
  rw [Nat.sub_add_cancel (show d ≤ 27 by omega)] at gs
  rw [polynomialPart, sq, coeff_add, coeff_sub, coeff_add, coeff_sub, gs, offset _ 13 hd,
    coeff_X_pow, coeff_X_pow]
  split_ifs <;> first | rfl | omega

def Q (K : Type*) [Field K] (d : ℕ) : Raw K :=
  fun r => (polynomialPart (label r) d).eval (time r)

theorem geom_eval (d : ℕ) (hd : d ≤ 11) (r : Point K) :
    (geom (label r) (27-d)).eval (time r) = liftedExtra K d r := by
  have e := congrArg (eval (time r)) (geom_mul (label r) (27-d))
  simp only [eval_mul, eval_sub, eval_C, eval_X, eval_pow, gap_eq] at e
  apply mul_left_cancel₀ (gap_ne r)
  rw [e, time, label, mul_pow, mul_pow, liftedExtra]
  have gapn : gap r * gap r ^ (26-d) = gap r ^ (27-d) := by
    rw [← pow_succ', show 26 - d + 1 = 27 - d by omega]
  rw [← mul_assoc, gapn]
  ring

theorem Q_formula (d : ℕ) (hd : d ≤ 11) :
    Q K d = liftedExtra K d + (fun r =>
      time r ^ (26-d) - 2 * sign r * time r ^ (13-d)) := by
  ext r
  simp only [Q, polynomialPart, eval_add, eval_sub, eval_mul, eval_C, eval_pow,
    eval_X, gap_eq, geom_eval d hd, Pi.add_apply, sign]
  ring

theorem Q_iff {S : Submodule K (Raw K)} (h : Covers S) (d : ℕ) (hd : d ≤ 11) :
    Q K d ∈ S ↔ liftedExtra K d ∈ S := by
  rw [Q_formula d hd]
  apply S.add_mem_iff_left
  simpa only [pow_zero, mul_one] using
    h.directions (fun x y => x^(26-d) - 2 * y * x^(13-d)) 0 (by decide)

variable [Fintype K] [DecidableEq K]

def original (K : Type*) [Field K] [DecidableEq K] : Submodule K (Raw K) :=
  firstSpace K ⊔ Submodule.span K {v | ∃ d, 1 ≤ d ∧ d ≤ 11 ∧ v = Q K d}

omit [Fintype K] in
theorem original_le (S : Submodule K (Raw K)) :
    original K ≤ S ↔ firstSpace K ≤ S ∧ ∀ d, 1 ≤ d → d ≤ 11 → Q K d ∈ S := by
  rw [original, sup_le_iff, Submodule.span_le]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a, fun d lo hi => b ⟨d, lo, hi, rfl⟩⟩
  · rintro ⟨a,b⟩
    refine ⟨a, ?_⟩
    rintro _ ⟨d, lo, hi, rfl⟩
    exact b d lo hi

theorem all_eq (p : (3 : K) = 0) (size : Fintype.card K = 27) :
    original K = assembled K rows 26 := by
  have test (S : Submodule K (Raw K)) : original K ≤ S ↔ assembled K rows 26 ≤ S := by
    rw [original_le, with_extras p, covers_iff size, initial_covers p size]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨a, fun d lo hi => (Q_iff a d hi).mp (b d lo hi)⟩
    · rintro ⟨a,b⟩
      exact ⟨a, fun d lo hi => (Q_iff a d hi).mpr (b d lo hi)⟩
  exact le_antisymm ((test _).mpr le_rfl) ((test _).mp le_rfl)

end FP.Rank
