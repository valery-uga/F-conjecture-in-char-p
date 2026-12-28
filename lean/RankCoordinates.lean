import RankGrades
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
Write j = z − i and u = z/j. This identifies the 702 triples with
K × Kˣ since the sign is j¹³. The two polynomial bases are powers of
i for functions of the label, and powers of z for functions of the point.
The factors 1 and j¹³ distinguish the two signs.
-/
noncomputable section
namespace FP.Rank

open Polynomial Module

variable {K : Type*} [Field K]

abbrev Point (K : Type*) [Field K] := K × Kˣ
def gap (r : Point K) : K := r.2
def time (r : Point K) := r.1 * gap r
def label (r : Point K) := (r.1 - 1) * gap r
def sign (r : Point K) := gap r ^ 13
theorem gap_eq (r : Point K) : time r - label r = gap r := by unfold time label; ring
theorem gap_ne (r : Point K) : gap r ≠ 0 := r.2.ne_zero

def coordinates : Point K ≃ {v : K × K // v.1 ≠ v.2} where
  toFun r := ⟨(time r, label r), sub_ne_zero.mp ((gap_eq r).symm ▸ gap_ne r)⟩
  invFun v := (v.val.1 / (v.val.1 - v.val.2), Units.mk0 _ (sub_ne_zero.mpr v.property))
  left_inv r := by
    simp only [gap_eq]
    apply Prod.ext
    · exact mul_div_cancel_right₀ _ (gap_ne r)
    · exact Units.ext rfl
  right_inv v := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact div_mul_cancel₀ _ (sub_ne_zero.mpr v.property)
    · change (v.val.1 / (v.val.1 - v.val.2) - 1) * (v.val.1 - v.val.2) = v.val.2
      rw [sub_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr v.property)]
      ring

theorem poly_append (x y : Vec) (u : K) :
    (poly K (x ++ y)).eval u = (poly K x).eval u + u^x.length * (poly K y).eval u := by
  induction x with
  | nil => simp [poly]
  | cons a x ih =>
    simp only [List.cons_append, poly, eval_add, eval_C, eval_mul, eval_X, ih, List.length_cons,
      pow_succ]
    ring

theorem poly_zeros (n : ℕ) : poly K (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, poly, ih]

theorem poly_mono (n : ℕ) (u : K) : (poly K (mono n)).eval u = u^n := by
  rw [mono, poly_append, poly_zeros]
  simp [poly]

theorem poly_series (p : (3 : K) = 0) (n : ℕ) (u : K) :
    (poly K (series n)).eval u = (u - 1)^n := by
  induction n with
  | zero => simp [series, poly]
  | succ n ih =>
    have two : (2 : K) = -1 := by linear_combination p
    rw [series]
    rw [poly_axpy p, eval_add, eval_mul, eval_C, ih, poly, eval_add, eval_C, eval_mul, eval_X, ih,
      Nat.cast_ofNat, two, Nat.cast_zero, pow_succ]
    ring

theorem poly_error (p : (3 : K) = 0) (u : K) :
    (poly K error).eval u = u^18 - u^9 + u^2 - u := by
  have two : (2 : K) = -1 := by linear_combination p
  simp only [error, poly_axpy p, eval_add, eval_mul, eval_C, poly_mono, Nat.cast_ofNat,
    Nat.cast_one, two]
  ring

theorem assembled_le (S : Submodule K (Raw K)) (A : ℕ → List Vec) (n : ℕ) :
    assembled K A n ≤ S ↔ ∀ d < n, ∀ v ∈ A d, row K d v ∈ S := by
  induction n with
  | zero => simp [assembled]
  | succ n ih =>
    rw [assembled, sup_le_iff, ih, space_le]
    constructor
    · rintro ⟨lo, hi⟩ d hd
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hd) with h | rfl
      · exact lo d h
      · exact hi
    · intro h
      exact ⟨fun d hd => h d (by omega), h n (by omega)⟩

def liftedExtra (K : Type*) [Field K] (d : ℕ) : Raw K :=
  fun r => gap r ^ (26 - d) * (r.1^(27 - d) - (r.1 - 1)^(27 - d))

def simplifiedError (K : Type*) [Field K] : Raw K :=
  fun r => gap r ^ 13 * (r.1^18 - r.1^9 + r.1^2 - r.1)

theorem extra_row (p : (3 : K) = 0) (d : ℕ) :
    row K (26 - d) (extra d) = liftedExtra K d := by
  have two : (2 : K) = -1 := by linear_combination p
  ext r
  simp only [row, homogeneous, liftedExtra, extra, poly_axpy p, eval_add, eval_mul, eval_C,
    poly_mono, poly_series p, Nat.cast_ofNat, two, gap]
  ring

theorem error_row (p : (3 : K) = 0) : row K 13 error = simplifiedError K := by
  ext r
  simp only [row, homogeneous, simplifiedError, poly_error p, gap]

theorem augmented_eq (p : (3 : K) = 0) :
    assembled K augmented 26 = assembled K rows 26 ⊔ (K ∙ simplifiedError K) := by
  apply le_antisymm
  · apply (assembled_le _ _ _).mpr
    intro d hd v hv
    unfold augmented at hv
    split at hv
    · rename_i e
      subst d
      rcases List.mem_cons.mp hv with rfl | h
      · rw [error_row p]
        exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · exact Submodule.mem_sup_left ((assembled_le _ _ _).mp le_rfl _ hd _ h)
    · exact Submodule.mem_sup_left ((assembled_le _ _ _).mp le_rfl _ hd _ hv)
  · rw [sup_le_iff, Submodule.span_singleton_le_iff_mem]
    constructor
    · apply (assembled_le _ _ _).mpr
      intro d hd v h
      apply (assembled_le _ _ _).mp le_rfl d hd v
      unfold augmented
      split
      · exact List.mem_cons_of_mem _ h
      · exact h
    · rw [← error_row p]
      exact (assembled_le _ _ _).mp le_rfl _ (by decide) error (by simp [augmented])

theorem with_extras (p : (3 : K) = 0) (S : Submodule K (Raw K)) :
    assembled K rows 26 ≤ S ↔ assembled K initial 26 ≤ S ∧
      ∀ d, 1 ≤ d → d ≤ 11 → liftedExtra K d ∈ S := by
  rw [assembled_le, assembled_le]
  constructor
  · intro h
    constructor
    · intro w hw v hv
      exact h w hw v (List.mem_append_left _ hv)
    · intro d d1 d2
      rw [← extra_row p]
      apply h (26-d) (by omega)
      apply List.mem_append_right
      apply List.mem_map.mpr
      exact ⟨d-1, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
        beq_iff_eq.mpr (by omega)⟩, by rw [Nat.sub_add_cancel d1]⟩
  · rintro ⟨h, e⟩ w hw v hv
    rcases List.mem_append.mp hv with h' | h'
    · exact h w hw v h'
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h'
    obtain ⟨hk, he⟩ := List.mem_filter.mp hk
    have lt := List.mem_range.mp hk
    have eq := beq_iff_eq.mp he
    rw [show w = 26 - (k + 1) by omega, extra_row p]
    exact e _ (by omega) (by omega)

variable [Fintype K]

theorem periodic (size : Fintype.card K = 27) (r : Point K) : gap r ^ 26 = 1 := by
  have h := FiniteField.pow_card_sub_one_eq_one _ (gap_ne r)
  rwa [size] at h

theorem signed (size : Fintype.card K = 27) (r : Point K) : sign r = 1 ∨ sign r = -1 := by
  rw [← sq_eq_one_iff, sign, ← pow_mul]
  exact periodic size r

theorem gap_mod (size : Fintype.card K = 27) (r : Point K) (n : ℕ) :
    gap r ^ (n % 26) = gap r ^ n := by
  have h : gap r ^ (n % 26 + 26 * (n / 26)) = gap r ^ (n % 26) := by
    rw [pow_add, pow_mul, periodic size r, one_pow, mul_one]
  rw [Nat.mod_add_div] at h
  exact h.symm

theorem poly_reduced (p : (3 : K) = 0) (size : Fintype.card K = 27) (v : Vec) (u : K) :
    (poly K (reduced v)).eval u = (poly K v).eval u := by
  have e := poly_append (v.take 27) (v.drop 27) u
  rw [List.take_append_drop] at e
  rw [reduced, poly_axpy p, eval_add, eval_mul, eval_C, Nat.cast_one, one_mul,
    poly, eval_add, eval_C, Nat.cast_zero, zero_add, eval_mul, eval_X, e]
  by_cases n : 27 ≤ v.length
  · have h := FiniteField.pow_card u
    rw [size] at h
    rw [List.length_take_of_le n, h, add_comm]
  · rw [List.drop_eq_nil_of_le (by omega : v.length ≤ 27)]
    simp [poly]

theorem base_row (p : (3 : K) = 0) (size : Fintype.card K = 27) (k t : ℕ) :
    row K ((k + t) % 26) (base k t) = fun r => label r ^ k * time r ^ t := by
  ext r
  change gap r ^ ((k + t) % 26) * (poly K (base k t)).eval r.1 = _
  rw [gap_mod size, base, poly_reduced p size, poly_append, poly_zeros, eval_zero,
    List.length_replicate, poly_series p, label, time, pow_add, mul_pow, mul_pow]
  ring

theorem den_row (size : Fintype.card K = 27) (k t : ℕ) :
    row K ((k + t) % 26) (mono k) = fun r => time r ^ k * gap r ^ t := by
  ext r
  change gap r ^ ((k + t) % 26) * (poly K (mono k)).eval r.1 = _
  rw [gap_mod size, poly_mono, pow_add, time, mul_pow]
  ring

theorem initial_le (p : (3 : K) = 0) (size : Fintype.card K = 27) (S : Submodule K (Raw K)) :
    assembled K initial 26 ≤ S ↔
      (∀ k < 27, ∀ t < 13, (fun r => label r ^ k * time r ^ t) ∈ S) ∧
      (∀ k < 27, ∀ t ∈ [0,13,25,12,23,10], (fun r => time r ^ k * gap r ^ t) ∈ S) := by
  rw [assembled_le]
  constructor
  · intro h
    constructor
    · intro k hk t ht
      rw [← base_row p size]
      apply h _ (Nat.mod_lt _ (by decide))
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_map.mpr
        ⟨t, List.mem_filter.mpr ⟨List.mem_range.mpr ht, beq_iff_eq.mpr rfl⟩, rfl⟩⟩
    · intro k hk t ht
      rw [← den_row size]
      apply h _ (Nat.mod_lt _ (by decide))
      apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_map.mpr
        ⟨t, List.mem_filter.mpr ⟨ht, beq_iff_eq.mpr rfl⟩, rfl⟩⟩
  · rintro ⟨a, b⟩ w _ v hv
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨k, hk, hm⟩ := List.mem_flatMap.mp h
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
      obtain ⟨ht, he⟩ := List.mem_filter.mp ht
      rw [← beq_iff_eq.mp he, den_row size]
      exact b k (List.mem_range.mp hk) t ht
    · obtain ⟨k, hk, hm⟩ := List.mem_flatMap.mp h
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
      obtain ⟨ht, he⟩ := List.mem_filter.mp ht
      rw [← beq_iff_eq.mp he, base_row p size]
      exact a k (List.mem_range.mp hk) t (List.mem_range.mp ht)

end FP.Rank
