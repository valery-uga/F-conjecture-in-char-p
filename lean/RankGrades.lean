import RankElim
import RankNumbers

/-!
Rows have coordinates u = z/(z−i) and j = z−i ≠ 0. Columns of degree d
in j are independent of all the smaller degrees, by interpolation on
the 26 nonzero field elements.
-/
noncomputable section
namespace FP.Rank

open Polynomial Module

variable {K : Type*} [Field K]

def assembled (K : Type*) [Field K] (A : ℕ → List Vec) : ℕ → Submodule K (Raw K)
| 0 => ⊥
| n + 1 => assembled K A n ⊔ space K n (A n)

theorem grade_value {d : ℕ} {xs : List Vec} {f : Raw K} (h : f ∈ space K d xs)
    (u : K) (j : Kˣ) : f (u, j) = (j : K)^d * f (u, 1) := by
  induction xs generalizing f with
  | nil =>
    rw [space, Submodule.mem_bot] at h
    subst f
    simp
  | cons v xs ih =>
    rw [space] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, row, homogeneous, Units.val_one,
      one_pow, one_mul, ih hb]
    ring

theorem lower_value {n : ℕ} {A : ℕ → List Vec} {f : Raw K}
    (h : f ∈ assembled K A n) (u : K) :
    ∃ q : K[X], q.natDegree ≤ n ∧ q.coeff n = 0 ∧ ∀ j : Kˣ, f (u, j) = q.eval (j : K) := by
  induction n generalizing f with
  | zero =>
    rw [assembled, Submodule.mem_bot] at h
    subst f
    exact ⟨0, by simp, by simp, by simp⟩
  | succ n ih =>
    rw [assembled] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨q, qd, _, eq⟩ := ih ha
    let r := q + C (b (u,1)) * X^n
    have rd : r.natDegree ≤ n := natDegree_add_le_of_degree_le qd (natDegree_C_mul_X_pow_le _ _)
    refine ⟨r, le_trans rd (Nat.le_succ n), coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le rd), ?_⟩
    intro j
    rw [Pi.add_apply, eq, grade_value hb u j]
    simp only [r, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring

variable [Fintype K]

theorem grades_disjoint (size : Fintype.card K = 27) {n : ℕ} (hn : n < 26)
    (A : ℕ → List Vec) :
    assembled K A n ⊓ space K n (A n) = ⊥ := by
  classical
  apply bot_unique
  intro f hf
  obtain ⟨lo, hi⟩ := Submodule.mem_inf.mp hf
  rw [Submodule.mem_bot]
  ext ⟨u, j⟩
  obtain ⟨q, qd, qn, evals⟩ := lower_value lo u
  have eq : q - C (f (u,1)) * X^n = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Units.val_injective (α := K))
    · intro k
      rw [eval_sub, ← evals k, grade_value hi, eval_mul, eval_C, eval_pow, eval_X]
      ring
    · rw [Fintype.card_units, size]
      exact lt_of_le_of_lt ((natDegree_sub_le _ _).trans
        (max_le qd (natDegree_C_mul_X_pow_le _ _))) hn
  rw [sub_eq_zero.mp eq, coeff_C_mul, coeff_X_pow_self, mul_one] at qn
  rw [grade_value hi, qn, mul_zero]
  rfl

theorem assembled_rank (p : (3 : K) = 0) (size : Fintype.card K = 27)
    (A : ℕ → List Vec) (bound : bounded A) : finrank K (assembled K A 26) = total A := by
  have aux (n : ℕ) (hn : n ≤ 26) : finrank K (assembled K A n) =
      ((List.range n).map fun d => rank (A d)).sum := by
    induction n with
    | zero => rw [assembled, finrank_bot]; rfl
    | succ n ih =>
      have le : n < 26 := hn
      have lens : ∀ v ∈ A n, v.length ≤ 27 := by
        intro v hv
        exact of_decide_eq_true (List.all_eq_true.mp
          (List.all_eq_true.mp bound n (List.mem_range.mpr le)) v hv)
      have eq := Submodule.finrank_sup_add_finrank_inf_eq (assembled K A n) (space K n (A n))
      rw [grades_disjoint size le, finrank_bot, add_zero, ih le.le, rank_correct p size n _ lens] at eq
      rw [assembled, eq, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton]
  exact aux 26 le_rfl

theorem matrix_488 (p : (3 : K) = 0) (size : Fintype.card K = 27) :
    finrank K (assembled K initial 26) = 488 :=
  (assembled_rank p size initial checked_bounds.1).trans initial_rank

theorem matrix_499 (p : (3 : K) = 0) (size : Fintype.card K = 27) :
    finrank K (assembled K rows 26) = 499 :=
  (assembled_rank p size rows checked_bounds.2.1).trans unaugmented_rank

theorem matrix_500 (p : (3 : K) = 0) (size : Fintype.card K = 27) :
    finrank K (assembled K augmented 26) = 500 :=
  (assembled_rank p size augmented checked_bounds.2.2).trans augmented_rank

end FP.Rank
