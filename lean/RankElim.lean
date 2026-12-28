import RankCore

/-!
A kernel proof of Gaussian elimination over a field of order 27. Column
coefficients are stored as natural numbers representing the prime field.
The proof checks the rank of the evaluation vectors themselves.
-/
noncomputable section
namespace FP.Rank

open Polynomial Module

variable {K : Type*} [Field K]

theorem mod_cast_three (p : (3 : K) = 0) (n : ℕ) : ((n % 3 : ℕ) : K) = n := by
  have e := congrArg (fun t : ℕ => (t : K)) (Nat.mod_add_div n 3)
  simpa [p] using e

def poly (K : Type*) [Field K] : Vec → K[X]
| [] => 0
| a :: x => C (a : K) + X * poly K x

theorem poly_coeff (v : Vec) (i : ℕ) : (poly K v).coeff i = (atN v i : K) := by
  induction v generalizing i with
  | nil => simp [poly, atN]
  | cons a x ih =>
    cases i with
    | zero => simp [poly, atN]
    | succ i => simp [poly, coeff_X_mul, ih, atN]

theorem poly_bound {v : Vec} (hv : v.length ≤ 27) : (poly K v).natDegree ≤ 26 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [poly_coeff]
  simp [atN, List.getElem?_eq_none (show v.length ≤ i by omega)]

theorem poly_axpy (p : (3 : K) = 0) (c : ℕ) (v w : Vec) :
    poly K (axpy c v w) = C (c : K) * poly K v + poly K w := by
  induction v generalizing w with
  | nil => simp [poly, axpy]
  | cons a x ih =>
    cases w with
    | nil =>
      simp only [axpy, poly, mod_cast_three p, Nat.cast_mul, map_mul, ih]
      ring
    | cons b y =>
      rw [axpy, poly, mod_cast_three p, Nat.cast_add, Nat.cast_mul, map_add, map_mul, ih,
        poly, poly]
      ring

theorem axpy_len (n c : ℕ) (v w : Vec) (hv : v.length ≤ n) (hw : w.length ≤ n) :
    (axpy c v w).length ≤ n := by
  induction v generalizing n w with
  | nil => exact hw
  | cons a x ih =>
    cases n with
    | zero => simp at hv
    | succ n =>
      cases w with
      | nil =>
        rw [axpy, List.length_cons]
        exact Nat.succ_le_succ (ih n [] (by simpa using hv) (by simp))
      | cons b y =>
        rw [axpy, List.length_cons]
        exact Nat.succ_le_succ (ih n y (by simpa using hv) (by simpa using hw))

theorem lead_empty (p : (3 : K) = 0) {v : Vec} (a : lead v = none) : poly K v = 0 := by
  induction v with
  | nil => rfl
  | cons b x ih =>
    rw [lead] at a
    split at a
    · rename_i m
      have eq : (b : K) = 0 := by rw [← mod_cast_three p b, m, Nat.cast_zero]
      simp [poly, eq, ih (by simpa using a)]
    · contradiction

theorem lead_val {v : Vec} {i : ℕ} (a : lead v = some i) :
    atN v i % 3 = 1 ∨ atN v i % 3 = 2 := by
  induction v generalizing i with
  | nil => contradiction
  | cons b x ih =>
    rw [lead] at a
    split at a
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp a
      simpa [atN] using ih hj
    · have : i = 0 := (Option.some.inj a).symm
      subst i
      simp [atN]
      omega

theorem pivot_id (p : (3 : K) = 0) {v : Vec} {i : ℕ} (a : lead v = some i) :
    2 * ((atN v i : K) ^ 2) + 1 = 0 := by
  rw [← mod_cast_three p (atN v i)]
  rcases lead_val a with h | h
  · rw [h, Nat.cast_one]; linear_combination p
  · rw [h, Nat.cast_ofNat]; linear_combination 3 * p

theorem kill_eq (p : (3 : K) = 0) (i : ℕ) (v w : Vec) :
    poly K (kill i v w) = C ((2 : K) * ↑(atN v i) * ↑(atN w i)) * poly K v + poly K w := by
  have t : (2 : K) * ↑(atN v i) * ↑(atN w i) =
      (((2 * atN v i * atN w i) % 3 : ℕ) : K) := by
    rw [mod_cast_three p, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  rw [t]
  unfold kill
  dsimp
  split
  · rename_i e
    simp [e]
  · exact poly_axpy p _ _ _

theorem kill_zero (p : (3 : K) = 0) {v : Vec} {i : ℕ} (a : lead v = some i) (w : Vec) :
    (poly K (kill i v w)).coeff i = 0 := by
  rw [kill_eq p, coeff_add, coeff_C_mul, poly_coeff, poly_coeff]
  linear_combination (atN w i : K) * pivot_id p a

abbrev Raw (K : Type*) [Field K] := (K × Kˣ) → K

def homogeneous (d : ℕ) (q : K[X]) : Raw K :=
  fun z => (z.2 : K)^d * q.eval z.1

def row (K : Type*) [Field K] (d : ℕ) (v : Vec) : Raw K := homogeneous d (poly K v)

def space (K : Type*) [Field K] (d : ℕ) : List Vec → Submodule K (Raw K)
| [] => ⊥
| v :: vs => (K ∙ row K d v) ⊔ space K d vs

theorem space_le {d : ℕ} {xs : List Vec} {S : Submodule K (Raw K)} :
    space K d xs ≤ S ↔ ∀ v ∈ xs, row K d v ∈ S := by
  induction xs with
  | nil => simp [space]
  | cons v vs ih =>
    rw [space, sup_le_iff, Submodule.span_singleton_le_iff_mem, ih]
    simp

theorem space_mem {d : ℕ} {xs : List Vec} {v : Vec} (m : v ∈ xs) :
    row K d v ∈ space K d xs := space_le.mp le_rfl v m

theorem row_kill (p : (3 : K) = 0) (d i : ℕ) (v w : Vec) :
    row K d (kill i v w) = ((2 : K) * ↑(atN v i) * ↑(atN w i)) • row K d v + row K d w := by
  ext z
  simp only [row, homogeneous, kill_eq p, eval_add, eval_mul, eval_C, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem kill_space (p : (3 : K) = 0) (d i : ℕ) (v : Vec) (xs : List Vec) :
    space K d (v :: xs) = space K d (v :: xs.map (kill i v)) := by
  apply le_antisymm
  · apply space_le.mpr
    intro w hw
    have h : row K d v ∈ space K d (v :: xs.map (kill i v)) := space_mem (by simp)
    rcases List.mem_cons.mp hw with rfl | hm
    · exact h
    have g : row K d (kill i v w) ∈ space K d (v :: xs.map (kill i v)) :=
      space_mem (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, hm, rfl⟩))
    rw [row_kill p] at g
    exact (Submodule.add_mem_iff_right _ (Submodule.smul_mem _ _ h)).mp g
  · apply space_le.mpr
    intro w hw
    have h : row K d v ∈ space K d (v :: xs) := space_mem (by simp)
    rcases List.mem_cons.mp hw with rfl | hm
    · exact h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
    rw [row_kill p]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h) (space_mem (List.mem_cons_of_mem _ hu))


/-- Every vector in the span of a homogeneous block has a polynomial
representative. A vanishing coefficient is preserved in the span. -/
theorem representative {d i : ℕ} {xs : List Vec} (size : ∀ v ∈ xs, v.length ≤ 27)
    (zero : ∀ v ∈ xs, (poly K v).coeff i = 0)
    {f : Raw K} (hf : f ∈ space K d xs) :
    ∃ q : K[X], q.natDegree ≤ 26 ∧ q.coeff i = 0 ∧ f = homogeneous d q := by
  induction xs generalizing f with
  | nil =>
    rw [space, Submodule.mem_bot] at hf
    subst f
    exact ⟨0, by simp, by simp, by ext; simp [homogeneous]⟩
  | cons v xs ih =>
    rw [space] at hf
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨q, qd, qi, rfl⟩ := ih (fun x h => size x (List.mem_cons_of_mem _ h))
      (fun x h => zero x (List.mem_cons_of_mem _ h)) hb
    refine ⟨C c * poly K v + q, ?_, ?_, ?_⟩
    · exact natDegree_add_le_of_degree_le
        ((natDegree_C_mul_le c _).trans (poly_bound (size v (by simp)))) qd
    · rw [coeff_add, coeff_C_mul, zero v (by simp), qi, mul_zero, add_zero]
    · ext z
      simp only [row, homogeneous, eval_add, eval_mul, eval_C, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring

variable [Fintype K]

theorem kill_size {xs : List Vec} {v : Vec} {i : ℕ}
    (size : ∀ x ∈ v :: xs, x.length ≤ 27) :
    ∀ x ∈ xs.map (kill i v), x.length ≤ 27 := by
  intro w hw
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
  have su := size u (List.mem_cons_of_mem _ hu)
  unfold kill
  dsimp
  split
  · exact su
  · exact axpy_len _ _ _ _ (size v (by simp)) su

theorem pivot_not_mem (p : (3 : K) = 0) (card : Fintype.card K = 27)
    {d i : ℕ} {xs : List Vec} {v : Vec}
    (a : lead v = some i) (size : ∀ x ∈ v :: xs, x.length ≤ 27) :
    row K d v ∉ space K d (xs.map (kill i v)) := by
  intro h
  obtain ⟨q, qd, qi, eq⟩ := representative (i := i) (kill_size size) (fun w hw => by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
    exact kill_zero p a u) h
  have same : poly K v - q = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
    · intro u
      have e := congrFun eq (u, 1)
      simpa [eval_sub, row, homogeneous, sub_eq_zero] using e
    · rw [card]
      exact lt_of_le_of_lt ((natDegree_sub_le _ _).trans
        (max_le (poly_bound (size v (by simp))) qd)) (by decide)
  rw [← sub_eq_zero.mp same, poly_coeff] at qi
  have ne := pivot_id p a
  rw [qi] at ne
  simp at ne

theorem finrank_add {S : Submodule K (Raw K)} {f : Raw K} (n : f ∉ S) :
    finrank K ((K ∙ f) ⊔ S : Submodule K (Raw K)) = 1 + finrank K S := by
  have dis : (K ∙ f) ⊓ S = ⊥ := by
    apply bot_unique
    intro g hg
    obtain ⟨h, h'⟩ := Submodule.mem_inf.mp hg
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp h
    by_cases z : a = 0
    · simp [z]
    · exact False.elim (n (by simpa [inv_smul_smul₀ z] using S.smul_mem a⁻¹ h'))
  have ne : f ≠ 0 := fun h => n (h.symm ▸ S.zero_mem)
  have e := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ f) S
  rwa [dis, finrank_bot, add_zero, finrank_span_singleton ne] at e

theorem rank_correct (p : (3 : K) = 0) (card : Fintype.card K = 27)
    (d : ℕ) (xs : List Vec) (size : ∀ v ∈ xs, v.length ≤ 27) :
    finrank K (space K d xs) = rank xs := by
  unfold rank
  generalize eq : xs.length = n
  induction n generalizing xs with
  | zero =>
    have nil := List.eq_nil_of_length_eq_zero eq
    subst xs
    rw [space, finrank_bot, rankN]
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons v xs =>
      have len := Nat.succ.inj eq
      rw [rankN]
      cases a : lead v with
      | none =>
        have hv : row K d v = 0 := by ext; simp [row, lead_empty p a, homogeneous]
        rw [space, hv, Submodule.span_singleton_eq_bot.mpr rfl, bot_sup_eq]
        exact ih xs (fun x h => size x (List.mem_cons_of_mem _ h)) len
      | some i =>
        rw [kill_space p d i, space, finrank_add (pivot_not_mem p card a size)]
        rw [ih _ (kill_size size) (by rw [List.length_map, len])]

end FP.Rank
