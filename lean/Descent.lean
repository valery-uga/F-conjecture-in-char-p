import Numerical
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Characteristic three, §5 of fp.tex

The mark 27 represents the distinguished exterior label. The proof takes
the finite outputs of verify.cpp and nonlift.py as hypotheses. The first
part proves the four-flag bound and corrected F-inequality. The second
part treats the evaluation obstruction and its persistence under covers.
The remaining sections prove local parameter uniqueness, independence
of the frame directions, and the collision formulas over a field of
order 27. The last theorem joins the numerical witness to §1.
-/
namespace FP.Descent

open scoped symmDiff
abbrev V := Fin 28
abbrev S := Finset V
abbrev Height := S → ℤ

def w (i : V) : ℤ := if i = 27 then 86476670 else 373573210
def W : ℤ := 27 * 373573210 + 86476670
def mass (A : S) : ℤ := ∑ i ∈ A, w i
def toggle (X : S) (i : V) := X ∆ {i}

def loss (h : Height) (X Y : S) : ℤ :=
  h (X ∩ Y) + h (X \ Y) + h (Y \ X) + h (X ∪ Y) - h X - h Y - h (X ∆ Y)

def delta (h : Height) (i : V) (A : S) := h (insert i A) - h A

def Center (h : Height) (X : S) : Prop := ∀ i, 550 < h (toggle X i) + w i - h X

/-- The finite checks on the table. The exceptional mark is label 27. -/
structure Inputs (h : Height) : Prop where
  symm : ∀ A, h Aᶜ = h A
  bounds : ∀ A, 0 ≤ h A ∧ h A ≤ mass A
  lip : ∀ i A, i ∉ A → delta h i A ≤ w i + 11
  squares : ∃ σ : ℕ → ℤ, (∀ k, 0 ≤ σ k) ∧ (∑ k ∈ Finset.range 27, σ k) ≤ 265 ∧
    ∀ i j A, i ∉ A → j ∉ A → i ≠ j → delta h i (insert j A) - delta h i A ≤ σ A.card
  pairs : ∀ X Y, X ≠ ∅ → X ≠ Finset.univ → Y ≠ ∅ → Y ≠ Finset.univ →
    Center h X → Center h Y → h X ≤ h Y → h X + 2 * h Y < W → loss h X Y ≤ 137

/-- A sufficient subset of the inputs. The elementary squares also control
the two increments in one descent move when they are estimated together. -/
structure SquareInputs (h : Height) : Prop where
  symm : ∀ A, h Aᶜ = h A
  bounds : ∀ A, 0 ≤ h A ∧ h A ≤ mass A
  squares : ∃ σ : ℕ → ℤ, (∀ k, 0 ≤ σ k) ∧ (∑ k ∈ Finset.range 27, σ k) ≤ 265 ∧
    ∀ i j A, i ∉ A → j ∉ A → i ≠ j → delta h i (insert j A) - delta h i A ≤ σ A.card
  pairs : ∀ X Y, X ≠ ∅ → X ≠ Finset.univ → Y ≠ ∅ → Y ≠ Finset.univ →
    Center h X → Center h Y → h X ≤ h Y → h X + 2 * h Y < W → loss h X Y ≤ 137

theorem Inputs.squareInputs {h : Height} (I : Inputs h) : SquareInputs h :=
  ⟨I.symm, I.bounds, I.squares, I.pairs⟩

variable {h : Height}

theorem mass_univ : mass Finset.univ = W := by
  unfold mass
  rw [← Finset.insert_erase (Finset.mem_univ (27 : V)), Finset.sum_insert (Finset.notMem_erase _ _)]
  have e : ∑ i ∈ (Finset.univ : S).erase 27, w i =
      ∑ _i ∈ (Finset.univ : S).erase 27, (373573210 : ℤ) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp [w, (Finset.mem_erase.mp hi).1]
  rw [e, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
  norm_num [w, W, V]

theorem mass_cells (X Y : S) :
    mass (X ∩ Y) + mass (X \ Y) + mass (Y \ X) + mass (X ∪ Y)ᶜ = W := by
  have a : mass (X \ Y) + mass (X ∩ Y) = mass X := by
    rw [show X \ Y = X \ (X ∩ Y) by ext; simp]
    exact Finset.sum_sdiff (Finset.inter_subset_left)
  have b : mass (Y \ X) + mass X = mass (X ∪ Y) := by
    rw [show Y \ X = (X ∪ Y) \ X by ext; simp; tauto]
    exact Finset.sum_sdiff Finset.subset_union_left
  have c : mass (X ∪ Y)ᶜ + mass (X ∪ Y) = W := by
    rw [← mass_univ]
    exact Finset.sum_sdiff (Finset.subset_univ _)
  omega

private theorem telescope_aux (σ : ℕ → ℤ)
    (hsq : ∀ i j A, i ∉ A → j ∉ A → i ≠ j →
      delta h i (insert j A) - delta h i A ≤ σ A.card)
    {A B : S} {i : V} (sub : A ⊆ B) (ib : i ∉ B) :
    delta h i B - delta h i A ≤
      (∑ k ∈ Finset.range B.card, σ k) - ∑ k ∈ Finset.range A.card, σ k := by
  by_cases e : A = B
  · subst A
    simp
  obtain ⟨j, jb, ja⟩ := Finset.not_subset.mp
    (show ¬ B ⊆ A from fun ba => e (Finset.Subset.antisymm sub ba))
  have sm := hsq i j A (fun hi => ib (sub hi)) ja (by rintro rfl; exact ib jb)
  have ih := telescope_aux σ hsq (Finset.insert_subset jb sub) ib
  rw [Finset.card_insert_of_notMem ja, Finset.sum_range_succ] at ih
  omega
termination_by B.card - A.card
decreasing_by
  rw [Finset.card_insert_of_notMem ja]
  have := Finset.card_le_card (Finset.insert_subset jb sub)
  rw [Finset.card_insert_of_notMem ja] at this
  omega

theorem telescope (I : Inputs h) {A B : S} {i : V} (sub : A ⊆ B) (ib : i ∉ B) :
    delta h i B - delta h i A ≤ 265 := by
  obtain ⟨σ, nn, total, sq⟩ := I.squares
  have aux := telescope_aux σ sq sub ib
  have cb := Finset.card_le_univ (insert i B)
  rw [Finset.card_insert_of_notMem ib] at cb
  have bn : B.card ≤ 27 := by simp [V] at cb; omega
  have m : (∑ k ∈ Finset.range B.card, σ k) ≤ ∑ k ∈ Finset.range 27, σ k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono bn) (fun k _ _ => nn k)
  have n : 0 ≤ ∑ k ∈ Finset.range A.card, σ k := Finset.sum_nonneg (fun k _ => nn k)
  omega

theorem loss_comm (h : Height) (X Y : S) : loss h X Y = loss h Y X := by
  unfold loss
  rw [Finset.inter_comm X Y, Finset.union_comm X Y, symmDiff_comm X Y]
  ring

private theorem loss_compl (I : SquareInputs h) (X Y : S) : loss h Xᶜ Y = loss h X Y := by
  unfold loss
  rw [show Xᶜ ∩ Y = Y \ X by ext; simp [and_comm],
      show Xᶜ \ Y = (X ∪ Y)ᶜ by ext; simp,
      show Y \ Xᶜ = X ∩ Y by ext; simp [and_comm],
      show Xᶜ ∪ Y = (X \ Y)ᶜ by ext; simp; tauto,
      show (Xᶜ ∆ Y) = (X ∆ Y)ᶜ by ext; simp [Finset.mem_symmDiff]; tauto,
      I.symm, I.symm, I.symm, I.symm]
  ring

private theorem diff_cancel (X Y : S) : X ∆ (X ∆ Y) = Y := by
  ext; simp

private theorem loss_diff (h : Height) (X Y : S) : loss h X (X ∆ Y) = loss h X Y := by
  unfold loss
  rw [show X ∩ (X ∆ Y) = X \ Y by ext; simp [Finset.mem_symmDiff]; tauto,
      show X \ (X ∆ Y) = X ∩ Y by ext; simp,
      show (X ∆ Y) \ X = Y \ X by ext; simp,
      show X ∪ (X ∆ Y) = X ∪ Y by ext; simp [Finset.mem_symmDiff]; tauto,
      diff_cancel]
  ring

private theorem third_max (h : Height) (X Y : S) :
    ∃ A B, loss h X Y = loss h A B ∧ h A ≤ h (A ∆ B) ∧ h B ≤ h (A ∆ B) := by
  by_cases e : h X ≤ h Y
  · by_cases f : h Y ≤ h (X ∆ Y)
    · exact ⟨X, Y, rfl, e.trans f, f⟩
    · refine ⟨X, X ∆ Y, (loss_diff h X Y).symm, ?_⟩
      rw [diff_cancel]
      omega
  · by_cases f : h X ≤ h (X ∆ Y)
    · exact ⟨X, Y, rfl, f, by omega⟩
    · refine ⟨Y, Y ∆ X, (loss_comm h X Y).trans (loss_diff h Y X).symm, ?_⟩
      rw [diff_cancel, symmDiff_comm Y X]
      omega

/-- The complement changes the sign of a marginal cost. -/
private theorem delta_dual (I : SquareInputs h) {i : V} {A : S} (a : i ∉ A) :
    delta h i (insert i A)ᶜ = - delta h i A := by
  have e : insert i (insert i A)ᶜ = Aᶜ := by
    ext j
    by_cases q : j = i
    · subst j; simp [a]
    · simp [q]
  rw [delta, delta, e, I.symm, I.symm, neg_sub]

/-- Joint estimate for the two error terms. After dualizing the second
difference, its chain starts above the end of the first chain. Hence the
two intervals of cardinalities cost at most one sum of square errors. -/
private theorem joint_estimate (I : SquareInputs h) {A B C : S} {i : V}
    (ai : i ∉ A) (ci : i ∉ C) (sub : B ⊆ C) (dis : Disjoint A C) :
    delta h i A + (delta h i C - delta h i B) ≤ w i + 265 := by
  obtain ⟨σ, nn, total, sq⟩ := I.squares
  have first := telescope_aux σ sq (Finset.empty_subset A) ai
  have bi : i ∉ B := fun j => ci (sub j)
  have incl : (insert i C)ᶜ ⊆ (insert i B)ᶜ :=
    Finset.compl_subset_compl.mpr (Finset.insert_subset_insert i sub)
  have second := telescope_aux σ sq incl (i := i) (by simp)
  rw [delta_dual I ci, delta_dual I bi] at second
  have mid : A ⊆ (insert i C)ᶜ := by
    intro j hj
    exact Finset.mem_compl.mpr (fun h' => (Finset.mem_insert.mp h').elim
      (fun e => ai (e ▸ hj)) (Finset.disjoint_left.mp dis hj))
  have mono (m n : ℕ) (hmn : m ≤ n) :
      (∑ k ∈ Finset.range m, σ k) ≤ ∑ k ∈ Finset.range n, σ k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) (fun k _ _ => nn k)
  have bridge := mono _ _ (Finset.card_le_card mid)
  have bound := mono (insert i B)ᶜ.card 27 (by
    rw [Finset.card_compl, Finset.card_insert_of_notMem bi, Fintype.card_fin]
    omega)
  have base : delta h i ∅ ≤ w i := by
    have up := (I.bounds {i}).2
    have down := (I.bounds ∅).1
    simp only [mass, Finset.sum_singleton] at up
    change h {i} - h ∅ ≤ w i
    omega
  simp only [Finset.card_empty, Finset.range_zero, Finset.sum_empty] at first
  omega

private theorem move_inside (I : SquareInputs h) {X Y : S} {i : V} (ix : i ∈ X) (iy : i ∈ Y)
    (drop : h (toggle X i) + w i - h X ≤ 550) :
    loss h X Y ≤ loss h (toggle X i) Y + 815 := by
  have lip := joint_estimate I (A := toggle X i ∩ Y) (B := Y \ X) (C := X ∆ Y) (i := i)
    (by simp [toggle, Finset.mem_symmDiff, ix])
    (by simp [Finset.mem_symmDiff, ix, iy])
    (fun j hj => Finset.mem_symmDiff.mpr (.inr (Finset.mem_sdiff.mp hj)))
    (by
      apply Finset.disjoint_left.mpr
      intro j hj hk
      by_cases e : j = i
      · subst j; simp [Finset.mem_symmDiff, ix, iy] at hk
      · simp [toggle, Finset.mem_symmDiff, e] at hj
        simp [Finset.mem_symmDiff, hj] at hk)
  unfold delta at lip
  rw [show insert i (toggle X i ∩ Y) = X ∩ Y by
    ext j; by_cases e : j = i
    · subst j; simp [ix, iy]
    · simp [toggle, Finset.mem_symmDiff, e]] at lip
  unfold loss
  rw [show toggle X i \ Y = X \ Y by
        ext j; by_cases e : j = i
        · subst j; simp [iy]
        · simp [toggle, Finset.mem_symmDiff, e],
      show Y \ toggle X i = insert i (Y \ X) by
        ext j; by_cases e : j = i
        · subst j; simp [toggle, Finset.mem_symmDiff, ix, iy]
        · simp [toggle, Finset.mem_symmDiff, e],
      show toggle X i ∪ Y = X ∪ Y by
        ext j; by_cases e : j = i
        · subst j; simp [iy]
        · simp [toggle, Finset.mem_symmDiff, e],
      show toggle X i ∆ Y = insert i (X ∆ Y) by
        ext j; by_cases e : j = i
        · subst j; simp [toggle, Finset.mem_symmDiff, ix, iy]
        · simp [toggle, Finset.mem_symmDiff, e]]
  omega

private theorem move_first (I : SquareInputs h) {X : S} (Y : S) {i : V} (ix : i ∈ X)
    (drop : h (toggle X i) + w i - h X ≤ 550) :
    loss h X Y ≤ loss h (toggle X i) Y + 815 := by
  by_cases iy : i ∈ Y
  · exact move_inside I ix iy drop
  have eq (A : S) : loss h A Yᶜ = loss h A Y :=
    (loss_comm _ _ _).trans ((loss_compl I _ _).trans (loss_comm _ _ _))
  rw [← eq, ← eq (toggle X i)]
  exact move_inside I ix (Finset.mem_compl.mpr iy) drop

theorem moveOfSquares (I : SquareInputs h) {X : S} (Y : S) {i : V}
    (drop : h (toggle X i) + w i - h X ≤ 550) :
    loss h X Y ≤ loss h (toggle X i) Y + 815 := by
  by_cases ix : i ∈ X
  · exact move_first I Y ix drop
  have e : toggle Xᶜ i = (toggle X i)ᶜ := by
    ext; simp [toggle, Finset.mem_symmDiff]; tauto
  have aux := move_first I Y (Finset.mem_compl.mpr ix) (by rw [e, I.symm, I.symm]; exact drop)
  rwa [e, loss_compl I, loss_compl I] at aux

theorem move (I : Inputs h) {X : S} (Y : S) {i : V}
    (drop : h (toggle X i) + w i - h X ≤ 550) :
    loss h X Y ≤ loss h (toggle X i) Y + 826 := by
  have := moveOfSquares I.squareInputs Y drop
  omega

/-- The extra step allowed before the first move of a finite label. -/
private def bonus (h : Height) (X : S) : ℤ :=
  if h (toggle X 27) + w 27 - h X ≤ 550 then 1 else 0

private theorem bonus_bounds (h : Height) (X : S) : 0 ≤ bonus h X ∧ bonus h X ≤ 1 := by
  unfold bonus
  split <;> omega

private theorem descend (I : SquareInputs h) (X Y : S) :
    ∃ A : S, ∃ k : ℤ, Center h A ∧ 0 ≤ k ∧
      k * (373573210 - 550) ≤ h X - h A ∧
      loss h X Y ≤ loss h A Y + (2 * k + bonus h X) * 815 := by
  by_cases ctr : Center h X
  · refine ⟨X, 0, ctr, le_rfl, by omega, ?_⟩
    have := (bonus_bounds h X).1
    omega
  have ex : ∃ i, h (toggle X i) + w i - h X ≤ 550 := by
    by_contra hn
    exact ctr (fun i => lt_of_not_ge (fun d => hn ⟨i, d⟩))
  obtain ⟨i, drop⟩ := ex
  have cost := moveOfSquares I Y drop
  have wi : 86476670 ≤ w i := by unfold w; split <;> omega
  have nn := (I.bounds (toggle X i)).1
  obtain ⟨A, k, good, k0, dk, ck⟩ := descend I (toggle X i) Y
  by_cases star : i = 27
  · subst i
    have now : bonus h X = 1 := if_pos drop
    have after : bonus h (toggle X 27) = 0 := by
      refine if_neg ?_
      rw [show toggle (toggle X 27) 27 = X by
        ext; simp [toggle]]
      omega
    exact ⟨A, k, good, k0, by omega, by omega⟩
  · have wf : w i = 373573210 := if_neg star
    have x0 := (bonus_bounds h X).1
    have y1 := (bonus_bounds h (toggle X i)).2
    exact ⟨A, k + 1, good, by omega, by omega, by omega⟩
termination_by (h X).toNat
decreasing_by omega

private theorem center_pairs (I : SquareInputs h) {X Y : S} (cx : Center h X) (cy : Center h Y)
    (ord : h X ≤ h Y) (hw : h X + 2 * h Y < W) : loss h X Y ≤ 137 := by
  have zero : h ∅ = 0 := by
    have q := I.bounds ∅
    simp [mass] at q
    omega
  have nil (A : S) : loss h ∅ A = 0 := by
    simp [loss, zero, show ∅ ∆ A = A by ext; simp [Finset.mem_symmDiff]]
  have all (A : S) : loss h Finset.univ A = 0 := by
    simpa [nil] using loss_compl I ∅ A
  by_cases ex : X = ∅
  · rw [ex, nil]; omega
  by_cases vx : X = Finset.univ
  · rw [vx, all]; omega
  by_cases ey : Y = ∅
  · rw [loss_comm, ey, nil]; omega
  by_cases vy : Y = Finset.univ
  · rw [loss_comm, vy, all]; omega
  exact I.pairs X Y ex vx ey vy cx cy ord hw

private theorem total_lt (I : SquareInputs h) {X Y : S} (pos : 0 < loss h X Y) :
    h X + h Y + h (X ∆ Y) < W := by
  have a := (I.bounds (X ∩ Y)).2
  have b := (I.bounds (X \ Y)).2
  have c := (I.bounds (Y \ X)).2
  have d := (I.bounds (X ∪ Y)ᶜ).2
  rw [I.symm] at d
  have eq := mass_cells X Y
  unfold loss at pos
  omega

/-- Lemma 5.2 in coordinates X = AB and Y = AC, including empty flags. -/
theorem loss_boundOfSquares (I : SquareInputs h) (X Y : S) : loss h X Y ≤ 31107 := by
  obtain ⟨A, B, eq, ha, hb⟩ := third_max h X Y
  rw [eq]
  by_cases pos : 0 < loss h A B
  · have limit := total_lt I pos
    obtain ⟨A', k, ca, kn, ka, ka'⟩ := descend I A B
    obtain ⟨B', l, cb, ln, lb, lb'⟩ := descend I B A'
    have last : loss h A' B' ≤ 137 := by
      rcases le_total (h A') (h B') with e | e
      · exact center_pairs I ca cb e (by omega)
      · rw [loss_comm]
        exact center_pairs I cb ca e (by omega)
    have kmax : k + l ≤ 18 := by
      have na := (I.bounds A').1
      have nb := (I.bounds B').1
      unfold W at limit
      omega
    rw [loss_comm h B A', loss_comm h B' A'] at lb'
    have ba := (bonus_bounds h A).2
    have bb := (bonus_bounds h B).2
    omega
  · omega

theorem loss_bound (I : Inputs h) (X Y : S) : loss h X Y ≤ 31525 := by
  have := loss_boundOfSquares I.squareInputs X Y
  omega

/-- Lemma 5.2 in the notation of the paper. D is the remaining flag. -/
theorem four_flagsOfSquares (I : SquareInputs h) {A B C : S} (ab : Disjoint A B)
    (ac : Disjoint A C) (bc : Disjoint B C) :
    h A + h B + h C + h (A ∪ B ∪ C)ᶜ - h (A ∪ B) - h (A ∪ C) - h (B ∪ C) ≤ 31107 := by
  have r := loss_boundOfSquares I (A ∪ B) (A ∪ C)
  have d (i : V) : (i ∈ A → i ∉ B) ∧ (i ∈ A → i ∉ C) ∧ (i ∈ B → i ∉ C) :=
    ⟨fun e => Finset.disjoint_left.mp ab e, fun e => Finset.disjoint_left.mp ac e, fun e => Finset.disjoint_left.mp bc e⟩
  unfold loss at r
  rw [show (A ∪ B) ∩ (A ∪ C) = A by ext i; have := d i; simp; tauto,
      show (A ∪ B) \ (A ∪ C) = B by ext i; have := d i; simp; tauto,
      show (A ∪ C) \ (A ∪ B) = C by ext i; have := d i; simp; tauto,
      show (A ∪ B) ∪ (A ∪ C) = A ∪ B ∪ C by ext i; simp; tauto,
      show (A ∪ B) ∆ (A ∪ C) = B ∪ C by
        ext i; have := d i; simp [Finset.mem_symmDiff]; tauto] at r
  rwa [I.symm]

theorem four_flags (I : Inputs h) {A B C : S} (ab : Disjoint A B)
    (ac : Disjoint A C) (bc : Disjoint B C) :
    h A + h B + h C + h (A ∪ B ∪ C)ᶜ - h (A ∪ B) - h (A ∪ C) - h (B ∪ C) ≤ 31525 := by
  have := four_flagsOfSquares I.squareInputs ab ac bc
  omega

def corrected (h : Height) : Height :=
  fun A => if A = ∅ ∨ A = Finset.univ then 0 else h A - 32000

theorem corrected_symmOfSquares (I : SquareInputs h) (A : S) : corrected h Aᶜ = corrected h A := by
  simp [corrected, I.symm, or_comm]

theorem corrected_symm (I : Inputs h) (A : S) : corrected h Aᶜ = corrected h A :=
  corrected_symmOfSquares I.squareInputs A

private theorem corrected_apply (h : Height) {A : S} (a : A.Nonempty) (ap : A ≠ Finset.univ) :
    corrected h A = h A - 32000 := if_neg (not_or.mpr ⟨a.ne_empty, ap⟩)

/-- The F-inequality for the corrected divisor. Its F-degree is at least 893. -/
theorem corrected_fnefOfSquares (I : SquareInputs h) {A B C : S} (ab : Disjoint A B)
    (ac : Disjoint A C) (bc : Disjoint B C) (a : A.Nonempty) (b : B.Nonempty)
    (c : C.Nonempty) (d : (A ∪ B ∪ C)ᶜ.Nonempty) :
    corrected h A + corrected h B + corrected h C + corrected h (A ∪ B ∪ C)ᶜ + 893 ≤
      corrected h (A ∪ B) + corrected h (A ∪ C) + corrected h (B ∪ C) := by
  have sub {T : S} (s : T ⊆ A ∪ B ∪ C) : T ≠ Finset.univ := by
    obtain ⟨i, hi⟩ := d
    rintro rfl
    exact (Finset.mem_compl.mp hi) (s (Finset.mem_univ _))
  have subA : A ⊆ A ∪ B ∪ C := Finset.subset_union_left.trans Finset.subset_union_left
  have subB : B ⊆ A ∪ B ∪ C := Finset.subset_union_right.trans Finset.subset_union_left
  have subC : C ⊆ A ∪ B ∪ C := Finset.subset_union_right
  have dp : (A ∪ B ∪ C)ᶜ ≠ Finset.univ := by
    obtain ⟨i, hi⟩ := a
    intro e
    exact (Finset.mem_compl.mp (e.symm ▸ Finset.mem_univ i)) (subA hi)
  rw [corrected_apply h a (sub subA), corrected_apply h b (sub subB),
      corrected_apply h c (sub subC), corrected_apply h d dp,
      corrected_apply h (a.mono Finset.subset_union_left) (sub (Finset.union_subset subA subB)),
      corrected_apply h (a.mono Finset.subset_union_left) (sub (Finset.union_subset subA subC)),
      corrected_apply h (b.mono Finset.subset_union_left) (sub (Finset.union_subset subB subC))]
  have := four_flagsOfSquares I ab ac bc
  omega

theorem corrected_fnef (I : Inputs h) {A B C : S} (ab : Disjoint A B)
    (ac : Disjoint A C) (bc : Disjoint B C) (a : A.Nonempty) (b : B.Nonempty)
    (c : C.Nonempty) (d : (A ∪ B ∪ C)ᶜ.Nonempty) :
    corrected h A + corrected h B + corrected h C + corrected h (A ∪ B ∪ C)ᶜ + 475 ≤
      corrected h (A ∪ B) + corrected h (A ∪ C) + corrected h (B ∪ C) := by
  have := corrected_fnefOfSquares I.squareInputs ab ac bc a b c d
  omega

/-- Insert the stated boundary and psi degrees into the integral divisor. -/
theorem degree (blocks : Fin 54 → S) (cards : ∀ t, (blocks t).card = 13)
    (vals : ∀ t, h (blocks t) = 2633951730) (singleton : ∀ i, h {i} = w i) :
    (∑ t, corrected h (blocks t)) -
      (∑ i : V, (if i = 27 then (12 : ℤ) else 14) * corrected h {i}) = -4248000 := by
  have block (t : Fin 54) : corrected h (blocks t) = 2633951730 - 32000 := by
    have proper : blocks t ≠ Finset.univ := by
      intro e
      have := cards t
      rw [e] at this
      simp [V] at this
    rw [corrected_apply _ (Finset.card_pos.mp (by rw [cards]; decide)) proper, vals]
  have mark (i : V) : corrected h {i} = w i - 32000 := by
    have proper : ({i} : S) ≠ Finset.univ := by
      intro e
      have := congrArg Finset.card e
      simp [V] at this
    rw [corrected_apply _ (Finset.singleton_nonempty _) proper, singleton]
  have psi : (∑ i : V, (if i = 27 then (12 : ℤ) else 14) * corrected h {i}) =
      12 * (86476670 - 32000) + 27 * 14 * (373573210 - 32000) := by
    rw [← Finset.insert_erase (Finset.mem_univ (27 : V)), Finset.sum_insert (Finset.notMem_erase _ _)]
    have e : ∑ i ∈ (Finset.univ : S).erase 27,
        (if i = 27 then (12 : ℤ) else 14) * corrected h {i} =
        ∑ _i ∈ (Finset.univ : S).erase 27, (14 : ℤ) * (373573210 - 32000) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      simp [mark, w, (Finset.mem_erase.mp hi).1]
    rw [e, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num [mark, w, V]
  rw [psi]
  norm_num [block]

section Lifting

open Module

variable {K E R T : Type*} [Field K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup R] [Module K R] [FiniteDimensional K R]
    [AddCommGroup T] [Module K T]

private theorem dim_preimage (π : E →ₗ[K] T) (ev : R →ₗ[K] T) :
    finrank K (ev.range.comap π) ≤ finrank K ev.range + finrank K π.ker := by
  let N := ev.range.comap π
  let f := π.domRestrict N
  have r : f.range ≤ ev.range := by
    rintro _ ⟨v, rfl⟩
    exact v.property
  have k : f.ker.map N.subtype ≤ π.ker := by
    rintro _ ⟨v, hv, rfl⟩
    exact hv
  have k' := Submodule.finrank_mono k
  rw [Submodule.finrank_map_subtype_eq] at k'
  change finrank K N ≤ _
  rw [← f.finrank_range_add_finrank_ker]
  exact Nat.add_le_add (Submodule.finrank_mono r) k'

/-- The two computed ranks imply both claims of Lemma 5.3.

Here E is the raw coordinate space of dimension 702, π the projection
modulo the denominator vectors, R the space H⁰(ℛ) and ev its evaluation.
It suffices to know that each projected column is an evaluation. No basis
or spanning assertion for the chosen global sections is required. -/
theorem rank_obstruction (π : E →ₗ[K] T) (ev : R →ₗ[K] T)
    (den : Fin 162 → E) (cols : Fin 524 → E) (err : E)
    (dimR : finrank K R ≤ 337)
    (quotient : π.ker ≤ Submodule.span K (Set.range den))
    (global : ∀ i, π (cols i) ∈ ev.range)
    (rank : finrank K (Submodule.span K (Set.range cols)) = 499)
    (augmented : finrank K (Submodule.span K (Set.range cols) ⊔ (K ∙ err) : Submodule K E) = 500) :
    ev.ker = ⊥ ∧ π err ∉ ev.range := by
  let M := Submodule.span K (Set.range cols)
  have sub : M ≤ ev.range.comap π := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact global i
  have dimM : finrank K M = 499 := rank
  have lower := Submodule.finrank_mono sub
  have upper := dim_preimage π ev
  have bound : finrank K π.ker ≤ 162 := by
    apply (Submodule.finrank_mono quotient).trans
    have q := finrank_range_le_card (R := K) den
    rw [Fintype.card_fin] at q
    exact q
  have r := ev.finrank_range_add_finrank_ker
  have same : M = ev.range.comap π :=
    Submodule.eq_of_le_of_finrank_le sub (by omega)
  constructor
  · symm
    apply Submodule.eq_of_le_of_finrank_le bot_le
    simp only [finrank_bot]
    omega
  · intro contrary
    have mem : err ∈ M := by rw [same]; exact contrary
    change finrank K (M ⊔ (K ∙ err) : Submodule K E) = 500 at augmented
    rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr mem)] at augmented
    omega

/-- The bound h⁰(ℛ) ≤ 337 follows already from the first four terms of
the cohomology sequence. A, U and B denote H⁰(𝒜), H⁰(𝒱) and H¹(𝒜).
Surjectivity of the connecting homomorphism is unnecessary. -/
theorem cohomology_bound {A U B : Type*}
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    (inc : A →ₗ[K] U) (res : U →ₗ[K] R) (δ : R →ₗ[K] B)
    (inj : Function.Injective inc) (ex1 : inc.range = res.ker) (ex2 : res.range = δ.ker)
    (a : finrank K A = 13 + 1 + 4 + 7) (u : finrank K U = 27 * 13)
    (b : finrank K B = 11) : finrank K R ≤ 337 := by
  have f := inc.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr inj, finrank_bot, ex1] at f
  have g := res.finrank_range_add_finrank_ker
  rw [ex2] at g
  have j := δ.finrank_range_add_finrank_ker
  have k := δ.range.finrank_le
  omega

/-- Dimension of the global sections of 𝒪(d) on the projective line. -/
def lineSections (d : ℤ) : ℕ := (d + 1).toNat

/-- The splitting of g_*𝒪_B on the projective line has a unique trivial
summand. All other summands have strictly negative degree. -/
theorem constants_split {n : ℕ} (d : Fin n → ℤ)
    (one : (∑ i, lineSections (d i)) = 1) :
    ∃ i, d i = 0 ∧ ∀ j, j ≠ i → d j < 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, 0 < lineSections (d i) := by
    by_contra no
    have allzero (i : Fin n) : lineSections (d i) = 0 :=
      Nat.eq_zero_of_not_pos (fun q => no ⟨i, q⟩)
    simp [allzero] at one
  have rem := Finset.sum_erase_add Finset.univ (fun i => lineSections (d i))
    (Finset.mem_univ i)
  rw [one] at rem
  refine ⟨i, ?_, ?_⟩
  · unfold lineSections at *
    omega
  · intro j hj
    have aux := Finset.single_le_sum
      (f := fun j => lineSections (d j)) (fun i _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    unfold lineSections at *
    omega

variable {RB TB : Type*} [AddCommGroup RB] [Module K RB] [FiniteDimensional K RB]
    [AddCommGroup TB] [Module K TB]

omit [FiniteDimensional K R] in
/-- The kernel of pullback evaluation vanishes. Use the splitting of 𝒩,
the pullback degree formula, and vanishing for a single negative line
bundle on B. No separability assumption on the cover occurs here. -/
theorem kernel_pullback (ev : R →ₗ[K] T) (evB : RB →ₗ[K] TB) (zero : ev.ker = ⊥)
    {m : ℕ} (d : Fin m → ℤ) (s : Fin m → ℕ) (deg : ℤ) (degpos : 0 < deg)
    (base : finrank K ev.ker = ∑ i, lineSections (d i))
    (cover : finrank K evB.ker = ∑ i, s i)
    (vanish : ∀ i, deg * d i < 0 → s i = 0) : evB.ker = ⊥ := by
  rw [zero, finrank_bot] at base
  have neg (i : Fin m) : d i < 0 := by
    have aux := Finset.single_le_sum (f := fun j => lineSections (d j))
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    unfold lineSections at *
    omega
  symm
  apply Submodule.eq_of_le_of_finrank_le bot_le
  rw [cover, finrank_bot, Finset.sum_eq_zero
    (fun i _ => vanish i (mul_neg_of_pos_of_neg degpos (neg i)))]


/-- The mixed-characteristic induction in §5.3 for arbitrary positive
ramification index e. It begins with the cohomology sequence and the
two matrix ranks. On the cover it uses the two bundle splittings, the
projection formula for the trivial summand, and the local lifting step.

Here Good j means that the positions agree with the parametrization modulo
π^j up to changes of frame. The local step supplies the class of the error,
its evaluation, and the ability to correct a zero class. The scalar a is
the nonzero residue of −3/π^e. -/
theorem no_lift (ev : R →ₗ[K] T) (evB : RB →ₗ[K] TB) (pull : T →ₗ[K] TB)
    {A U B : Type*}
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    (inc : A →ₗ[K] U) (res : U →ₗ[K] R) (δ : R →ₗ[K] B)
    (incInj : Function.Injective inc) (ex1 : inc.range = res.ker) (ex2 : res.range = δ.ker)
    (hA : finrank K A = 13 + 1 + 4 + 7) (hU : finrank K U = 27 * 13)
    (hB : finrank K B = 11)
    (π : E →ₗ[K] T) (den : Fin 162 → E) (cols : Fin 524 → E) (err : E)
    (quotient : π.ker ≤ Submodule.span K (Set.range den))
    (global : ∀ i, π (cols i) ∈ ev.range)
    (rank : finrank K (Submodule.span K (Set.range cols)) = 499)
    (augmented : finrank K (Submodule.span K (Set.range cols) ⊔ (K ∙ err) : Submodule K E) = 500)
    {m : ℕ} (d : Fin m → ℤ) (s : Fin m → ℕ) (deg : ℤ) (degpos : 0 < deg)
    (base : finrank K ev.ker = ∑ i, lineSections (d i))
    (cover : finrank K evB.ker = ∑ i, s i)
    (vanish : ∀ i, deg * d i < 0 → s i = 0)
    {n : ℕ} (c : Fin n → ℤ) (one : (∑ i, lineSections (c i)) = 1)
    (project : ∀ i, c i = 0 → (∀ j, j ≠ i → c j < 0) →
      ∃ (p : RB →ₗ[K] R) (q : TB →ₗ[K] T),
        (∀ v, q (evB v) = ev (p v)) ∧ (∀ y, q (pull y) = y))
    (e : ℕ) (epos : 1 ≤ e) (a : K) (unit : a ≠ 0)
    (Good : ℕ → Prop) (start : Good 1)
    (step : ∀ j, 1 ≤ j → j ≤ e → Good j →
      ∃ v : RB, (j < e → evB v = 0) ∧ (j = e → evB v = a • pull (π err)) ∧
        (j < e → v = 0 → Good (j + 1))) : False := by
  have dimR := cohomology_bound inc res δ incInj ex1 ex2 hA hU hB
  have obstruction := rank_obstruction π ev den cols err dimR quotient global rank augmented
  have inj := LinearMap.ker_eq_bot.mp
    (kernel_pullback ev evB obstruction.1 d s deg degpos base cover vanish)
  have good : ∀ j, 1 ≤ j → j ≤ e → Good j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro _ hi
      by_cases z : j = 0
      · subst j; exact start
      obtain ⟨v, hv, _, corr⟩ := step j (by omega) (by omega) (ih (by omega) (by omega))
      exact corr hi (inj ((hv hi).trans (map_zero evB).symm))
  obtain ⟨v, _, endError, _⟩ := step e epos le_rfl (good e epos le_rfl)
  obtain ⟨i, ci, neg⟩ := constants_split c one
  obtain ⟨p, q, comm, split⟩ := project i ci neg
  apply obstruction.2
  refine ⟨a⁻¹ • p v, ?_⟩
  rw [map_smul, ← comm, endError rfl, map_smul, split, inv_smul_smul₀ unit]

end Lifting

section Local

variable {F : Type*} [Field F]

/-- A minor for the denominator vectors 1, x, x³. Using four distinct
x-values avoids any condition on the sum of a chosen triple. -/
theorem jacobian_minor (x : Fin 13 → F) (inj : Function.Injective x) (b : F) (nz : b ≠ 0) :
    ∃ j, (b * x 1 - b * x 0) * (b * (x j)^3 - b * (x 0)^3) -
      (b * x j - b * x 0) * (b * (x 1)^3 - b * (x 0)^3) ≠ 0 := by
  by_contra all
  have sums (j : Fin 13) (j0 : j ≠ 0) (j1 : j ≠ 1) : x 0 + x 1 + x j = 0 := by
    have prod : b^2 * (x 1 - x 0) * (x j - x 0) * (x j - x 1) * (x 0 + x 1 + x j) = 0 := by
      have h : (b * x 1 - b * x 0) * (b * (x j)^3 - b * (x 0)^3) -
          (b * x j - b * x 0) * (b * (x 1)^3 - b * (x 0)^3) = 0 :=
        by_contra fun ne => all ⟨j, ne⟩
      rw [← h]
      ring
    exact (mul_eq_zero.mp prod).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ nz)
        (sub_ne_zero.mpr (inj.ne (by decide)))) (sub_ne_zero.mpr (inj.ne j0)))
        (sub_ne_zero.mpr (inj.ne j1)))
  have c := sums 2 (by decide) (by decide)
  have d := sums 3 (by decide) (by decide)
  exact (by decide : (2 : Fin 13) ≠ 3) (inj (add_left_cancel (c.trans d.symm)))

/-- Linear independence of the three discarded directions on a block. -/
theorem denominator_independent (x : Fin 13 → F) (inj : Function.Injective x)
    (a u v : F) (rel : ∀ i, a + u * x i + v * (x i)^3 = 0) :
    a = 0 ∧ u = 0 ∧ v = 0 := by
  obtain ⟨j, nz⟩ := jacobian_minor x inj 1 one_ne_zero
  simp only [one_mul] at nz
  have hu : u = 0 := by
    apply (mul_eq_zero.mp (show u * ((x 1 - x 0) * ((x j)^3 - (x 0)^3) -
        (x j - x 0) * ((x 1)^3 - (x 0)^3)) = 0 from ?_)).resolve_right nz
    linear_combination ((x j)^3 - (x 0)^3) * rel 1 - ((x 1)^3 - (x 0)^3) * rel j +
      ((x 1)^3 - (x j)^3) * rel 0
  have hv : v = 0 := by
    apply (mul_eq_zero.mp (show v * ((x 1 - x 0) * ((x j)^3 - (x 0)^3) -
        (x j - x 0) * ((x 1)^3 - (x 0)^3)) = 0 from ?_)).resolve_right nz
    linear_combination (x 1 - x 0) * rel j - (x j - x 0) * rel 1 + (x j - x 1) * rel 0
  exact ⟨by simpa [hu, hv] using rel 0, hu, hv⟩

variable {O : Type*} [CommRing O]

def position (i v u : O) := (u - i) * (v - i^3)^4 - u * v^4

private def A (i v : O) := (v - i^3)^4
private def B (i v v' u' : O) :=
  (u' - i) * ((v - i^3) + (v' - i^3)) * ((v - i^3)^2 + (v' - i^3)^2)

private theorem finite_difference (i v u v' u' : O) :
    position i v u - position i v' u' =
      (u - u') * A i v + (v - v') * B i v v' u' - (u * v^4 - u' * v'^4) := by
  unfold position A B
  ring

private theorem cube (p : (3 : F) = 0) (z i : F) : z^3 - i^3 = (z - i)^3 := by
  calc
    _ = (z - i)^3 + 3 * z * i * (z - i) := by ring
    _ = _ := by rw [p]; ring

private theorem residue_A (ρ : O →+* F) (p : (3 : F) = 0)
    (i v : O) (z b : F) (nz : b ≠ 0) (hv : ρ v = z^3) (hi : (z - ρ i)^13 = b) :
    ρ (A i v) = b * (z - ρ i)⁻¹ := by
  have ne : z - ρ i ≠ 0 := by intro e; rw [e, zero_pow (by decide)] at hi; exact nz hi.symm
  rw [A, map_pow, map_sub, map_pow, hv, cube p, ← pow_mul, ← hi,
      show (z - ρ i)^13 = (z - ρ i)^12 * (z - ρ i) from pow_succ _ 12,
      mul_assoc, mul_inv_cancel₀ ne, mul_one]

private theorem residue_B (ρ : O →+* F) (p : (3 : F) = 0)
    (i v v' u' : O) (z b : F) (nz : b ≠ 0) (hv : ρ v = z^3) (hv' : ρ v' = z^3)
    (hu' : ρ u' = z) (hi : (z - ρ i)^13 = b) :
    ρ (B i v v' u') = b * ((z - ρ i)⁻¹)^3 := by
  have ne : z - ρ i ≠ 0 := by intro e; rw [e, zero_pow (by decide)] at hi; exact nz hi.symm
  have four : (4 : F) = 1 := by rw [show (4 : F) = 3 + 1 by norm_num, p, zero_add]
  simp only [B, map_mul, map_add, map_pow, map_sub, hv, hv', hu', cube p]
  calc
    _ = 4 * (z - ρ i)^10 := by ring
    _ = _ := by
      rw [four, one_mul, ← hi, show (z - ρ i)^13 = (z - ρ i)^10 * (z - ρ i)^3 by ring,
          mul_assoc, ← mul_pow, mul_inv_cancel₀ ne, one_pow, mul_one]

private theorem unit_minor (ρ : O →+* F) (p : (3 : F) = 0)
    (localUnit : ∀ t, ρ t ≠ 0 → IsUnit t)
    (labels : Fin 13 → O) (sep : Function.Injective (ρ ∘ labels))
    (z b : F) (nz : b ≠ 0) (block : ∀ i, (z - ρ (labels i))^13 = b)
    (v v' u' : O) (hv : ρ v = z^3) (hv' : ρ v' = z^3) (hu' : ρ u' = z) :
    ∃ j, IsUnit ((A (labels 1) v - A (labels 0) v) *
      (B (labels j) v v' u' - B (labels 0) v v' u') -
      (A (labels j) v - A (labels 0) v) *
      (B (labels 1) v v' u' - B (labels 0) v v' u')) := by
  let x (i : Fin 13) := (z - ρ (labels i))⁻¹
  have inj : Function.Injective x := by
    intro i j e
    exact sep (sub_right_injective (inv_injective e))
  obtain ⟨j, ne⟩ := jacobian_minor x inj b nz
  refine ⟨j, localUnit _ ?_⟩
  have ra i := residue_A ρ p (labels i) v z b nz hv (block i)
  have rb i := residue_B ρ p (labels i) v v' u' z b nz hv hv' hu' (block i)
  simp only [map_sub, map_mul, ra, rb]
  exact ne

/-- Uniqueness of the pair of parameters on a block through nilpotents.
O is any local ring with residue map ρ. The two pairs of parameters give
positions constant within the block, possibly with different common values.
The proof works over O itself by finite differences. -/
theorem parameter_unique (ρ : O →+* F) (p : (3 : F) = 0)
    (localUnit : ∀ t, ρ t ≠ 0 → IsUnit t)
    (labels : Fin 13 → O) (sep : Function.Injective (ρ ∘ labels))
    (z b : F) (nz : b ≠ 0) (block : ∀ i, (z - ρ (labels i))^13 = b)
    (v u v' u' : O) (hv : ρ v = z^3) (hv' : ρ v' = z^3) (hu' : ρ u' = z)
    (agree : ∀ i, position (labels i) v u = position (labels 0) v u)
    (agree' : ∀ i, position (labels i) v' u' = position (labels 0) v' u') :
    v = v' ∧ u = u' := by
  obtain ⟨j, unit⟩ := unit_minor ρ p localUnit labels sep z b nz block v v' u' hv hv' hu'
  let α (i : Fin 13) := A (labels i) v - A (labels 0) v
  let β (i : Fin 13) := B (labels i) v v' u' - B (labels 0) v v' u'
  change IsUnit (α 1 * β j - α j * β 1) at unit
  have eq (i : Fin 13) : (u - u') * α i + (v - v') * β i = 0 := by
    have e := finite_difference (labels i) v u v' u'
    rw [agree i, agree' i, finite_difference] at e
    unfold α β
    linear_combination -e
  constructor
  · apply unit.mul_right_cancel
    linear_combination α 1 * eq j - α j * eq 1
  · apply unit.mul_right_cancel
    linear_combination β j * eq 1 - β 1 * eq j

/-- In characteristic three the constant solution with parameters (z³,z)
indeed has equal positions on the block. -/
theorem block_position (p : (3 : F) = 0) (z i b : F) (hi : (z - i)^13 = b) :
    position i (z^3) z = b - z * (z^3)^4 := by
  rw [position, cube p, ← pow_mul, ← hi]
  ring

/-- On the parametrized curve the two-variable expression recovers the
section xᵢ. The two coefficients of parameter changes are precisely the
last two columns in §5.3. -/
theorem parameter_columns (p : (3 : F) = 0) (t i : F) :
    position i (t^3) t = (t - i)^13 - t^13 ∧
    ((t^3 - i^3)^4 - (t^3)^4) = (t - i)^12 - t^12 ∧
    (4 * (t - i) * (t^3 - i^3)^3 - 4 * t * (t^3)^3) = (t - i)^10 - t^10 := by
  have four : (4 : F) = 1 := by linear_combination p
  rw [position, cube p, four]
  constructor
  · ring
  constructor <;> ring

/-- Polynomial part of the second chart. This expression is defined at v′ = 0. -/
def infinityPosition (i v' u' : O) :=
  -i * (1 - i^3 * v')^4 + u' * (-4 * i^3 + 6 * i^6 * v' - 4 * i^9 * v'^2 + i^12 * v'^3)

/-- The transition identity is integral and survives a change of characteristic. -/
theorem chart_transition (i v u w : O) (inv : v * w = 1) :
    infinityPosition i w (u * w) = w^4 * position i v u := by
  have t : 1 - i^3 * w = w * (v - i^3) := by linear_combination -inv
  have pw : w^4 * v^4 = 1 := by rw [mul_comm, ← mul_pow, inv, one_pow]
  calc
    _ = (u - i) * (1 - i^3 * w)^4 - u := by unfold infinityPosition; ring
    _ = _ := by
      rw [t, mul_pow, position]
      linear_combination u * pw

/-- First-order parameter changes at infinity. The coefficients reduce
to −i³ and i⁴ in characteristic three. -/
theorem infinity_linear_terms (i v u : O) (vv : v^2 = 0) (uv : u * v = 0) :
    infinityPosition i v u = -i - 4 * i^3 * u + 4 * i^4 * v := by
  unfold infinityPosition
  linear_combination (-6 * i^7 + 4 * i^10 * v - i^13 * v^2) * vv +
    (6 * i^6 - 4 * i^9 * v + i^12 * v^2) * uv

end Local

section Frame
open Polynomial

variable {F : Type*} [Field F]

private theorem highest_term {p q : F[X]} {u : F}
    (lt : p.natDegree < q.natDegree) (zero : p + C u * q = 0) : u = 0 ∧ p = 0 := by
  by_cases hu : u = 0
  · exact ⟨hu, by simpa [hu] using zero⟩
  have t := natDegree_C_mul (p := q) hu
  have high := natDegree_add_eq_right_of_natDegree_lt (lt.trans_eq t.symm)
  rw [zero, natDegree_zero, t] at high
  omega

private theorem independent_five (x : Fin 27 → F) (sep : Function.Injective x)
    (p q r s : F[X]) (p0 : 0 < p.natDegree) (pq : p.natDegree < q.natDegree)
    (qr : q.natDegree < r.natDegree) (rs : r.natDegree < s.natDegree)
    (sn : s.natDegree < 27) (a b c d e : F)
    (rel : ∀ i, a + b * p.eval (x i) + c * q.eval (x i) + d * r.eval (x i) +
      e * s.eval (x i) = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  have h0 : (C a).natDegree < p.natDegree := by rwa [natDegree_C]
  have h1 : (C a + C b * p).natDegree < q.natDegree :=
    lt_of_le_of_lt (natDegree_add_le_of_degree_le h0.le (natDegree_C_mul_le _ _)) pq
  have h2 : (C a + C b * p + C c * q).natDegree < r.natDegree :=
    lt_of_le_of_lt (natDegree_add_le_of_degree_le h1.le (natDegree_C_mul_le _ _)) qr
  have h3 : (C a + C b * p + C c * q + C d * r).natDegree < s.natDegree :=
    lt_of_le_of_lt (natDegree_add_le_of_degree_le h2.le (natDegree_C_mul_le _ _)) rs
  have h4 : (C a + C b * p + C c * q + C d * r + C e * s).natDegree < 27 :=
    lt_of_le_of_lt (natDegree_add_le_of_degree_le h3.le (natDegree_C_mul_le _ _)) sn
  have zero : C a + C b * p + C c * q + C d * r + C e * s = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ sep
    · intro i
      simpa only [eval_add, eval_mul, eval_C] using rel i
    · rwa [Fintype.card_fin]
  obtain ⟨he, z3⟩ := highest_term h3 zero
  obtain ⟨hd, z2⟩ := highest_term h2 z3
  obtain ⟨hc, z1⟩ := highest_term h1 z2
  obtain ⟨hb, z0⟩ := highest_term h0 z1
  exact ⟨C_injective (z0.trans (map_zero C).symm), hb, hc, hd, he⟩

/-- Independence of all five frame and parameter columns at every finite t,
including t in the ground field. The field may be a residue extension. -/
theorem finite_frame (x : Fin 27 → F) (sep : Function.Injective x) (t a b c d e : F)
    (rel : ∀ i, a + b * ((t - x i)^10 - t^10) + c * ((t - x i)^12 - t^12) +
      d * ((t - x i)^13 - t^13) + e * ((t - x i)^13 - t^13)^2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  let f (n : ℕ) := (C t - X)^n - C (t^n)
  have deg (n : ℕ) : (f n).natDegree = n := by
    unfold f
    rw [natDegree_sub_C, natDegree_pow, ← neg_sub X (C t), natDegree_neg, natDegree_X_sub_C,
      mul_one]
  refine independent_five x sep (f 10) (f 12) (f 13) ((f 13)^2) ?_ ?_ ?_ ?_ ?_ a b c d e ?_
  · rw [deg]; decide
  · rw [deg, deg]; decide
  · rw [deg, deg]; decide
  · rw [natDegree_pow, deg]; decide
  · rw [natDegree_pow, deg]; decide
  · simpa only [f, eval_pow, eval_sub, eval_X, eval_C] using rel

/-- Independence at infinity after the change of chart. -/
theorem infinity_frame (x : Fin 27 → F) (sep : Function.Injective x) (a b c d e : F)
    (rel : ∀ i, a + b * x i + c * (x i)^2 + d * (x i)^3 + e * (x i)^4 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  refine independent_five x sep X (X^2) (X^3) (X^4) ?_ ?_ ?_ ?_ ?_ a b c d e ?_
  all_goals norm_num
  exact rel

end Frame

section Collisions

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def block (z b : K) := Finset.univ.filter (fun i => (z - i)^13 = b)

theorem mem_block {z b i : K} : i ∈ block z b ↔ (z - i)^13 = b := by simp [block]

omit [Fintype K] [DecidableEq K] in
private theorem signs_differ (p : (3 : K) = 0) : (1 : K) ≠ -1 := by
  intro e
  have h : (3 : K) = 1 := by linear_combination e
  exact one_ne_zero (h.symm.trans p)

theorem sign_partition (size : Fintype.card K = 27) (z : K) :
    block z 1 ∪ block z (-1) = Finset.univ.erase z := by
  ext i
  rw [Finset.mem_union, mem_block, mem_block, Finset.mem_erase, ← sq_eq_one_iff,
    ← pow_mul]
  by_cases hi : i = z
  · simp [hi]
  · have h := FiniteField.pow_card_sub_one_eq_one (z - i) (sub_ne_zero.mpr (Ne.symm hi))
    rw [size] at h
    exact ⟨fun _ => ⟨hi, Finset.mem_univ _⟩, fun _ => h⟩

theorem disjoint_signs (p : (3 : K) = 0) (z : K) : Disjoint (block z 1) (block z (-1)) := by
  refine Finset.disjoint_left.mpr (fun i ip im => signs_differ p ?_)
  exact (mem_block.mp ip).symm.trans (mem_block.mp im)

theorem block_card (size : Fintype.card K = 27) (p : (3 : K) = 0)
    (z b : K) (sign : b = 1 ∨ b = -1) : (block z b).card = 13 := by
  have same : (block z 1).card = (block z (-1)).card := by
    have exchange (i : K) : (z - (z + z - i))^13 = -((z - i)^13) := by
      rw [show z - (z + z - i) = -(z - i) by ring]
      ring
    refine Finset.card_bij (fun i _ => z + z - i) ?_ ?_ ?_
    · intro i hi
      rw [mem_block, exchange, mem_block.mp hi]
    · intro i _ j _ hij
      exact sub_right_injective hij
    · intro i hi
      refine ⟨z + z - i, ?_, by ring⟩
      rw [mem_block, exchange, mem_block.mp hi, neg_neg]
  have total := Finset.card_union_of_disjoint (disjoint_signs p z)
  rw [sign_partition size, Finset.card_erase_of_mem (Finset.mem_univ z),
    Finset.card_univ, size] at total
  rcases sign with rfl | rfl <;> omega

/-- Recover z as the sum in the block. The proof permutes the block by
a nontrivial thirteenth root of unity about z. -/
theorem block_sum (size : Fintype.card K = 27) (p : (3 : K) = 0)
    (z b : K) (sign : b = 1 ∨ b = -1) : ∑ i ∈ block z b, i = z := by
  obtain ⟨a, ha, ne⟩ := Finset.exists_mem_ne
    (show 1 < (block (0 : K) 1).card by rw [block_card size p _ _ (.inl rfl)]; decide) (-1)
  let r := (0 : K) - a
  have r13 : r^13 = 1 := mem_block.mp ha
  have r0 : r ≠ 0 := by intro e; rw [e] at r13; simp at r13
  have r1 : r ≠ 1 := by
    intro e
    apply ne
    unfold r at e
    linear_combination -e
  let φ (i : K) := z - r * (z - i)
  have inj : Function.Injective φ := by
    intro i j h
    exact sub_right_injective (mul_left_cancel₀ r0 (sub_right_injective h))
  have perm : (block z b).image φ = block z b := by
    refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_of_injective _ inj).ge
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    unfold φ
    rw [mem_block, sub_sub_cancel, mul_pow, r13, one_mul, mem_block.mp hi]
  have fixed : ∑ i ∈ block z b, i = ∑ i ∈ block z b, φ i := by
    simpa only [perm] using (Finset.sum_image (s := block z b) (f := fun i => i) inj.injOn)
  have n : (13 : K) = 1 := by linear_combination 4 * p
  unfold φ at fixed
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, block_card size p z b sign, nsmul_eq_mul] at fixed
  norm_num at fixed
  rw [n] at fixed
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (r - 1) * ((∑ i ∈ block z b, i) - z) = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr r1)
  linear_combination -fixed

theorem blocks_distinct (size : Fintype.card K = 27) (p : (3 : K) = 0)
    (z b z' b' : K) (s : b = 1 ∨ b = -1) (s' : b' = 1 ∨ b' = -1)
    (eq : block z b = block z' b') : z = z' ∧ b = b' := by
  have zz : z = z' := by
    calc
      _ = ∑ i ∈ block z b, i := (block_sum size p z b s).symm
      _ = ∑ i ∈ block z' b', i := by rw [eq]
      _ = _ := block_sum size p z' b' s'
  subst z'
  obtain ⟨i, h⟩ := Finset.card_pos.mp (show 0 < (block z b).card by
    rw [block_card size p _ _ s]; decide)
  exact ⟨rfl, (mem_block.mp h).symm.trans (mem_block.mp (eq ▸ h))⟩


/-- Parameter set for pairwise collisions. The sign is chosen so that
−r is the thirteenth root of unity. -/
def parameters (K : Type*) [Field K] [Fintype K] [DecidableEq K] :=
  (block (0 : K) 1).erase (-1)

theorem parameter_card (size : Fintype.card K = 27) (p : (3 : K) = 0) :
    (parameters K).card = 12 := by
  unfold parameters
  rw [Finset.card_erase_of_mem (show (-1 : K) ∈ block 0 1 by simp [mem_block]),
      block_card size p _ _ (.inl rfl)]

variable {F : Type*} [Field F]

private theorem root_in_image (size : Fintype.card K = 27) (p : (3 : K) = 0)
    (f : K →+* F) (u : F) (root : u^13 = 1) :
    ∃ r ∈ block (0 : K) 1, f r = -u := by
  classical
  let T := (block (0 : K) 1).image f
  have hs : T.card = 13 := by
    unfold T
    rw [Finset.card_image_of_injective _ f.injective, block_card size p _ _ (.inl rfl)]
  apply Finset.mem_image.mp
  by_contra hn
  let q : Polynomial F := Polynomial.X^13 - Polynomial.C (-1)
  have dg : q.natDegree = 13 := by unfold q; rw [Polynomial.natDegree_sub_C,
    Polynomial.natDegree_X_pow]
  have hq : q = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (insert (-u) T)
    · intro i hi
      simp only [q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C]
      rcases Finset.mem_insert.mp hi with rfl | mem
      · rw [show (-u)^13 = -(u^13) by ring, root]
        ring
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp mem
      have hr' := congrArg f (mem_block.mp hr)
      simp only [map_pow, map_neg, map_one, zero_sub] at hr'
      rw [show f r ^13 = -((-f r)^13) by ring, hr']
      ring
    · rw [dg, Finset.card_insert_of_notMem hn, hs]; decide
  rw [hq, Polynomial.natDegree_zero] at dg
  omega

/-- The finite points where a pair of sections meet are parametrized
without repetition by the twelve elements of parameters K. The statement
is over an arbitrary extension of the ground field. -/
theorem collisions (size : Fintype.card K = 27) (p : (3 : K) = 0)
    (f : K →+* F) (i j : K) (neq : i ≠ j) (z : F) :
    (z - f i)^13 - z^13 = (z - f j)^13 - z^13 ↔
      ∃ r ∈ parameters K, z = f ((i + r * j) / (1 + r)) := by
  rw [sub_left_inj]
  have fn : f i ≠ f j := f.injective.ne neq
  have denom (r : K) (ne : r ≠ -1) : (1 + f r) ≠ 0 := by
    have bad : f r ≠ -1 := by simpa using f.injective.ne ne
    intro e
    apply bad
    linear_combination e
  constructor
  · intro h
    have n : z - f j ≠ 0 := by
      intro e
      rw [e, zero_pow (by decide)] at h
      exact fn ((sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)).symm.trans (sub_eq_zero.mp e))
    let u := (z - f i) / (z - f j)
    have root : u^13 = 1 := by
      unfold u
      rw [div_pow, h, div_self (pow_ne_zero _ n)]
    obtain ⟨r, hr, neg⟩ := root_in_image size p f u root
    have link : f r * (z - f j) = -(z - f i) := by
      rw [neg, neg_mul]
      unfold u
      rw [div_mul_cancel₀ _ n]
    have ne : r ≠ -1 := by
      intro e
      rw [e, map_neg, map_one] at link
      apply fn
      linear_combination -link
    refine ⟨r, Finset.mem_erase.mpr ⟨ne, hr⟩, ?_⟩
    rw [map_div₀, map_add, map_add, map_mul, map_one, eq_div_iff (denom r ne)]
    linear_combination link
  · rintro ⟨r, hr, h⟩
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hr
    rw [map_div₀, map_add, map_add, map_mul, map_one, eq_div_iff (denom r ne)] at h
    have link : z - f i = (-f r) * (z - f j) := by linear_combination h
    have root := congrArg f (mem_block.mp mem)
    simp only [map_pow, map_neg, zero_sub, map_one] at root
    rw [link, mul_pow, root, one_mul]

theorem parameter_injective (i j : K) (neq : i ≠ j) :
    Set.InjOn (fun r => (i + r * j) / (1 + r)) (parameters K : Set K) := by
  have denom (r : K) (hr : r ∈ parameters K) : (1 + r) ≠ 0 := by
    intro e
    apply (Finset.mem_erase.mp hr).1
    linear_combination e
  intro r hr s hs eq
  have link := (div_eq_div_iff (denom r hr) (denom s hs)).mp eq
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (r - s) * (j - i) = 0 from ?_)).resolve_right
    (sub_ne_zero.mpr neq.symm)
  linear_combination link

/-- At every coincidence of two different labels, the two derivatives differ. -/
theorem transverse (p : (3 : F) = 0) (z i j : F) (neq : i ≠ j)
    (equal : (z - i)^13 - z^13 = (z - j)^13 - z^13) :
    13 * (z - i)^12 - 13 * z^12 ≠ 13 * (z - j)^12 - 13 * z^12 := by
  rw [sub_left_inj] at equal
  have n : (13 : F) = 1 := by linear_combination 4 * p
  rw [n, one_mul, one_mul, one_mul]
  intro derivative
  rw [sub_left_inj] at derivative
  have zj : z - j ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide)] at equal
    exact neq ((sub_eq_zero.mp (eq_zero_of_pow_eq_zero equal)).symm.trans (sub_eq_zero.mp e))
  rw [pow_succ, pow_succ (z - j), derivative] at equal
  exact neq (sub_right_injective (mul_left_cancel₀ (pow_ne_zero _ zj) equal))


open Polynomial in
/-- The degree of the finite section is at most 12, and its value at
infinity in the degree-12 trivialization is −i. -/
theorem infinity_coefficient (p : (3 : F) = 0) (i : F) :
    ((X - C i)^13 - X^13).natDegree ≤ 12 ∧ ((X - C i)^13 - X^13).coeff 12 = -i := by
  have coeff (k : ℕ) : ((X - C i)^13 - X^13).coeff k =
      (-i)^(13 - k) * (Nat.choose 13 k : F) - (if k = 13 then 1 else 0) := by
    rw [coeff_sub, sub_eq_add_neg X, ← map_neg, coeff_X_add_C_pow, coeff_X_pow]
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff]
    by_cases eq : k = 13
    · subst k; simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : 13 < k), if_neg eq]
      simp
  · have n : (13 : F) = 1 := by linear_combination 4 * p
    rw [coeff, show Nat.choose 13 12 = 13 by decide]
    norm_num
    rw [n, mul_one]

/-- Each finite label has 26 incidences, hence cotangent degree 26−12. -/
theorem incidences (size : Fintype.card K = 27) (p : (3 : K) = 0) (i : K) :
    (∑ z, ((if i ∈ block z 1 then 1 else 0) +
      (if i ∈ block z (-1) then 1 else 0) : ℕ)) = 26 := by
  have count (z : K) : ((if i ∈ block z 1 then 1 else 0) +
      (if i ∈ block z (-1) then 1 else 0) : ℕ) = if z ≠ i then 1 else 0 := by
    have part : i ∈ block z 1 ∨ i ∈ block z (-1) ↔ z ≠ i := by
      rw [← Finset.mem_union, sign_partition size]
      simp [ne_comm]
    have dis : i ∈ block z 1 → i ∉ block z (-1) :=
      fun h => Finset.disjoint_left.mp (disjoint_signs p z) h
    split_ifs <;> tauto
  simp only [count, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [show Finset.univ.filter (fun z => z ≠ i) = Finset.univ.erase i by ext; simp,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, size]

end Collisions

section Witness

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Index the 54 blocks by the point and sign, after labeling the finite
marks by an embedding into V. -/
def indexedBlock (labels : K ↪ V) (pairs : Fin 54 ≃ K × Bool) (t : Fin 54) : S :=
  (block (pairs t).1 (if (pairs t).2 then 1 else -1)).map labels

/-- The two geometric intersection formulas needed to apply the finite
certificate. The first is the F-curve formula of §2 and the second uses
the boundary contact and cotangent degrees of §5.1. -/
structure Intersections (X : FP.Numerical.Space) (blocks : Fin 54 → S) where
  D : Height → X.Divisor
  f : X.Curve
  exterior : ∀ t, 27 ∉ blocks t
  flags : ∀ F, X.IsF F → ∃ A B C : S,
    Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
    A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧ (A ∪ B ∪ C)ᶜ.Nonempty ∧
    ∀ g : Height, (∀ T, g Tᶜ = g T) →
      X.degree (D g) F =
        ((g (A ∪ B) + g (A ∪ C) + g (B ∪ C) - g A - g B - g C - g (A ∪ B ∪ C)ᶜ : ℤ) : ℚ)
  contacts : ∀ g : Height, (∀ T, g Tᶜ = g T) →
    X.degree (D g) f =
      (((∑ t, g (blocks t)) -
        (∑ i : V, (if i = 27 then (12 : ℤ) else 14) * g {i}) : ℤ) : ℚ)

/-- The numerical part of Theorem 5.1, in the form used by Corollary 1.3.
The ground field, the table, and the two geometric degree formulas are
explicit inputs. -/
theorem atDegreeOfSquares (X : FP.Numerical.Space) (size : Fintype.card K = 27)
    (p : (3 : K) = 0) (labels : K ↪ V) (pairs : Fin 54 ≃ K × Bool)
    (geometry : Intersections X (indexedBlock labels pairs))
    (I : SquareInputs h) (singleton : ∀ i, h {i} = w i)
    (values : ∀ z b : K, b = 1 ∨ b = -1 → h ((block z b).map labels) = 2633951730) :
    X.AtDegree (-4248000) := by
  have sign (u : Bool) : (if u then (1 : K) else -1) = 1 ∨
      (if u then (1 : K) else -1) = -1 := by cases u <;> simp
  have cards (t : Fin 54) : (indexedBlock labels pairs t).card = 13 := by
    rw [indexedBlock, Finset.card_map, block_card size p _ _ (sign _)]
  have vals (t : Fin 54) : h (indexedBlock labels pairs t) = 2633951730 :=
    values _ _ (sign _)
  refine ⟨geometry.D (corrected h), geometry.f, ?_, ?_⟩
  · intro F hf
    obtain ⟨A, B, C, ab, ac, bc, a, b, c, d, eq⟩ := geometry.flags F hf
    rw [eq _ (corrected_symmOfSquares I)]
    have pos := corrected_fnefOfSquares I ab ac bc a b c d
    have nonneg : 0 ≤ corrected h (A ∪ B) + corrected h (A ∪ C) + corrected h (B ∪ C) -
        corrected h A - corrected h B - corrected h C - corrected h (A ∪ B ∪ C)ᶜ := by omega
    exact_mod_cast nonneg
  · rw [geometry.contacts _ (corrected_symmOfSquares I), degree _ cards vals singleton]
    norm_num

theorem atDegree (X : FP.Numerical.Space) (size : Fintype.card K = 27)
    (p : (3 : K) = 0) (labels : K ↪ V) (pairs : Fin 54 ≃ K × Bool)
    (geometry : Intersections X (indexedBlock labels pairs))
    (I : Inputs h) (singleton : ∀ i, h {i} = w i)
    (values : ∀ z b : K, b = 1 ∨ b = -1 → h ((block z b).map labels) = 2633951730) :
    X.AtDegree (-4248000) :=
  atDegreeOfSquares X size p labels pairs geometry I.squareInputs singleton values

end Witness

end FP.Descent
