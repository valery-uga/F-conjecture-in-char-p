import RankReduction
import RankField
import Descent

/-!
# The ranks in Lemma 5.3

This proves the three ranks from p3/nonlift.py in any field K with 27
elements of characteristic three. The raw rows have coordinates j = z − i
and u = z/j. The equivalence coordinates proves this change of variables
is a permutation. The sign of the row is j¹³. Any characteristic-nine
coefficient lift with residue field K can be used, provided the kernel
and annihilator conditions in Lift hold. The arbitrary representatives
need only be a section of reduction.

RankCore and RankNumbers provide the finite arithmetic. RankElim proves
the elimination algorithm. RankGrades proves the direct-sum decomposition.
The remaining files identify the columns and remove the changes induced
by the choice of lifts. RankField constructs the two concrete rings and
uses the coefficientwise lift and division from the program.
-/
noncomputable section
namespace FP.Rank

open Polynomial Module

variable {K O : Type*} [Field K] [CommRing O]

def powerIndex (m : Fin 3) : ℕ :=
  if m = 0 then 0 else if m = 1 then 25 else 23

theorem powerIndex_mem (m : Fin 3) : powerIndex m ∈ [0,25,23] := by
  exact (by decide : ∀ m : Fin 3, powerIndex m ∈ [0,25,23]) m

theorem powerIndex_surj {m : ℕ} (h : m ∈ [0,25,23]) : ∃ k, powerIndex k = m := by
  simp at h
  rcases h with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

abbrev Direc (K : Type*) := K × Bool × Fin 3
abbrev Index (K : Type*) := (K × Fin 13) ⊕ Direc K ⊕ Fin 11

variable [DecidableEq K]

def denominator (i : Direc K) : Raw K :=
  direction i.1 (if i.2.1 then 1 else -1) (powerIndex i.2.2)

def column : Index K → Raw K
  | .inl (i,t) => ordinary i t.val
  | .inr (.inl b) => denominator b
  | .inr (.inr d) => Q K (d.val + 1)

theorem original_columns : Submodule.span K (Set.range (column (K := K))) = original K := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨idx, rfl⟩
    change column idx ∈ original K
    rcases idx with ⟨i,t⟩ | (⟨z,b,m⟩ | d)
    · exact Submodule.mem_sup_left (Submodule.subset_span (First.sectionCol i _ t.isLt))
    · have hs : (if b then (1 : K) else -1) = 1 ∨ (if b then (1 : K) else -1) = -1 :=
        by cases b <;> simp
      exact Submodule.mem_sup_left (Submodule.subset_span
        (First.blockCol z _ hs _ (powerIndex_mem m)))
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨d.val+1, by omega, by omega, rfl⟩)
  · rw [original_le]
    constructor
    · rw [firstSpace, Submodule.span_le]
      intro v hv
      apply Submodule.subset_span
      cases hv with
      | sectionCol i t ht => exact ⟨.inl (i, ⟨t, ht⟩), rfl⟩
      | blockCol z b hb m hm =>
        obtain ⟨j,rfl⟩ := powerIndex_surj hm
        rcases hb with rfl | rfl
        · exact ⟨.inr (.inl (z,true,j)), rfl⟩
        · exact ⟨.inr (.inl (z,false,j)), rfl⟩
    · intro d lo hi
      apply Submodule.subset_span
      refine ⟨.inr (.inr ⟨d-1, by omega⟩), ?_⟩
      change Q K (d-1+1) = _
      rw [Nat.sub_add_cancel lo]

variable [Fintype K]

def indices (size : Fintype.card K = 27) : Fin 524 ≃ Index K :=
  Fintype.equivOfCardEq (by simp [Index, Direc, size])

def dirIndices (size : Fintype.card K = 27) : Fin 162 ≃ Direc K :=
  Fintype.equivOfCardEq (by simp [Direc, size])

def columns (size : Fintype.card K = 27) : Fin 524 → Raw K := column ∘ indices size
def dirs (size : Fintype.card K = 27) : Fin 162 → Raw K := denominator ∘ dirIndices size

theorem columns_span (size : Fintype.card K = 27) :
    Submodule.span K (Set.range (columns size)) = original K := by
  rw [columns, Set.range_comp, Equiv.range_eq_univ, Set.image_univ, original_columns]

omit [DecidableEq K] in
theorem inverse_powers (size : Fintype.card K = 27) (r : Point K) :
    gap r ^ 25 = (gap r)⁻¹ ∧ gap r ^ 23 = ((gap r)⁻¹)^3 := by
  constructor
  · apply mul_right_cancel₀ (gap_ne r)
    rw [← pow_succ, periodic size r, inv_mul_cancel₀ (gap_ne r)]
  · apply mul_right_cancel₀ (pow_ne_zero 3 (gap_ne r))
    rw [← pow_add, ← mul_pow, inv_mul_cancel₀ (gap_ne r), one_pow]
    exact periodic size r

/-- All three ranks of the actual columns. The ranks use no external
certificate. Only the field, the lifting ring, and the definition of the
error column are supplied. -/
theorem ranks (A : Lift K O) (p : (3 : K) = 0) (size : Fintype.card K = 27)
    (err : Raw K) (h : IsError A err) :
    finrank K (firstSpace K) = 488 ∧
    finrank K (Submodule.span K (Set.range (columns size))) = 499 ∧
    finrank K (Submodule.span K (Set.range (columns size)) ⊔
      (K ∙ err) : Submodule K (Raw K)) = 500 := by
  rw [first_eq p size, columns_span size, augmented_original A size p h, all_eq p size]
  exact ⟨matrix_488 p size, matrix_499 p size, matrix_500 p size⟩

variable {R T : Type*} [AddCommGroup R] [Module K R] [FiniteDimensional K R]
    [AddCommGroup T] [Module K T]

/-- Lemma 5.3 with the numerical rank hypotheses discharged. -/
theorem obstruction (A : Lift K O) (p : (3 : K) = 0) (size : Fintype.card K = 27)
    (err : Raw K) (h : IsError A err)
    (π : Raw K →ₗ[K] T) (ev : R →ₗ[K] T)
    (dimR : finrank K R ≤ 337)
    (quotient : π.ker ≤ Submodule.span K (Set.range (dirs size)))
    (global : ∀ i, π (columns size i) ∈ ev.range) :
    ev.ker = ⊥ ∧ π err ∉ ev.range := by
  obtain ⟨_, r, r'⟩ := ranks A p size err h
  exact Descent.rank_obstruction π ev (dirs size) (columns size) err dimR quotient global r r'

namespace Cubic

/-- A closed theorem for the two rings and digit representatives in the
program, with no assumptions on a field or a matrix. -/
theorem computed :
    finrank F (firstSpace F) = 488 ∧
    finrank F (Submodule.span F (Set.range (columns card))) = 499 ∧
    finrank F (Submodule.span F (Set.range (columns card)) ⊔
      (F ∙ errorColumn) : Submodule F (Raw F)) = 500 :=
  ranks chosen char3 card errorColumn error_correct

def denSpace : Submodule F (Raw F) := Submodule.span F (Set.range (dirs card))
abbrev Target := Raw F ⧸ denSpace
def project : Raw F →ₗ[F] Target := denSpace.mkQ

theorem project_kernel : project.ker ≤ Submodule.span F (Set.range (dirs card)) := by
  rw [project, Submodule.ker_mkQ]
  exact le_rfl

theorem project_den (i : Direc F) : project (denominator i) = 0 := by
  apply LinearMap.mem_ker.mp
  rw [project, Submodule.ker_mkQ]
  apply Submodule.subset_span
  exact ⟨(dirIndices card).symm i, by rw [dirs, Function.comp_apply, Equiv.apply_symm_apply]⟩

variable {H : Type*} [AddCommGroup H] [Module F H] [FiniteDimensional F H]

omit [FiniteDimensional F H] in
theorem global_columns (ev : H →ₗ[F] Target)
    (ordinarySections : ∀ i t, t < 13 → project (ordinary i t) ∈ ev.range)
    (extraSections : ∀ d, 1 ≤ d → d ≤ 11 → project (Q F d) ∈ ev.range)
    (i : Fin 524) : project (columns card i) ∈ ev.range := by
  rw [columns, Function.comp_apply]
  rcases indices card i with ⟨a,b⟩ | (j | d)
  · exact ordinarySections _ _ b.isLt
  · rw [column, project_den]
    exact ev.range.zero_mem
  · exact extraSections (d.val+1) (by omega) (by omega)

/-- The two assertions of Lemma 5.3 for the concrete evaluation quotient.
The inputs are the upper dimension bound and the geometric assertion
that the indicated polynomial sections and Q sections are global. -/
theorem lemma53 (ev : H →ₗ[F] Target)
    (dim : finrank F H ≤ 337)
    (ordinarySections : ∀ i t, t < 13 → project (ordinary i t) ∈ ev.range)
    (extraSections : ∀ d, 1 ≤ d → d ≤ 11 → project (Q F d) ∈ ev.range) :
    ev.ker = ⊥ ∧ project errorColumn ∉ ev.range :=
  obstruction chosen char3 card errorColumn error_correct project ev dim
    project_kernel (global_columns ev ordinarySections extraSections)

theorem row_count : Fintype.card (Point F) = 702 := by
  change Fintype.card (F × Fˣ) = 702
  rw [Fintype.card_prod, Fintype.card_units, card]

/-- The mixed-characteristic induction of §5.3 with all rank, field and
coefficient-lift computations discharged. H is H⁰(ℛ) and HB is its
counterpart on the cover. The remaining hypotheses are the cohomology
sequence, geometric sections, bundle splittings, projection and local step. -/
theorem no_lift {HB TB : Type*}
    [AddCommGroup HB] [Module F HB] [FiniteDimensional F HB]
    [AddCommGroup TB] [Module F TB]
    (ev : H →ₗ[F] Target) (evB : HB →ₗ[F] TB) (pull : Target →ₗ[F] TB)
    {A U B : Type*}
    [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup B] [Module F B] [FiniteDimensional F B]
    (inc : A →ₗ[F] U) (res : U →ₗ[F] H) (δ : H →ₗ[F] B)
    (incInj : Function.Injective inc) (ex1 : inc.range = res.ker) (ex2 : res.range = δ.ker)
    (hA : finrank F A = 13 + 1 + 4 + 7) (hU : finrank F U = 27 * 13)
    (hB : finrank F B = 11)
    (ordinarySections : ∀ i t, t < 13 → project (ordinary i t) ∈ ev.range)
    (extraSections : ∀ d, 1 ≤ d → d ≤ 11 → project (Q F d) ∈ ev.range)
    {m : ℕ} (d : Fin m → ℤ) (s : Fin m → ℕ) (deg : ℤ) (degpos : 0 < deg)
    (base : finrank F ev.ker = ∑ i, Descent.lineSections (d i))
    (cover : finrank F evB.ker = ∑ i, s i)
    (vanish : ∀ i, deg * d i < 0 → s i = 0)
    {n : ℕ} (c : Fin n → ℤ) (one : (∑ i, Descent.lineSections (c i)) = 1)
    (split : ∀ i, c i = 0 → (∀ j, j ≠ i → c j < 0) →
      ∃ (p : HB →ₗ[F] H) (q : TB →ₗ[F] Target),
        (∀ v, q (evB v) = ev (p v)) ∧ (∀ y, q (pull y) = y))
    (e : ℕ) (epos : 1 ≤ e) (a : F) (unit : a ≠ 0)
    (Good : ℕ → Prop) (start : Good 1)
    (step : ∀ j, 1 ≤ j → j ≤ e → Good j →
      ∃ v : HB, (j < e → evB v = 0) ∧
        (j = e → evB v = a • pull (project errorColumn)) ∧
        (j < e → v = 0 → Good (j + 1))) : False :=
  Descent.no_lift ev evB pull inc res δ incInj ex1 ex2 hA hU hB project
    (dirs card) (columns card) errorColumn project_kernel
    (global_columns ev ordinarySections extraSections) computed.2.1 computed.2.2
    d s deg degpos base cover vanish c one split e epos a unit Good start step


end Cubic
end FP.Rank
