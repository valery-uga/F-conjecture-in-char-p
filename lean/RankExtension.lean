import Rank
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Preservation of the computed ranks under an arbitrary residue field extension. -/

noncomputable section
namespace FP.Rank.Cubic

open Module

variable {ι : Type*} {k : Type*} [Field k] [Algebra F k]

def extend (k : Type*) [Field k] [Algebra F k] (v : ι → F) : ι → k :=
  fun j => algebraMap F k (v j)

theorem extend_independent {J : Type*} [Fintype J] {v : J → ι → F}
    (h : LinearIndependent F v) : LinearIndependent k (extend k ∘ v) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  rw [← Module.forall_dual_apply_eq_zero_iff F]
  intro l
  apply Fintype.linearIndependent_iff.mp h (fun j => l (a j)) _ i
  funext r
  have e := congrArg l (congrFun ha r)
  simp only [Finset.sum_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul, extend,
    Pi.zero_apply, map_sum, map_zero] at e ⊢
  rw [← e]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [mul_comm (a j), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem extend_span_le {S T : Set (ι → F)}
    (h : Submodule.span F S ≤ Submodule.span F T) :
    Submodule.span k (extend k '' S) ≤ Submodule.span k (extend k '' T) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨v, hv, rfl⟩
  have mem : v ∈ Submodule.span F T := h (Submodule.subset_span hv)
  change extend k v ∈ Submodule.span k (extend k '' T)
  clear hv
  induction mem using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero =>
    rw [show extend k (0 : ι → F) = 0 by ext; simp [extend]]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [show extend k (x+y) = extend k x + extend k y by ext; simp [extend]]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [show extend k (a • x) = (algebraMap F k a) • extend k x by ext; simp [extend]]
    exact Submodule.smul_mem _ _ hx

theorem extend_rank [Fintype ι] (S : Set (ι → F)) :
    finrank k (Submodule.span k (extend k '' S)) = finrank F (Submodule.span F S) := by
  let N := Submodule.span F S
  let b := Module.finBasis F N
  let v := N.subtype ∘ b
  have li : LinearIndependent F v :=
    b.linearIndependent.map' N.subtype (LinearMap.ker_eq_bot.mpr N.subtype_injective)
  have eq : Submodule.span F (Set.range v) = N := by
    rw [show Set.range v = N.subtype '' Set.range b from Set.range_comp _ _,
      ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have same : Submodule.span k (extend k '' S) = Submodule.span k (extend k '' Set.range v) :=
    le_antisymm (extend_span_le eq.ge) (extend_span_le eq.le)
  rw [same, ← Set.range_comp, finrank_span_eq_card (extend_independent li), Fintype.card_fin]

theorem extended_ranks (k : Type*) [Field k] [Algebra F k] :
    finrank k (Submodule.span k (Set.range (extend k ∘ columns card))) = 499 ∧
    finrank k (Submodule.span k (Set.range (extend k ∘ columns card)) ⊔
      (k ∙ extend k errorColumn) : Submodule k (Point F → k)) = 500 := by
  have r := extend_rank (k := k) (Set.range (columns card))
  have s := extend_rank (k := k) (Set.range (columns card) ∪ {errorColumn})
  rw [← Set.range_comp, computed.2.1] at r
  rw [Set.image_union, Set.image_singleton, ← Set.range_comp, Submodule.span_union,
    Submodule.span_union, computed.2.2] at s
  exact ⟨r,s⟩

/-- Nonliftability after an arbitrary extension of the residue field,
with the same geometric inputs. The matrix ranks and the error column are
base changed from the concrete calculation. -/
theorem extended_no_lift {H T HB TB : Type*}
    [AddCommGroup H] [Module k H] [FiniteDimensional k H]
    [AddCommGroup T] [Module k T]
    [AddCommGroup HB] [Module k HB] [FiniteDimensional k HB]
    [AddCommGroup TB] [Module k TB]
    (ev : H →ₗ[k] T) (evB : HB →ₗ[k] TB) (pull : T →ₗ[k] TB)
    {A U B : Type*}
    [AddCommGroup A] [Module k A] [FiniteDimensional k A]
    [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    [AddCommGroup B] [Module k B] [FiniteDimensional k B]
    (inc : A →ₗ[k] U) (res : U →ₗ[k] H) (δ : H →ₗ[k] B)
    (incInj : Function.Injective inc) (ex1 : inc.range = res.ker) (ex2 : res.range = δ.ker)
    (hA : finrank k A = 13 + 1 + 4 + 7) (hU : finrank k U = 27 * 13)
    (hB : finrank k B = 11)
    (π : (Point F → k) →ₗ[k] T)
    (quotient : π.ker ≤ Submodule.span k (Set.range (extend k ∘ dirs card)))
    (global : ∀ i, π (extend k (columns card i)) ∈ ev.range)
    {m : ℕ} (d : Fin m → ℤ) (s : Fin m → ℕ) (deg : ℤ) (degpos : 0 < deg)
    (base : finrank k ev.ker = ∑ i, Descent.lineSections (d i))
    (cover : finrank k evB.ker = ∑ i, s i)
    (vanish : ∀ i, deg * d i < 0 → s i = 0)
    {n : ℕ} (c : Fin n → ℤ) (one : (∑ i, Descent.lineSections (c i)) = 1)
    (split : ∀ i, c i = 0 → (∀ j, j ≠ i → c j < 0) →
      ∃ (p : HB →ₗ[k] H) (q : TB →ₗ[k] T),
        (∀ v, q (evB v) = ev (p v)) ∧ (∀ y, q (pull y) = y))
    (e : ℕ) (epos : 1 ≤ e) (a : k) (unit : a ≠ 0)
    (Good : ℕ → Prop) (start : Good 1)
    (step : ∀ j, 1 ≤ j → j ≤ e → Good j →
      ∃ v : HB, (j < e → evB v = 0) ∧
        (j = e → evB v = a • pull (π (extend k errorColumn))) ∧
        (j < e → v = 0 → Good (j + 1))) : False :=
  Descent.no_lift ev evB pull inc res δ incInj ex1 ex2 hA hU hB π
    (extend k ∘ dirs card) (extend k ∘ columns card) (extend k errorColumn) quotient
    global (extended_ranks k).1 (extended_ranks k).2
    d s deg degpos base cover vanish c one split e epos a unit Good start step

end FP.Rank.Cubic
