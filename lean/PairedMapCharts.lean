import PairedMapJets
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Compatibility of the global affine formula for the map with the
sections in the two types of local coordinates used for contact orders. -/
namespace FP.PairedMap
open FP.Blocks FP.Four Polynomial
noncomputable section
variable {F K : Type} [Field F] [Fintype F] [Field K]
local notation "q" => Fintype.card F

/-- The fiber coordinate for the line bundle of degree q/2 is changed
by multiplication by the q/2 power of the inverse affine coordinate. -/
structure Charts (P : Label F → F[X]) : Prop where
  degree : ∀ i, (P i).natDegree ≤ q/2
  distinct : Function.Injective P
  affine : ∀ (E : Type) [Field E] (σ : F →+* E) (i : Label F) (z : F) (x : E),
    (sectionAt (some z) i).eval₂ σ x = (P i).eval₂ σ (σ z+x)
  infinity : ∀ (E : Type) [Field E] (σ : F →+* E) (i : Label F) (x : E), x ≠ 0 →
    (sectionAt none i).eval₂ σ x = x^(q/2)*(P i).eval₂ σ x⁻¹

theorem degree (i : Label F) : (formula i).natDegree ≤ q/2 := by
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_pow]
  have h : (C (Blocks.coeff i.1).1 + C (Blocks.coeff i.1).2 * X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  simpa only [mul_one] using Nat.mul_le_mul_left (q/2) h

theorem off_field [Infinite K] (ι : F →+* K) : ∃ t, ∀ i, ι i ≠ t := by
  obtain ⟨x,hx⟩ := (Set.finite_range ι).exists_notMem
  exact ⟨x,fun i he => hx ⟨i,he⟩⟩

theorem charts [Infinite K] (ι : F →+* K) (hF : ringChar F ≠ 2) :
    Charts (formula (F := F)) := by
  refine ⟨degree,?_,?_,?_⟩
  · obtain ⟨x,hx⟩ := off_field ι
    exact fun i j h => distinct ι hF hx (congrArg (fun p : F[X] => p.eval₂ ι x) h)
  · intro E _ σ i z x
    simp only [formula,sectionAt,ev,slope,pt,atPoint,eval₂_mul,eval₂_add,
      eval₂_pow,eval₂_C,eval₂_X,eval₂_one,map_mul,map_one,map_add]
    ring
  · intro E _ σ i x hx
    simp only [formula,sectionAt,ev,slope,pt,atPoint,eval₂_mul,eval₂_add,
      eval₂_pow,eval₂_C,eval₂_X,eval₂_one,eval₂_zero,map_mul,map_one,map_zero,map_add]
    rw [mul_left_comm (x^(q/2)), ← mul_pow]
    congr 2
    field_simp
    ring

omit [Fintype F] in
theorem dichotomy (ι : F →+* K) (t : Option K) :
    (∃ z : Option F, t = z.map ι) ∨ (∃ x, t = some x ∧ ∀ i, ι i ≠ x) := by
  cases t with
  | none => exact .inl ⟨none,rfl⟩
  | some x =>
    by_cases h : ∃ i, ι i = x
    · obtain ⟨i,rfl⟩ := h
      exact .inl ⟨some i,rfl⟩
    · exact .inr ⟨x,rfl,not_exists.mp h⟩
end
end FP.PairedMap
