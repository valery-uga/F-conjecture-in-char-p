import ThreeMapDegrees
import ThreeMapField
import ThreeTest

/-! Geometric and numerical assertions of Theorem 5.1 before the
nonlifting assertion. Only F-nefness uses the remaining finite tests. -/
noncomputable section
namespace FP.Three
open Descent Finset Numerical

def correctedHeight : Height := corrected table.h

theorem corrected_symmetric (A : S) : correctedHeight Aᶜ = correctedHeight A := by
  simp [correctedHeight,corrected,table.symmetry,or_comm]

def numbering : Fin 54 ≃ K × Bool :=
  (Fintype.equivFinOfCardEq (by simp [Rank.Cubic.card])).symm

variable {M : Space} (G : IntersectionFacts M)

def divisor : M.Divisor := G.divisor correctedHeight

/-- Integral presentation in the boundary and cotangent classes. -/
def IntegralPresentation (D : M.Divisor) : Prop :=
  ∃ g : Height, (∀ A, g Aᶜ = g A) ∧ D = G.divisor g

theorem integral : IntegralPresentation G (divisor G) :=
  ⟨correctedHeight,corrected_symmetric,rfl⟩

theorem actual_degree : M.degree (divisor G) (curve G) = -4248000 := by
  change M.degree ((realization G numbering).D correctedHeight)
    (realization G numbering).f = _
  rw [(realization G numbering).contacts _ corrected_symmetric,correctedHeight,degree_verified]
  norm_num

theorem nonconstant : ¬M.Constant (curve G) := by
  intro h
  have hh := M.degree_constant (divisor G) (curve G) h
  rw [actual_degree] at hh
  norm_num at hh

/-- The degree argument from the paper. By the projection formula the
degree over the image is a common factor of all boundary degrees. -/
theorem boundary_factor (n : ℕ)
    (factor : ∀ A ∈ splits, ∃ k : ℤ,
      M.degree (G.divisor (boundary A)) (curve G) = ((n:ℤ) * k : ℤ)) :
    n = 1 := by
  obtain ⟨k,hk⟩ := factor _ (in_splits (0,true))
  rw [delta_block] at hk
  have h : (1 : ℤ) = n * k := by exact_mod_cast hk
  exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp ⟨k,by rw [Nat.cast_one,h]⟩)

/-- The field is the pullback of the function field of the image, viewed
inside K(t). The standard four-point forgetful map gives membership for
the cross ratios with any fourth finite mark. No hypothesis that those
functions generate the field is needed. -/
structure MapFacts {M : Space} (G : IntersectionFacts M) where
  overK : M.Curve → Prop
  interior : M.Curve → Option K → Prop
  imageField : M.Curve → IntermediateField K (RatFunc K)
  defined : ∀ d f h, overK (G.family d f h)
  distinct : ∀ d f h t, Function.Injective (coordinate d f t) → interior (G.family d f h) t
  forget : ∀ d f h i, i ≠ 0 → i ≠ 1 → ratio f i ∈ imageField (G.family d f h)

variable (R : MapFacts G)

theorem birational : R.imageField (curve G) = ⊤ := by
  apply field_top
  intro i
  by_cases h : i = 0
  · subst i
    rw [ratio,sub_self,zero_div]
    exact zero_mem _
  by_cases h' : i = 1
  · subst i
    rw [ratio,div_self (sub_ne_zero.mpr ((generic_injective simple).ne one_ne_zero))]
    exact one_mem _
  exact R.forget 12 sections (stable simple) i h h'

theorem geometric :
    R.overK (curve G) ∧ R.interior (curve G) none ∧ R.imageField (curve G) = ⊤ ∧
      IntegralPresentation G (divisor G) ∧ M.degree (divisor G) (curve G) = -4248000 :=
  ⟨R.defined 12 sections (stable simple),
   R.distinct 12 sections (stable simple) none infinity_injective,
   birational G R, integral G, actual_degree G⟩

theorem f_margin (C : SquareTests table) (P : Pairs table) (F : M.Curve) (hf : M.IsF F) :
    893 ≤ M.degree (divisor G) F := by
  obtain ⟨A,B,D,ab,ad,bd,a,b,d,e,he⟩ := G.flags F hf
  rw [divisor,he _ corrected_symmetric,correctedHeight]
  have h := corrected_fnefOfSquares (square_inputs C P) ab ad bd a b d e
  have h' : 893 ≤ corrected table.h (A ∪ B) + corrected table.h (A ∪ D) +
      corrected table.h (B ∪ D) - corrected table.h A - corrected table.h B -
      corrected table.h D - corrected table.h (A ∪ B ∪ D)ᶜ := by omega
  exact_mod_cast h'

theorem f_nef (C : SquareTests table) (P : Pairs table) : M.FNef (divisor G) :=
  fun F hf => le_trans (by norm_num : (0 : ℚ) ≤ 893) (f_margin G C P F hf)

theorem theorem_5_1_of_squares (C : SquareTests table) (P : Pairs table) :
    R.overK (curve G) ∧ R.imageField (curve G) = ⊤ ∧ (∃ t, R.interior (curve G) t) ∧
    IntegralPresentation G (divisor G) ∧ M.FNef (divisor G) ∧
    M.degree (divisor G) (curve G) = -4248000 := by
  obtain ⟨k,t,b,g,h⟩ := geometric G R
  exact ⟨k,b,⟨none,t⟩,g,f_nef G C P,h⟩

theorem theorem_5_1 (C : Tests table) (P : Pairs table) :
    R.overK (curve G) ∧ R.imageField (curve G) = ⊤ ∧ (∃ t, R.interior (curve G) t) ∧
    IntegralPresentation G (divisor G) ∧ M.FNef (divisor G) ∧
    M.degree (divisor G) (curve G) = -4248000 :=
  theorem_5_1_of_squares G R C.squareTests P

include G in
theorem at_degree (C : SquareTests table) (P : Pairs table) : M.AtDegree (-4248000) :=
  ⟨divisor G,curve G,f_nef G C P,actual_degree G⟩

#print axioms geometric
#print axioms boundary_factor
#print axioms theorem_5_1
end FP.Three
