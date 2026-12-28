import IncidenceLower

/-! Theorem 8.18 with the finite computations discharged in the Lean kernel. -/
namespace FP.Uniform.Incidence
open Finset FP.Uniform.Odd Blocks Numerical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem all17 (hF : ringChar F ≠ 2) (ho : Fintype.card F = 17) : Check17 F := by
  obtain ⟨idx,hl⟩ := numbering17 hF ho
  apply check_all17 hF ho
  apply proof17 hF ho idx (layout_encoded hF idx hl)
  · intro T ht
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    exact (catalog_matches hF ho hl i).2 T hi
  · rw [pieces_count]
    exact (catalog_matches hF ho hl (firstBlock F)).1

theorem theorem17 (hF : ringChar F ≠ 2) (ho : Fintype.card F = 17) :
    Result (weighted17 hF ho) := theorem_8_18_17 hF ho (all17 hF ho)

theorem degree17 {X : Space} (r : Realization X F)
    (hF : ringChar F ≠ 2) (ho : Fintype.card F = 17) : X.AtDegree (-2*((Fintype.card F:ℚ)+1)) :=
  atDegree r (theorem17 hF ho)

theorem weighted_degree {X : Space} (r : Realization X F)
    (hF : ringChar F ≠ 2) (ho : Fintype.card F = 17 ∨ Fintype.card F = 25) :
    X.AtDegree (-2*((Fintype.card F:ℚ)+1)) := by
  rcases ho with h|h
  · exact degree17 r hF h
  · exact degree25 r hF h

theorem large_degree {X : Space} (r : Realization X F)
    (hF : ringChar F ≠ 2) (ho : 25 < Fintype.card F ∨ Fintype.card F = 17 ∨
      Fintype.card F = 19 ∨ Fintype.card F = 23 ∨ Fintype.card F = 25) :
    X.AtDegree (-2*((Fintype.card F:ℚ)+1)) := by
  rcases ho with h|h|h|h|h
  · exact uniform_atDegree r hF (.inl h)
  · exact degree17 r hF h
  · exact uniform_atDegree r hF (.inr (.inl h))
  · exact uniform_atDegree r hF (.inr (.inr h))
  · exact degree25 r hF h

#print axioms theorem17
#print axioms weighted_degree
#print axioms large_degree
end FP.Uniform.Incidence
