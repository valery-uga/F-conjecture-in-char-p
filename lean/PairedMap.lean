import PairedMapBoundary

/-! Proposition 3.3 on the full paired-power map. All boundary points
and all affine parameters outside the finite field are included. -/
namespace FP.PairedMap
open FP.Blocks FP.Uniform.Incidence FP.Numerical
noncomputable section

variable {F K : Type} [Field F] [Fintype F] [DecidableEq F] [Field K]
    {X : Space} {G : IntersectionFacts X F} {ι : F →+* K} (R : MapFacts G ι)
    (hF : ringChar F ≠ 2)

include hF
section Points
variable [Infinite K]
theorem interior {x : K} (hx : ∀ i, ι i ≠ x) :
    R.interior (R.image G.curve (some x)) :=
  R.distinct _ _ (R.classify _ (charts ι hF)) x (distinct ι hF hx)

theorem hit (z : Option F) (b : Bool) (t : Option K) :
    R.boundary (blocks z b) (R.image G.curve t) ↔ t = z.map ι := by
  refine ⟨?_,fun h => h.symm ▸ (boundary_support R hF z z b).mpr rfl⟩
  intro hb
  rcases dichotomy ι t with ⟨w,rfl⟩|⟨x,rfl,hx⟩
  · exact congrArg (Option.map ι) ((boundary_support R hF z w b).mp hb)
  · exact False.elim (R.disjoint _ (stable hF z b) _ hb (interior R hF hx))

theorem interior_iff (t : Option K) :
    R.interior (R.image G.curve t) ↔ ∀ z : Option F, t ≠ z.map ι := by
  constructor
  · intro hi z he
    exact R.disjoint _ (stable hF z true) _ ((hit R hF z true t).mpr he) hi
  · intro hn
    rcases dichotomy ι t with ⟨z,h⟩|⟨x,rfl,hx⟩
    · exact False.elim (hn z h)
    · exact interior R hF hx

theorem injective : Function.Injective (R.image G.curve) := by
  intro t u h
  rcases dichotomy ι t with ⟨z,rfl⟩|⟨x,rfl,hx⟩
  · have hb := (hit R hF z true (z.map ι)).mpr rfl
    rw [h] at hb
    exact ((hit R hF z true u).mp hb).symm
  rcases dichotomy ι u with ⟨w,rfl⟩|⟨y,rfl,hy⟩
  · have hb := (hit R hF w true (w.map ι)).mpr rfl
    rw [← h] at hb
    exact (hit R hF w true (some x)).mp hb
  · apply congrArg some
    exact separate ι hF x y (R.iso _ _ (R.classify _ (charts ι hF)) x y
      (distinct ι hF hx) (distinct ι hF hy) h)

theorem tangent_injective (t : Option K) :
    ¬ R.stationary G.curve t := by
  rcases dichotomy ι t with ⟨z,rfl⟩|⟨x,rfl,hx⟩
  · exact boundary_moving R hF z
  · exact fun h => moving ι hF hx (R.trivial _ _ (R.classify _ (charts ι hF)) x
      (distinct ι hF hx) h)

theorem meets_interior : ∃ t, R.interior (R.image G.curve t) := by
  obtain ⟨x,hx⟩ := off_field ι
  exact ⟨some x,interior R hF hx⟩

end Points

theorem proposition_3_3 [IsAlgClosed K] :
    R.closedImmersion G.curve ∧ ∃ t, R.interior (R.image G.curve t) :=
  ⟨R.criterion inferInstance _ _ (R.classify _ (charts ι hF)) (injective R hF)
    (tangent_injective R hF),meets_interior R hF⟩

end
end FP.PairedMap
