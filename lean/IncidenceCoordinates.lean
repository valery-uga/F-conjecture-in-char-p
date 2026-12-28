import IncidenceField
import IncidenceRows

namespace FP.Uniform.Incidence
open FP.Uniform.Odd Blocks Numerical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

set_option maxHeartbeats 6000000
theorem reflect17 : reflects t17 rows17 := by
  unfold reflects
  decide +kernel

theorem reflect25 : reflects t25 rows25 := by
  unfold reflects
  decide +kernel

theorem numbering17 (hF : ringChar F ≠ 2) (ho : Fintype.card F = 17) :
    ∃ idx : Label F ≃ Fin 36, Layout idx rows17 z17 w17 m17 := by
  obtain ⟨e,he,h⟩ := coord17 hF ho
  exact ⟨numbering e, make_layout e _ h he rows17 reflect17 rfl z17 w17 m17 rfl rfl rfl⟩

theorem numbering25 (hF : ringChar F ≠ 2) (ho : Fintype.card F = 25) :
    ∃ idx : Label F ≃ Fin 52, Layout idx rows25 z25 w25 m25 := by
  obtain ⟨e,he,h⟩ := coord25 hF ho
  exact ⟨numbering e, make_layout e _ h he rows25 reflect25 rfl z25 w25 m25 rfl rfl rfl⟩

theorem all25 (hF : ringChar F ≠ 2) (ho : Fintype.card F = 25) : Check25 F := by
  obtain ⟨idx,hh⟩ := numbering25 hF ho
  exact check_all25 hF ho (proof25 idx (layout_encoded hF idx hh))

theorem theorem25 (hF : ringChar F ≠ 2) (ho : Fintype.card F = 25) :
    Result (weighted25 hF ho) := theorem_8_18_25 hF ho (all25 hF ho)

theorem degree25 {X : Space} (r : Realization X F)
    (hF : ringChar F ≠ 2) (ho : Fintype.card F = 25) : X.AtDegree (-2*((Fintype.card F:ℚ)+1)) :=
  atDegree r (theorem25 hF ho)

#print axioms theorem25
end FP.Uniform.Incidence
