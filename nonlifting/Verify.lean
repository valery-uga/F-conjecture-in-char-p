import ProjectLiftForms
import Obstruction
import RankExtension
import FiveRealization
import Mathlib.Data.ZMod.Basic

/-!
Nonlifting supplement. Run `sh check.sh --nonlifting` from the lean directory.
The printed types display the geometric hypotheses of each implication.
-/

namespace FP.Five

/-- Forget the twelve single marks. The remaining fourteen pairs suffice
for the automatic sign criterion over the field of order 25. -/
theorem nonlifting {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (e : Fin 25 ≃ F) (hF : ringChar F ≠ 2) (ho : Fintype.card F = 25)
    (geo : ProjectLift.Geometry (fullPairs e)) {Cover : Type*}
    (forget : (∀ z ∈ fullPairs e, ∀ b, ∃ v, mark e v = (z,b)) → Cover → geo.Cover) :
    IsEmpty Cover := by
  obtain ⟨hm, hs⟩ := projection_size e ho
  have no := ProjectLift.no_lift hF hm (.inr hs) geo
  exact ⟨fun c => no.false (forget (fun z hz => ((projected e).2 z).mp hz) c)⟩

end FP.Five

namespace FP.Seven

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Forgetting the section at infinity projects a putative lift of
the seventeen-mark map to a lift of the full paired power curve. -/
theorem nonlifting (geo : ProjectLift.Geometry (Finset.univ : Finset (Option (ZMod 7))))
    {Cover : Type*} (forget : Cover → geo.Cover) : IsEmpty Cover := by
  have hF : ringChar (ZMod 7) ≠ 2 := by rw [ringChar.eq (ZMod 7) 7]; decide
  have no := (ProjectLift.full hF (ZMod.card 7).ge geo).2
  exact ⟨fun c => no.false (forget c)⟩

end FP.Seven

-- Paired powers, the two forgetful arguments and the logarithmic sample.
#check FP.ProjectLift.arbitrary_forms
#check FP.ProjectLift.no_specialization
#check FP.ProjectLift.no_lift
#check FP.ProjectLift.full
#check FP.Five.nonlifting
#check FP.Seven.nonlifting
#check FP.ProjectLift.supplement

-- Characteristic two.
#check FP.Obstruction.sign_check
#check FP.Obstruction.obstruction
#check FP.Obstruction.no_lift
#check FP.Obstruction.no_ray

-- Characteristic three.
#check FP.Rank.Cubic.computed
#check FP.Rank.Cubic.lemma53
#check FP.Rank.Cubic.extended_ranks
#check FP.Rank.Cubic.no_lift
#check FP.Rank.Cubic.extended_no_lift
