import ProjectLiftContacts
import ProjectLiftComponent

/-!
# Paired-power nonlifting, including sparse projections

This proof is relative to an explicit geometric interface. The objects
`Family` refer to effective generic cycles and their flat specializations.
`Cover` refers to lifts of the map after finite covers. Specialization of
the pushforward is the pushforward of the special fiber. The component
interface is detailed in ProjectLiftData, ProjectLiftDiv and ProjectLiftGraph.
These files do not construct schemes or a moduli space.
-/
namespace FP.ProjectLift
open FP.Pencil FP.Projected FP.SpecialMap FP.BoundaryPencil Finset
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {T : Finset (Option F)}
local notation "q" => Fintype.card F

open scoped Classical in
structure Geometry (T : Finset (Option F)) where
  Family : Type 1
  cycle : Family → Cycle
  component : (∀ (H : Type) [Field H] (σ : F →+* H), Immersed T σ) →
    Sample.CheckedContacts T → ∀ o : Option F → Option ↥T, Sorted o →
    ∀ (f : Family) (i : (cycle f).J), 0 < (cycle f).m i (cycle f).target →
    (∀ t, t ≠ (cycle f).target → (cycle f).m i t = 0) →
    ∃ C : Component T ((cycle f).m i (cycle f).target),
      ∀ u, ∑ x, C.t x u = (cycle f).m i (cycle f).target *
        ∑ r : Sample.ContactIndex T, if kind o r = u then (1:ℤ) else 0
  Cover : Type 1
  degree : Cover → ℤ
  finite : ∀ g, 0 < degree g
  push : Cover → Family
  commute : ∀ g t, ∑ j, (cycle (push g)).n j * (cycle (push g)).m j t =
    degree g * (if t = (cycle (push g)).target then 1 else 0)

def Geometry.specializes (geo : Geometry T) :=
  ∃ f : geo.Family, ∃ e : ℤ, 0 < e ∧ (geo.cycle f).supported e

theorem no_specialization (hF : ringChar F ≠ 2) (hm : 8 ≤ T.card)
    (hs : Sample.NonliftingSigns T ∨ q/2+1 < T.card) (geo : Geometry T) :
    ¬ geo.specializes := by
  rintro ⟨f,e,he,hsp⟩
  obtain ⟨i,hi,honly⟩ := (geo.cycle f).component he hsp
  obtain ⟨o,ho⟩ := omission (fun x : ↥T => x.val) Subtype.val_injective
  obtain ⟨C,flat⟩ := geo.component (fun _ _ σ => immersed hF hm hs σ) (Sample.checked hF hm)
    o (sorted o ho) f i hi honly
  have hk : (Fintype.card (Option F) : ℤ) = 2*((q/2+1 : ℕ) : ℤ) := by
    rw [Fintype.card_option]
    have hh := FiniteField.odd_card_of_char_ne_two hF
    omega
  let cnt := Projected.contacts (fun x : ↥T => x.val) o ho hk C.t C.eff
    (e := (geo.cycle f).m i (geo.cycle f).target) (fun u => by rw [flat,count])
  exact C.impossible hF hm hs hi cnt rfl

theorem no_lift (hF : ringChar F ≠ 2) (hm : 8 ≤ T.card)
    (hs : Sample.NonliftingSigns T ∨ q/2+1 < T.card) (geo : Geometry T) :
    IsEmpty geo.Cover := by
  classical
  refine ⟨fun g => no_specialization hF hm hs geo ⟨geo.push g,geo.degree g,geo.finite g,?_⟩⟩
  intro t
  rw [geo.commute]
  split <;> simp

theorem full (hF : ringChar F ≠ 2) (hq : 7 ≤ q)
    (geo : Geometry (univ : Finset (Option F))) :
    ¬ geo.specializes ∧ IsEmpty geo.Cover := by
  have hm : 8 ≤ (univ : Finset (Option F)).card := by rw [card_univ,Fintype.card_option];omega
  have hs : q/2+1 < (univ : Finset (Option F)).card := by rw [card_univ,Fintype.card_option];omega
  exact ⟨no_specialization hF hm (.inr hs) geo,no_lift hF hm (.inr hs) geo⟩

/-- Use the very same projection and height as in the logarithmic bound.
All the discarded parameters remain in the contacts for nonlifting. -/
theorem supplement (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hq : 140000000 ≤ Fintype.card F) :
    ∃ (T R : Finset (Option F)) (g : Sample.Good T R) (ht : 8 ≤ T.card),
      Fintype.card (Sample.Marks T) = 2*Asymptotic.m (Fintype.card F) ∧
      Intersection.liftedDegree (Sample.height g ht) (Sample.contacts T)
        ((Fintype.card F/2:ℕ):ℚ) < 0 ∧
      (∀ A B C D, BinF.Part A B C D → 0 ≤ Intersection.fDegree (Sample.height g ht) A B C D) ∧
      ∀ geo : Geometry T, ¬ geo.specializes ∧ IsEmpty geo.Cover := by
  obtain ⟨T,R,g,ht,hs,_,size,_,neg,nef⟩ := Sample.supplement F hF hq
  exact ⟨T,R,g,ht,size,neg,nef,fun geo =>
    ⟨no_specialization hF ht (.inl hs) geo,no_lift hF ht (.inl hs) geo⟩⟩

end
end FP.ProjectLift
