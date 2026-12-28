import TwoRealization
import FiveBoundary
import ProjectLift

/-! The characteristic two and five maps. In both examples we use a
parameter outside the finite field to witness the interior condition. -/
namespace FP.Two
open Numerical

theorem off_field {E : Type} [Field E] (ι : K →+* E)
    (t : E) (ht : ∀ x, ι x ≠ t) : Function.Injective (fun i => finiteSection ι i t) := by
  intro i j he
  change finiteSection ι i t = finiteSection ι j t at he
  by_contra hn
  have hz := sub_eq_zero.mpr he
  by_cases e : a i = a j
  · obtain ⟨hc,h,_⟩ := same_slope ι hn e
    exact hc ((h t).symm.trans hz)
  obtain ⟨r,s,_,hc,h⟩ := roots ι e
  rw [h] at hz
  exact (mul_ne_zero (mul_ne_zero hc (sub_ne_zero.mpr (ht r).symm))
    (sub_ne_zero.mpr (ht s).symm)) hz

/-- The first rule is the section criterion applied to the forgetful
map to four marks. The last label is the section at infinity. -/
structure MapFacts {X : Space} (G : IntersectionFacts X) (E : Type)
    [Field E] (ι : K →+* E) where
  closedImmersion : X.Curve → Prop
  interior : X.Curve → E → Prop
  forget : ∀ a b c d : E, a*d-b*c ≠ 0 →
    (∀ t : E, (finiteSection ι 8 t - finiteSection ι 0 t)*(c*t+d) =
       (finiteSection ι 4 t - finiteSection ι 0 t)*(a*t+b)) → closedImmersion G.curve
  distinct : ∀ t : E, Function.Injective (fun i => finiteSection ι i t) → interior G.curve t

theorem theorem_4_1 {X : Space} (G : IntersectionFacts X) {E : Type}
    [Field E] [Infinite E] {ι : K →+* E} (R : MapFacts G E ι) :
    R.closedImmersion G.curve ∧ (∃ t, R.interior G.curve t) ∧
      X.FNef (G.divisor (h D)) ∧ X.degree (G.divisor (h D)) G.curve = -2 := by
  obtain ⟨t,ht⟩ := (Set.finite_range ι).exists_notMem
  refine ⟨R.forget (ι u*ι u) (ι u) 1 1 (cross_ratio ι).1 ?_,
    ⟨t,R.distinct t (off_field ι t (fun x he => ht ⟨x,he⟩))⟩,witness G⟩
  simpa only [one_mul] using (cross_ratio ι).2

end FP.Two

namespace FP.Five
open Numerical Finset
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (e : Fin 25 ≃ F)

noncomputable def multiplicityAt (b : L) := ∑ p : Blocks.Contact F,
  if records e p = support b ∨ records e p = (support b)ᶜ then (1 : ℕ) else 0

/-- A degree over the image divides every pulled-back boundary number.
A lift after a finite cover projects to one after forgetting single marks. -/
structure MapFacts {X : Space} (G : IntersectionFacts X F)
    (E : Type) [Field E] (ι : F →+* E) where
  degree : X.Curve → ℕ
  interior : X.Curve → E → Prop
  pullback : ∀ b, degree (G.curve (mark e)) ∣ multiplicityAt e b
  distinct : ∀ t : E, Function.Injective (fun v => Blocks.sectionValue ι t (mark e v)) →
    interior (G.curve (mark e)) t
  cover : X.Curve → Type 1
  geo : ProjectLift.Geometry (fullPairs e)
  forget : (∀ z ∈ fullPairs e, ∀ b, ∃ v, mark e v = (z,b)) →
    cover (G.curve (mark e)) → geo.Cover

theorem theorem_6_1 {X : Space} (G : IntersectionFacts X F)
    {E : Type} [Field E] [Infinite E] {ι : F →+* E} (R : MapFacts e G E ι)
    (he : Coordinates e) (hF : ringChar F ≠ 2) (ho : Fintype.card F = 25) (tests : Buckets) :
    R.degree (G.curve (mark e)) = 1 ∧ (∃ t, R.interior (G.curve (mark e)) t) ∧
    IsEmpty (R.cover (G.curve (mark e))) ∧ X.FNef (G.divisor h) ∧
    X.degree (G.divisor h) (G.curve (mark e)) = -96 := by
  have div := R.pullback 0
  rw [multiplicityAt,boundary e he] at div
  obtain ⟨t,ht⟩ := (Set.finite_range ι).exists_notMem
  have inj := Blocks.no_other_collisions ι hF (x:=t) (fun x hx => ht ⟨x,hx⟩)
  refine ⟨Nat.eq_one_of_dvd_one div,⟨t,R.distinct t (inj.comp (mark_inj e))⟩,?_,
    witness e G he ho tests⟩
  have h0 := projection_size e ho
  have no := ProjectLift.no_lift hF h0.1 (.inr h0.2) R.geo
  exact ⟨fun z => no.false (R.forget (fun u hu => ((projected e).2 u).mp hu) z)⟩

end FP.Five
