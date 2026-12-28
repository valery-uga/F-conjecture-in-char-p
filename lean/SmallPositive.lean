import StarSurface
import SmallMaps
import ThreeMapFinal
import FiveTestReduced

/-! The same test map carries both the negative degree and the map
properties. None of the statements here asks for data about liftings. -/
namespace FP.Five
open Numerical Finset
variable {M : Space} {F E : Type} [Field F] [Fintype F] [DecidableEq F] [Field E]
  (e : Fin 25 ≃ F) (G : Family M F)

open scoped Classical in
noncomputable def boundaryHeight (b : L) (S : Set V) : ℤ :=
  if S = block b ∨ S = (block b)ᶜ then 1 else 0

theorem boundarySym (b : L) (S : Set V) : boundaryHeight b Sᶜ = boundaryHeight b S := by
  have a : Sᶜ = block b ↔ S = (block b)ᶜ := compl_eq_comm.trans eq_comm
  simp only [boundaryHeight, a,compl_inj_iff,or_comm]

theorem boundaryCoe (b : L) (S : Finset V) :
    boundaryHeight b S = if S = support b ∨ S = (support b)ᶜ then 1 else 0 := by
  simp only [boundaryHeight,← coe_inj,coe_compl,support_set]

theorem smallBoundary (b : L) (S : Finset V) (h : S.card ≤ 1) :
    boundaryHeight b S = 0 := by
  rw [boundaryCoe,if_neg]
  have := stable b
  rintro (rfl|rfl) <;> omega

theorem boundaryDegreeOne (he : Coordinates e) (hF : ringChar F ≠ 2)
    (ho : Fintype.card F = 25) (b : L) :
    M.degree (G.system.divisor (Surface.integral (boundaryHeight b))) (G.curve (mark e)) = 1 := by
  have hz : boundaryHeight b ∅ = 0 := by
    simpa only [coe_empty] using smallBoundary b ∅ (by simp)
  have eq := (geometric G hF).sections ho (mark e) (mark_inj e)
    (boundaryHeight b) (boundarySym b) hz
  refine eq.trans ?_
  have hs (i : V) := smallBoundary b {i} (by simp)
  simp only [Intersection.liftedDegree,hs,Int.cast_zero,zero_mul,sum_const_zero,sub_zero]
  change ∑ p, (boundaryHeight b (records e p) : ℚ) = 1
  simp only [boundaryCoe,occurs e he]
  simp

/-- The projection formula on arbitrary integral divisors and the
open configuration criterion for a family marked by sections. -/
structure MapCriteria (ι : F →+* E) where
  degree : M.Curve → ℕ
  interior : M.Curve → E → Prop
  pullback : ∀ f, ¬ M.Constant f → ∀ w : Set V → ℤ, (∀ S, w Sᶜ = w S) →
    ∃ k : ℤ, M.degree (G.system.divisor (Surface.integral w)) f = ((degree f : ℤ) * k : ℤ)
  distinct : ∀ t : E, Function.Injective (fun v => Blocks.sectionValue ι t (mark e v)) →
    interior (G.curve (mark e)) t

variable {ι : F →+* E} (R : MapCriteria e G ι)

theorem degree_unconditional (he : Coordinates e) (hF : ringChar F ≠ 2)
    (ho : Fintype.card F = 25) :
    M.degree (G.system.divisor (Surface.integral h)) (G.curve (mark e)) = -96 := by
  have hw := (geometric G hF).sections ho (mark e) (mark_inj e) h cost.symm empty_height
  change M.degree (G.system.divisor (Surface.integral h)) (G.curve (mark e)) =
    Intersection.liftedDegree height (records e) ((Fintype.card F/2 : ℕ) : ℚ) at hw
  rw [hw,show ((Fintype.card F/2 : ℕ) : ℚ) = 12 by rw [ho]; norm_num]
  exact pairing e he ho

theorem map_and_degree [Infinite E] (he : Coordinates e) (hF : ringChar F ≠ 2)
    (ho : Fintype.card F = 25) :
    R.degree (G.curve (mark e)) = 1 ∧ (∃ t, R.interior (G.curve (mark e)) t) ∧
    (∀ S, ∃ z : ℤ, Surface.integral h S = (z:ℚ)) ∧
    M.degree (G.system.divisor (Surface.integral h)) (G.curve (mark e)) = -96 := by
  have nc : ¬ M.Constant (G.curve (mark e)) := by
    intro hc
    have eq := M.degree_constant (G.system.divisor (Surface.integral h)) _ hc
    rw [degree_unconditional e G he hF ho] at eq
    norm_num at eq
  obtain ⟨k,factor⟩ := R.pullback _ nc (boundaryHeight 0) (boundarySym 0)
  rw [boundaryDegreeOne e G he hF ho] at factor
  have v : (1:ℤ) = R.degree (G.curve (mark e)) * k := by exact_mod_cast factor
  have div : R.degree (G.curve (mark e)) ∣ 1 :=
    Int.natCast_dvd_natCast.mp ⟨k,by rw [Nat.cast_one,v]⟩
  obtain ⟨t,ht⟩ := (Set.finite_range ι).exists_notMem
  have inj := Blocks.no_other_collisions ι hF (x:=t) (fun x hx => ht ⟨x,hx⟩)
  exact ⟨Nat.eq_one_of_dvd_one div,⟨t,R.distinct t (inj.comp (mark_inj e))⟩,
    fun _ => ⟨_,rfl⟩,degree_unconditional e G he hF ho⟩

theorem theorem_6_1_numerical [Infinite E] (he : Coordinates e) (hF : ringChar F ≠ 2)
    (ho : Fintype.card F = 25) (tests : Test.Reduced) :
    R.degree (G.curve (mark e)) = 1 ∧ (∃ t, R.interior (G.curve (mark e)) t) ∧
    (∀ S, ∃ z : ℤ, Surface.integral h S = (z:ℚ)) ∧
    M.FNef (G.system.divisor (Surface.integral h)) ∧
    M.degree (G.system.divisor (Surface.integral h)) (G.curve (mark e)) = -96 := by
  obtain ⟨b,i,c,d⟩ := map_and_degree e G R he hF ho
  exact ⟨b,i,c,(witness e (geometric G hF) he ho (Test.buckets tests)).1,d⟩

end FP.Five

namespace FP.Two
open Numerical
theorem positive {M : Space} (G : SurfaceFacts M)
    {E : Type} [Field E] [Infinite E] {ι : K →+* E}
    (R : MapFacts (geometric G) E ι) :
    R.closedImmersion G.curve ∧ (∃ t, R.interior G.curve t) ∧
    (∀ S, ∃ z : ℤ, Surface.integral (h D) S = (z:ℚ)) ∧
    M.FNef (G.system.divisor (Surface.integral (h D))) ∧
    M.degree (G.system.divisor (Surface.integral (h D))) G.curve = -2 := by
  obtain ⟨a,b,c,d⟩ := theorem_4_1 (geometric G) R
  exact ⟨a,b,fun _ => ⟨_,rfl⟩,c,d⟩
end FP.Two

namespace FP.Seven.Geometry
open Numerical
theorem positive {M : Space} (G : SurfaceFacts M)
    {E : Type} [Field E] [Infinite E] {ι : F →+* E}
    (R : MapFacts (geometric G) ι) :
    R.closedImmersion (G.curve forms) ∧
    (∃ p, R.interior (R.image (G.curve forms) p)) ∧
    (∀ S, ∃ z : ℤ, weight S = (z:ℚ)) ∧
    M.FNef (G.system.divisor weight) ∧
    M.degree (G.system.divisor weight) (G.curve forms) = -1 :=
  ⟨embedding R,meets_interior R,fun _ => ⟨_,rfl⟩,witness (geometric G)⟩
end FP.Seven.Geometry

#print axioms FP.Two.positive
#print axioms FP.Three.geometric
#print axioms FP.Five.map_and_degree
#print axioms FP.Seven.Geometry.positive
