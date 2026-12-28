import ProjectLiftParam
import ProjectLiftDiv

/-! Geometric inputs for the paired-power nonlifting calculation.
These are data for an individual component, not additional axioms. -/
namespace FP.ProjectLift
open FP.Pencil FP.Projected FP.SpecialMap FP.BoundaryPencil Finset
noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {T : Finset (Option F)}
local notation "q" => Fintype.card F

/-- The tests for regularity of the map, reduction to a diagonal
rescaling of the power curve, and smoothness of its ambient surface. -/
structure RegularMap {R O K L k E : Type} [CommRing R] [CommRing O] [Field K] [Field L]
    [Field k] [Field E] {D : Diagram R O K L k E} (p : Point D (A T) (B T)) {i j l : ↥T}
    (f : Framing D p.coeffB p.coeffC i j l) : Prop where
  localEq : ∀ m, value (p.Q f) (D.u (f.s m)) (D.u (f.t m)) = p.Z f m ^ 2
  units : ∀ m, IsUnit (p.Z f m)
  diagonal : ∀ m, ∃ h : k, h ≠ 0 ∧ D.red (p.Z f m) * p.ℓ i p.x =
      2*D.j h*coords q (p.σ ∘ A T) (p.σ ∘ B T) p.x m
  immersion : ∀ (H : Type) [Field H] (σ : F →+* H), Immersed T σ
  generic : Jacobian (D.v ∘ f.s) (D.v ∘ f.t)
  special : Jacobian (D.w ∘ f.s) (D.w ∘ f.t)

theorem regularMap {R O K L k E : Type} [CommRing R] [CommRing O] [Field K] [CharZero K]
    [Field L] [Field k] [Field E] {D : Diagram R O K L k E} (p : Point D (A T) (B T))
    {i j l : ↥T} (f : Framing D p.coeffB p.coeffC i j l)
    (hF : ringChar F ≠ 2) (hm : 8 ≤ T.card)
    (hs : Sample.NonliftingSigns T ∨ q/2+1 < T.card) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    RegularMap p f := by
  have h2 : (2:k) ≠ 0 := by
    intro he
    exact Ring.two_ne_zero hF (p.base.injective (by rw [map_ofNat,map_zero,he]))
  refine ⟨p.localEq f,?_,p.special_image f hF hij hil hjl,
    fun _ _ σ => immersed hF hm hs σ,gradients f.generic (by norm_num),gradients f.special h2⟩
  intro m
  have hn : p.ℓ m p.x ≠ 0 := by
    by_cases h : m = i
    · rw [h];exact p.nz i j hij
    · exact p.nz m i h
  apply D.localUnit
  rw [Point.Z,map_mul,map_sub,p.neg,sub_neg_eq_add,← two_mul]
  apply mul_ne_zero ((f.unit m).map D.red).ne_zero
  rw [p.pos]
  exact mul_ne_zero (by rw [← map_ofNat D.j]; exact (map_ne_zero D.j).mpr h2)
    (pow_ne_zero _ hn)

/-- Standard consequences of extending a map of the generic curve to a
proper complete intersection, taking the flat graph and the flat Cartier
image, and parametrizing a smooth integral genus-zero image over K. -/
structure Image {P R O K L k E : Type} [Fintype P] [CommRing R] [CommRing O] [Field K] [Field L]
    [Field k] [Field E] {D : Diagram R O K L k E} (p : Point D (A T) (B T)) {i j l : ↥T}
    (f : Framing D p.coeffB p.coeffC i j l) (e : ℤ) (ord : P → L → ℤ) where
  sections : Sections (D.v ∘ f.s) (D.v ∘ f.t) (fun x a b => ord x (p.quotient f a b))
  graph : Graph T.card (q/2+1 : ℕ) e sections.H
  param : graph.degree = (q/2+1 : ℕ) → graph.genus = 0 → graph.δ = 0 →
    Nonempty (Param K L D.c (D.gen ∘ p.Z f) (q/2+1))

/-- The local ring O need not be normal. The valuation ring R may be
extended to an algebraic closure for the geometric generic calculations.
The graph identities use degrees over the geometric fibers of a model
over a sufficiently large finite extension. -/
structure Component (T : Finset (Option F)) (e : ℤ) where
  P : Type
  [points : Fintype P]
  R : Type
  [base : CommRing R]
  O : Type
  [loc : CommRing O]
  K : Type
  [fieldK : Field K]
  [charK : CharZero K]
  [closed : IsAlgClosed K]
  k : Type
  [fieldk : Field k]
  L : Type
  [fieldL : Field L]
  E : Type
  [fieldE : Field E]
  W : Type
  [ringW : CommRing W]
  [domainW : IsDomain W]
  D : Diagram R O K L k E
  p : Point D (A T) (B T)
  frame : ∀ j : Kind ↥T, Frame W ↥T j
  t : P → Kind ↥T → ℤ
  eff : ∀ x j, 0 ≤ t x j
  ord : P → L → ℤ
  divisors : ∀ c : Contacts P ↥T e (q/2+1 : ℕ), c.t = t →
    ∃ d : Divisors c frame p.V D.c, d.ord = ord
  image : ∀ i j l : ↥T, i ≠ j → i ≠ l → j ≠ l →
    ∀ f : Framing D p.coeffB p.coeffC i j l, RegularMap p f → Nonempty (Image p f e ord)

attribute [instance] Component.points Component.base Component.loc Component.fieldK
  Component.charK Component.closed Component.fieldk Component.fieldL Component.fieldE
  Component.ringW Component.domainW

end
end FP.ProjectLift
