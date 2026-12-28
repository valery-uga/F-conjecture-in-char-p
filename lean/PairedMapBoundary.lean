import PairedMapCharts
import IncidenceContacts

/-! Boundary and moduli facts used in Proposition 3.3. The coefficients
of the pulled-back local equation of each stable split control both the
image point and its first-order motion. The split is unordered, even
though the auxiliary mark roots each individual blow-up. -/
namespace FP.PairedMap
open FP.Blocks FP.Uniform.Incidence FP.Numerical Polynomial Finset
open TrivSqZeroExt DualNumber
noncomputable section
variable {F K : Type} [Field F] [Fintype F] [DecidableEq F] [Field K]
local notation "q" => Fintype.card F
local notation "V" => Label F

def Stable (S : Finset V) := 2 ≤ S.card ∧ S.card + 2 ≤ Fintype.card V

/-- Order at the direction z. Both rooted sides of a split count
after forgetting the auxiliary section. -/
def orderAt (A : Option F → Bool → Finset V) (B : Option F → Finset V)
    (S : Finset V) (z : Option F) : ℕ :=
  ∑ u : Bool ⊕ Fin (q/2),
    if points A B (z,u) = S ∨ points A B (z,u) = Sᶜ then 1 else 0

/-- The initial coefficients of a local equation on the smooth source.
The statements below only need the first two coefficients. -/
def ExactOrder (f : ℕ → K) (m : ℕ) := f m ≠ 0 ∧ ∀ i, i < m → f i = 0

def blocks (z : Option F) (b : Bool) := block z (Blocks.eps b)

theorem stable (hF : ringChar F ≠ 2) (z : Option F) (b : Bool) :
    Stable (blocks z b) :=
  (actual_classes hF).stable (z,.inl b)

theorem block_order (hF : ringChar F ≠ 2) (z w : Option F) (b : Bool) :
    orderAt blocks pair (blocks z b) w = if w = z then 1 else 0 := by
  change (∑ u : Bool ⊕ Fin (q/2),
    if recorded (w,u) = block z (Blocks.eps b) ∨ recorded (w,u) = (block z (Blocks.eps b))ᶜ
    then 1 else 0) = _
  simp_rw [block_occurs hF]
  by_cases h : w = z <;> simp [h]

theorem pair_order (hF : ringChar F ≠ 2) (z w : Option F) :
    orderAt blocks pair (pair z) w = if w = z then q/2 else 0 := by
  change (∑ u : Bool ⊕ Fin (q/2),
    if recorded (w,u) = pair z ∨ recorded (w,u) = (pair z)ᶜ then 1 else 0) = _
  rw [Fintype.sum_sum_type]
  simp_rw [pair_occurs hF]
  by_cases h : w = z <;> simp [h]

variable {X : Space}

/-- All moduli points here are geometric points. The proper-map test
uses a smooth projective line as source and separated target. The next
three rules are the interpretation of distinct sections on a line, over
the field and over its local ring of dual numbers. The boundary rules are
the constant and linear terms of a pulled-back local equation and the
usual node multiplicity rule for stabilization and forgetting the star. -/
structure MapFacts (G : IntersectionFacts X F) (ι : F →+* K) where
  Point : Type
  image : X.Curve → Option K → Point
  interior : Point → Prop
  boundary : Finset V → Point → Prop
  stationary : X.Curve → Option K → Prop
  closedImmersion : X.Curve → Prop
  fromSections : X.Curve → (V → F[X]) → Prop
  classify : ∀ P, Charts P → fromSections G.curve P
  criterion : IsAlgClosed K → ∀ f P, fromSections f P → Function.Injective (image f) →
    (∀ t, ¬ stationary f t) → closedImmersion f
  distinct : ∀ f P, fromSections f P → ∀ x : K,
    Function.Injective (fun i => (P i).eval₂ ι x) → interior (image f (some x))
  iso : ∀ f P, fromSections f P → ∀ x y : K,
    Function.Injective (fun i => (P i).eval₂ ι x) →
    Function.Injective (fun i => (P i).eval₂ ι y) → image f (some x) = image f (some y) →
    Equivalent (fun i => (P i).eval₂ ι x) (fun i => (P i).eval₂ ι y)
  trivial : ∀ f P, fromSections f P → ∀ x : K,
    Function.Injective (fun i => (P i).eval₂ ι x) → stationary f (some x) →
    Equivalent (fun i => inl ((P i).eval₂ ι x))
      (fun i => (P i).eval₂ ((inlHom K K).comp ι) (inl x + ε))
  disjoint : ∀ S, Stable S → ∀ p, boundary S p → ¬ interior p
  equation : X.Curve → Finset V → Option K → ℕ → K
  incidence : ∀ f P, fromSections f P → ∀ S, Stable S → ∀ t, boundary S (image f t) ↔ equation f S t 0 = 0
  first : ∀ f P, fromSections f P → ∀ t, stationary f t → ∀ S, Stable S → equation f S t 1 = 0
  nodes : ∀ A B, Classes (F := F) A B → ∀ S, Stable S → ∀ z : Option F,
    ExactOrder (equation G.curve S (z.map ι)) (orderAt A B S z)

variable {G : IntersectionFacts X F} {ι : F →+* K} (R : MapFacts G ι)

theorem block_equation (hF : ringChar F ≠ 2) (z w : Option F) (b : Bool) :
    ExactOrder (R.equation G.curve (blocks z b) (w.map ι)) (if w = z then 1 else 0) := by
  rw [← block_order hF]
  exact R.nodes _ _ (actual_classes hF) _ (stable hF z b) w

theorem boundary_support [Infinite K] (hF : ringChar F ≠ 2) (z w : Option F) (b : Bool) :
    R.boundary (blocks z b) (R.image G.curve (w.map ι)) ↔ w = z := by
  rw [R.incidence _ _ (R.classify _ (charts ι hF)) _ (stable hF z b)]
  have he := block_equation R hF z w b
  by_cases h : w = z
  · rw [if_pos h] at he
    exact iff_of_true (he.2 0 (by decide)) h
  · rw [if_neg h] at he
    exact iff_of_false he.1 h

theorem boundary_moving [Infinite K] (hF : ringChar F ≠ 2) (z : Option F) :
    ¬ R.stationary G.curve (z.map ι) := by
  have he := block_equation R hF z z true
  rw [if_pos rfl] at he
  exact fun h => he.1 (R.first _ _ (R.classify _ (charts ι hF)) _ h _ (stable hF z true))

end
end FP.PairedMap
