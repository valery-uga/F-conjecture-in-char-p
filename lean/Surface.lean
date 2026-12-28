import Uniform

/-! §2. Compute the signed split functional from its individual intersection
numbers. Both orientations occur with factor 1/2. The two node contributions
from forgetting the extra section include the cotangent correction when
one side is a singleton. The contraction map below need not be injective. -/
namespace FP.Surface
open Finset Intersection Numerical
variable {V : Type} [Fintype V] [DecidableEq V]

def Sym (h : Height V) := ∀ S, h S = h Sᶜ

def pair (h δ : Height V) := (∑ S, h S * δ S) / 2

def both (a : Height V) : Height V := fun S => a S + a Sᶜ

theorem orientations (h a : Height V) (hs : Sym h) :
    pair h (both a) = ∑ S, h S * a S := by
  let flip : Finset V ≃ Finset V := ⟨fun S => Sᶜ,fun S => Sᶜ,compl_compl,compl_compl⟩
  have e : (∑ S, h S * a Sᶜ) = ∑ S, h S * a S := by
    rw [← Equiv.sum_comp flip (fun S => h S * a S)]
    exact sum_congr rfl fun S _ => congrArg (· * a Sᶜ) (hs S)
  simp only [pair,both,mul_add,sum_add_distrib,e]
  ring

def hit (Y S : Finset V) : ℚ := if Y = S then 1 else 0

def spine (A B C D : Finset V) : Height V := both fun S =>
  hit (A ∪ B) S + hit (A ∪ C) S + hit (A ∪ D) S -
    (hit A S + hit B S + hit C S + hit D S)

theorem flag (h : Height V) (hs : Sym h) (A B C D : Finset V) :
    pair h (spine A B C D) = fDegree h A B C D := by
  rw [spine,orientations h _ hs]
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  simp [hit, fDegree]

/-- The individual split degrees are boundary degrees, with the convention
δ_{i} = −ψ_i. For an F-curve they count the three degenerations of the
spine positively and the four attachment points negatively. -/
structure System (X : Space) (V : Type) [Fintype V] [DecidableEq V] where
  divisor : Height V → X.Divisor
  split : X.Curve → Height V
  linear : ∀ h, Sym h → ∀ f, X.degree (divisor h) f = pair h (split f)
  onFlags : ∀ f, X.IsF f → ∃ A B C D : Finset V,
    Uniform.Partition A B C D ∧ split f = spine A B C D

variable {X : Space}

theorem flags (g : System X V) (h : Height V) (hs : Sym h) (f : X.Curve) (hf : X.IsF f) :
    ∃ A B C D, Uniform.Partition A B C D ∧
      X.degree (g.divisor h) f = fDegree h A B C D := by
  obtain ⟨A,B,C,D,p,e⟩ := g.onFlags f hf
  exact ⟨A,B,C,D,p,by rw [g.linear _ hs,e,flag _ hs]⟩

theorem criterion (g : System X V) (h : Height V) (hs : Sym h)
    (existsFlag : ∀ A B C D : Finset V, Uniform.Partition A B C D →
      ∃ f, X.IsF f ∧ g.split f = spine A B C D) :
    X.FNef (g.divisor h) ↔ Uniform.AllF h := by
  constructor
  · intro hn A B C D p
    obtain ⟨f,hf,e⟩ := existsFlag A B C D p
    rw [← flag h hs,← e,← g.linear h hs]
    exact hn f hf
  · intro hn f hf
    obtain ⟨A,B,C,D,p,e⟩ := flags g h hs f hf
    rw [e]
    exact hn _ _ _ _ p

/-- Δ and ψ are computed with the extra mark retained. Δ vanishes on
invalid indices. Taking both sides accounts for its two possible locations. -/
def side (Δ : Height V) (ψ : V → ℚ) : Height V :=
  fun S => Δ S - ∑ i, hit {i} S * ψ i

theorem pullback (h : Height V) (hs : Sym h) (Δ : Height V) (ψ : V → ℚ) :
    pair h (both (side Δ ψ)) = (∑ S, h S * Δ S) - ∑ i, h {i} * ψ i := by
  rw [orientations _ _ hs]
  simp only [side,mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  rw [sum_comm]
  simp [hit]

variable {P N : Type} [Fintype P] [Fintype N] [DecidableEq N]

/-- P indexes the blow-ups. N indexes nodes after stabilization.
Each old node goes to a node of the same type. Its local equation has
exponent one. Exponents add under contraction of an unmarked chain. -/
structure Resolution (Y : P → Finset V) (d : ℚ) (N : Type) [Fintype N] [DecidableEq N] where
  toNode : P → N
  labels : N → Finset V
  matchLabels : ∀ p, labels (toNode p) = Y p
  order : N → ℚ
  chain : ∀ n, order n = ∑ p, if toNode p = n then 1 else 0
  Δ : Height V
  smoothing : ∀ S, Δ S = ∑ n, hit (labels n) S * order n
  self : V → ℚ
  blowup : ∀ i, self i = d - ∑ p, if i ∈ Y p then 1 else 0
  ψ : V → ℚ
  adjunction : ∀ i, ψ i = -self i

variable {Y : P → Finset V} {d : ℚ} (r : Resolution Y d N)
include r

omit [Fintype V] in
theorem nodes (S : Finset V) : r.Δ S = ∑ p, if S = Y p then 1 else 0 := by
  rw [r.smoothing]
  simp only [r.chain,mul_sum]
  rw [sum_comm]
  simp [hit,r.matchLabels,eq_comm]

omit [Fintype V] in
theorem psi (i : V) : r.ψ i = Intersection.multiplicity Y i - d := by
  rw [r.adjunction,r.blowup,neg_sub,Intersection.multiplicity]

theorem degree (h : Height V) :
    (∑ S, h S * r.Δ S) - ∑ i, h {i} * r.ψ i = liftedDegree h Y d := by
  simp only [nodes r,psi r,mul_sum,liftedDegree,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  simp

theorem withStar (h : Height V) (star : ℚ) :
    (∑ S, h S * r.Δ S) - (∑ i, h {i} * r.ψ i) - star * d =
    d * (∑ i, h {i}) + ∑ p, (h (Y p) - ∑ i ∈ Y p, h {i}) - star * d := by
  rw [degree r,contacts]

theorem contactFormula (g : System X V) (f : X.Curve)
    (forget : g.split f = both (side r.Δ r.ψ)) (h : Height V) (hs : Sym h) :
    X.degree (g.divisor h) f =
      d * (∑ i, h {i}) + ∑ p, (h (Y p) - ∑ i ∈ Y p, h {i}) := by
  rw [g.linear _ hs,forget,pullback h hs,degree r,contacts]

#print axioms contactFormula
end FP.Surface
