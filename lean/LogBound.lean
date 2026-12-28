import SampleF
import Numerical

/-!
The logarithmic bound in the introduction. These are the contact
hypotheses for the usual intersection formulas, before the divisor or
sample is chosen. The sign and incidence calculations are proved on
the projected labels, including the parameters omitted from the divisor.
-/
namespace FP.Sample
open Blocks Intersection Numerical Asymptotic Polynomial Finset

noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

structure CheckedContacts (T : Finset (Point F)) : Prop where
  stable : ∀ p, 2 ≤ (contacts T p).card ∧
    (contacts T p).card + 2 ≤ Fintype.card (Marks T)
  fibers : ∀ z (u v : Marks T),
    (sectionAt z (original u)).eval 0 = (sectionAt z (original v)).eval 0 ↔
    (z = u.1.val ∧ z = v.1.val) ∨
    (u ∈ piece T z true ∧ v ∈ piece T z true) ∨
    (u ∈ piece T z false ∧ v ∈ piece T z false)
  simple : ∀ z b (u v : Marks T), u ∈ piece T z b → v ∈ piece T z b → u ≠ v →
    rootMultiplicity 0 (sectionAt z (original u) - sectionAt z (original v)) = 1
  repeated : ∀ a : ↥T,
    rootMultiplicity 0 (sectionAt a.val (original (T:=T) (a,true)) -
      sectionAt a.val (original (T:=T) (a,false))) = Fintype.card F / 2
  elsewhere : ∀ (K : Type) [Field K] (σ : F →+* K) (t : K), (∀ a, σ a ≠ t) →
    Function.Injective (fun u : Marks T => sectionValue σ t (original u))

theorem checked {T : Finset (Point F)} (hF : ringChar F ≠ 2)
    (hT : 8 ≤ T.card) : CheckedContacts T := by
  refine ⟨stable_contacts hT, ?_, fun z b _ _ => projected_simple hF z b,
    projected_zero hF, fun _ _ σ _ ht => projected_other σ hF ht⟩
  intro z u v
  rw [collision_iff hF]
  simp only [Blocks.pair,mem_filter,mem_univ,true_and,Blocks.mem,mem_piece]
  rfl

/-- The geometric input. The section and boundary pullback laws here are
required for every projection with the displayed collision data and every
symmetric rational height. The divisor uses the integral coefficients c*h. -/
structure Pairing (X : Space) {T : Finset (Point F)} (h : Height (Marks T))
    (c : ℚ) where
  divisor : X.Divisor
  curve : X.Curve
  psi : Marks T → ℚ
  cotangent : ∀ i, psi i = multiplicity (contacts T) i - ((Fintype.card F / 2 : ℕ) : ℚ)
  contact : X.degree divisor curve =
    (∑ j, c * h (contacts T j)) - ∑ i, (c * h {i}) * psi i
  flags : ∀ f, X.IsF f → ∃ A B C D, BinF.Part A B C D ∧
    X.degree divisor f = c * fDegree h A B C D

def StandardPairing (M : ℕ → ℕ → Space) (F : Type) [Field F] [Fintype F] [DecidableEq F] :=
  ∀ (T : Finset (Point F)), 8 ≤ T.card → CheckedContacts T →
    ∀ h : Height (Marks T), (∀ Y, h Yᶜ = h Y) →
    ∀ c : ℚ, 0 < c → (∀ Y, ∃ z : ℤ, c * h Y = z) →
    Nonempty (Pairing (M (ringChar F) (Fintype.card (Marks T))) (T:=T) h c)

theorem pairing_degree {X : Space} {T : Finset (Point F)} {h : Height (Marks T)}
    {c : ℚ} (P : Pairing X (T:=T) h c) :
    X.degree P.divisor P.curve =
      c * liftedDegree h (contacts T) ((Fintype.card F / 2 : ℕ) : ℚ) := by
  rw [P.contact,liftedDegree,mul_sub,mul_sum,mul_sum]
  simp only [P.cotangent, mul_assoc]

theorem bound_from_projection {M : ℕ → ℕ → Space}
    (G : StandardPairing M F) (hF : ringChar F ≠ 2)
    {T R : Finset (Point F)} (g : Good T R) (ht : 8 ≤ T.card)
    (nef : ∀ A B C D, BinF.Part A B C D → 0 ≤ fDegree (height g ht) A B C D) :
    Bound M (ringChar F) (2*m (Fintype.card F)) := by
  let c : ℚ := 10000*(2*T.card : ℕ)
  have hc : 0 < c := by
    unfold c
    have : 0 < T.card := by omega
    positivity
  obtain ⟨P⟩ := G T ht (checked hF ht) (height g ht) (symmetric g ht)
    c hc (integral_height g ht)
  have hfn : (M (ringChar F) (Fintype.card (Marks T))).FNef P.divisor := by
    intro f hf
    obtain ⟨A,B,C,D,hp,eq⟩ := P.flags f hf
    rw [eq]
    exact mul_nonneg hc.le (nef A B C D hp)
  have size : Fintype.card (Marks T) = 2*m (Fintype.card F) := by rw [marks_card,g.size]
  rw [← size]
  apply bound M (by rw [marks_card]; omega) ⟨P.divisor,P.curve,hfn,pairing_degree P⟩
  exact mul_neg_of_pos_of_neg hc (negative g ht hF)

/-- The exact estimate in the introduction. Its only geometric input is
the usual pairing on the moduli space, specialized to these sections. -/
theorem logarithmic_bound {M : ℕ → ℕ → Space} {p : ℕ} [Fact p.Prime]
    (G : StandardPairing M (ZMod p)) (hp : 140000000 ≤ p) :
    Bound M p (2*⌈2 / (0.0105 : ℝ)^2 * Real.log (420*p)⌉₊) := by
  have chr : ringChar (ZMod p) = p := ringChar.eq _ _
  have hF : ringChar (ZMod p) ≠ 2 := by rw [chr]; omega
  obtain ⟨T,R,g,ht,_,_,_,_,_,hnef⟩ := supplement (ZMod p) hF (by rwa [ZMod.card])
  simpa only [chr, ZMod.card, m, β] using bound_from_projection G hF g ht hnef

end
end FP.Sample
