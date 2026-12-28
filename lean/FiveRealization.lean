import FiveField
import Small

/-! Contact and F-curve formulas for the restricted paired power curve of §6. -/
namespace FP.Five
open Finset Intersection Numerical
noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (e : Fin 25 ≃ F)

def records (p : Blocks.Contact F) := restricted e (Blocks.recorded p)

theorem multiplicities (i : V) :
    multiplicity (records e) i = (Fintype.card F : ℚ) + ((Fintype.card F/2 : ℕ) : ℚ) := by
  simpa [Intersection.multiplicity,records,restricted] using Blocks.incidence (mark e i)

def height (Y : Finset V) := (h (Y : Set V) : ℚ)

theorem single_sum : (∑ v : V, height {v}) = 56212 := by
  have a : ∑ v, weightAt v = 56212 := by simpa [wt,Centers.weight] using total
  simp only [height,coe_singleton,singleton,← Int.cast_sum,a]; norm_num

theorem block_sum (he : Coordinates e) :
    (∑ p, height (restricted e (Blocks.signedBlock p))) = 730660 := by
  rw [← Equiv.sum_comp (contact e) (fun p => height (restricted e (Blocks.signedBlock p)))]
  simp only [height,restriction e he,block_value,← Int.cast_sum,counts.1]; norm_num

omit [Field F] in
theorem zero_sum :
    (∑ z, height (restricted e (Blocks.pair z))) = 56212 := by
  rw [← Equiv.sum_comp (point e) (fun z => height (restricted e (Blocks.pair z)))]
  simp only [height,restricted_zero,pair,sum_const,card_univ,Fintype.card_fin]
  norm_num [Dir]

theorem pairing (he : Coordinates e) (ho : Fintype.card F = 25) :
    liftedDegree height (records e) 12 = -96 := by
  have a : ∀ i, multiplicity (records e) i = 25 + 12 := by
    intro i
    rw [multiplicities,ho]
    norm_num
  rw [pairedDegree height (records e) 25 12 a,single_sum]
  have b := block_sum e he
  rw [Fintype.sum_prod_type] at b
  simp only [Blocks.signedBlock] at b
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type,records,Blocks.recorded,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,b,← mul_sum,zero_sum,ho]
  norm_num

omit [Field F] [DecidableEq F] in
theorem projection_size (ho : Fintype.card F = 25) :
    8 ≤ (fullPairs e).card ∧ Fintype.card F / 2 + 1 < (fullPairs e).card := by
  rw [ho,(projected e).1]; decide

theorem empty_height : h ∅ = 0 := by
  have e : wt ∅ = 0 := by simp [wt, Centers.weight]
  have := wt_compl ∅
  exact (small_value _ (by omega) (by omega)).trans e

/-- A restriction can turn a contact into a singleton or even the empty
set. The former contributes zero identically. For the latter the height
must be normalized. The field size ensures no contact contains all marks. -/
structure IntersectionFacts (X : Space) (F : Type) [Field F] [Fintype F] [DecidableEq F] where
  divisor : (Set V → ℤ) → X.Divisor
  curve : (V → Blocks.Label F) → X.Curve
  flags : ∀ w : Set V → ℤ, (∀ S, w Sᶜ = w S) → ∀ f, X.IsF f →
    ∃ A B C E : Set V, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ E = (A ∪ B ∪ C)ᶜ ∧
      X.degree (divisor w) f = ((w (A ∪ B) + w (A ∪ C) + w (B ∪ C) -
        (w A + w B + w C + w E) : ℤ) : ℚ)
  sections : Fintype.card F = 25 → ∀ (ι : V → Blocks.Label F), Function.Injective ι →
    ∀ w : Set V → ℤ, (∀ S, w Sᶜ = w S) → w ∅ = 0 →
      X.degree (divisor w) (curve ι) = liftedDegree (fun Y => (w (Y : Set V) : ℚ))
        (fun p => univ.filter fun v => ι v ∈ Blocks.recorded p)
        ((Fintype.card F/2 : ℕ) : ℚ)

theorem witness {X : Space} (A : IntersectionFacts X F) (he : Coordinates e)
    (ho : Fintype.card F = 25) (tests : Buckets) :
    X.FNef (A.divisor h) ∧ X.degree (A.divisor h) (A.curve (mark e)) = -96 := by
  have sym : ∀ S, h Sᶜ = h S := cost.symm
  constructor
  · exact Small.on_centers (X:=X) (c:=cost)
      ⟨A.divisor h,A.curve (mark e),A.flags h sym⟩ (five_checked tests).1
  · rw [A.sections ho (mark e) (mark_inj e) h sym empty_height]
    change liftedDegree height (records e) ((Fintype.card F/2 : ℕ) : ℚ) = -96
    rw [show ((Fintype.card F/2 : ℕ) : ℚ) = 12 by rw [ho]; norm_num]
    exact pairing e he ho

theorem characteristic_five {X : Space} (A : IntersectionFacts X F) (hF : ringChar F ≠ 2)
    (ho : Fintype.card F = 25) (tests : Buckets) : X.AtDegree (-96) := by
  obtain ⟨f,hf⟩ := coordinates hF ho
  exact ⟨_,_,witness f A hf ho tests⟩

end
end FP.Five
