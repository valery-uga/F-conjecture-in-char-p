import Surface
import IncidenceContacts
import FiveRealization

/-! Using the local intersection laws for restricted paired sections.
Only genuine collisions are blown up. -/
namespace FP.Surface
open Numerical Intersection Finset
variable {P V : Type} [Fintype P] [Fintype V] [DecidableEq V]

def actual (Y : P → Finset V) := univ.filter fun p => 2 ≤ (Y p).card

theorem trim (Y : P → Finset V) (h : Height V) (e : h ∅ = 0) (d : ℚ) :
    liftedDegree h (fun p : ↥(actual Y) => Y p.val) d = liftedDegree h Y d := by
  rw [contacts,contacts]
  congr 1
  rw [sum_coe_sort (actual Y) (fun p => h (Y p) - ∑ i ∈ Y p, h {i})]
  apply sum_subset (subset_univ _)
  intro p hp ne
  have small : (Y p).card < 2 := by simpa [actual] using ne
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ small) with z|o
  · rw [card_eq_zero.mp (by omega : (Y p).card = 0)]
    simp [e]
  · obtain ⟨i,hi⟩ := card_eq_one.mp o
    simp [hi]

variable {T : Space}
def integral (w : Set V → ℤ) : Height V := fun S => (w (S : Set V) : ℚ)

theorem symm {w : Set V → ℤ} (hs : ∀ S, w Sᶜ = w S) : Sym (integral w) := by
  intro S
  simp [integral,hs]

theorem integralFlags (G : System T V)
    (w : Set V → ℤ) (hs : ∀ S, w Sᶜ = w S) (f : T.Curve) (hf : T.IsF f) :
    ∃ A B C E : Set V, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ E = (A ∪ B ∪ C)ᶜ ∧
      T.degree (G.divisor (integral w)) f = ((w (A ∪ B) + w (A ∪ C) + w (B ∪ C) -
        (w A + w B + w C + w E) : ℤ) : ℚ) := by
  obtain ⟨A,B,C,D,⟨_,_,_,_,ab,ac,bc,e⟩,v⟩ := flags G _ (symm hs) f hf
  refine ⟨A,B,C,D,by simpa using ab,by simpa using ac,by simpa using bc,
    by ext x; simp [e]; tauto,?_⟩
  have eq : (↑(A ∪ D) : Set V) = (↑B ∪ ↑C : Set V)ᶜ := by
    ext x
    have a : x ∈ A → x ∉ B := fun h => Finset.disjoint_left.mp ab h
    have b : x ∈ A → x ∉ C := fun h => Finset.disjoint_left.mp ac h
    simp [e]
    tauto
  rw [v]
  simp only [fDegree, integral]
  rw [eq, hs]
  simp only [coe_union]
  push_cast
  rfl

end FP.Surface

namespace FP.Five
open Surface Numerical Intersection Finset Blocks Uniform.Incidence
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {M : Space}

def sublist (ι : V → Label F) (p : Contact F) := univ.filter fun v => ι v ∈ recorded p

theorem proper (ho : Fintype.card F = 25) (ι : V → Label F)
    (inj : Function.Injective ι) (p : Contact F) : (sublist ι p).card + 2 ≤ Fintype.card V := by
  have a : (sublist ι p).image ι ⊆ recorded p := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hi).2
  have e := (card_le_card a).trans (recorded_card p)
  rw [card_image_of_injective _ inj,ho] at e
  rw [Fintype.card_fin]
  omega

/-- Local geometric laws are needed only at genuine collisions. -/
structure Family (M : Space) (F : Type) [Field F] [Fintype F] [DecidableEq F] where
  system : System M V
  curve : (V → Label F) → M.Curve
  resolution : Classes (fun z b => Blocks.block (F:=F) z (eps b)) Blocks.pair →
    ∀ ι : V → Label F, Function.Injective ι →
    (∀ p, (sublist ι p).card + 2 ≤ Fintype.card V) →
    ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N)
      (r : Resolution (fun p : ↥(actual (sublist ι)) => sublist ι p.val)
        ((Fintype.card F / 2 : ℕ) : ℚ) N),
      system.split (curve ι) = both (side r.Δ r.ψ)

def geometric (G : Family M F) (hF : ringChar F ≠ 2) : Five.IntersectionFacts M F where
  divisor := fun w => G.system.divisor (integral w)
  curve := G.curve
  flags := integralFlags G.system
  sections := by
    intro ho ι hi w hs e
    obtain ⟨N,_,_,r,rule⟩ := G.resolution (actual_classes hF) ι hi (proper ho ι hi)
    rw [contactFormula r G.system _ rule _ (symm hs),← contacts]
    exact trim (sublist ι) (integral w) (by simp [integral,e]) _

end FP.Five
