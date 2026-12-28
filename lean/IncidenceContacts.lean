import IncidenceFinal

/-! From the local equations of the paired sections to the degree formula.
We separate the standard geometric intersection rules from the computation
of all collision classes and contact orders. The rules quantify over all
candidate classes and use no specific block, height, or target degree. -/
namespace FP.Uniform.Incidence
open Finset FP.Uniform.Odd Blocks Numerical Intersection Polynomial

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "V" => Label F
local notation "q" => Fintype.card F

/-- An indexed list of simple multiple collisions and two-section contacts.
The copies of the pair count the successive centers of blow-up. -/
def points (A : Option F → Bool → Finset V) (B : Option F → Finset V) :
    Contact F → Finset V
  | (z,.inl b) => A z b
  | (z,.inr _) => B z

/-- Local test for the blow-ups. Off the rational points we test all
extensions, since checking separation just on rational fibers would not
control the boundary degree. -/
structure Classes (A : Option F → Bool → Finset V) (B : Option F → Finset V) : Prop where
  away : ∀ (K : Type) [Field K] (ι : F →+* K) (x : K), (∀ a, ι a ≠ x) →
    Function.Injective (sectionValue ι x)
  partition : ∀ z i j, (sectionAt z i).eval 0 = (sectionAt z j).eval 0 ↔
    (i ∈ B z ∧ j ∈ B z) ∨ (i ∈ A z true ∧ j ∈ A z true) ∨ (i ∈ A z false ∧ j ∈ A z false)
  different : ∀ z, Disjoint (A z true) (A z false) ∧ ∀ b, Disjoint (A z b) (B z)
  stable : ∀ t, 2 ≤ (points A B t).card ∧ (points A B t).card + 2 ≤ Fintype.card V
  simple : ∀ z b i j, i ∈ A z b → j ∈ A z b → i ≠ j →
    rootMultiplicity 0 (sectionAt z i - sectionAt z j) = 1
  repeated : ∀ z, ∃ i j, i ≠ j ∧ B z = {i,j} ∧
    rootMultiplicity 0 (sectionAt z i - sectionAt z j) = q / 2

theorem actual_classes (hF : ringChar F ≠ 2) :
    Classes (fun z b => block (F := F) z (eps b)) pair := by
  refine ⟨fun _ _ ι _ hx => no_other_collisions ι hF hx,collision_iff hF,?_,?_,?_,?_⟩
  · intro z
    constructor
    · exact disjoint_blocks (i := (z,true)) (j := (z,false)) rfl (by simp)
    · intro b
      apply disjoint_left.mpr
      intro i hi hB
      have hv := (Blocks.mem _ _ _).mp hi
      have hz := (zero_pair z i).mpr (mem_filter.mp hB).2
      rw [hz] at hv
      cases b <;> simp [eps] at hv
  · intro t
    change 2 ≤ (recorded t).card ∧ (recorded t).card + 2 ≤ Fintype.card V
    have hh := recorded_card t
    have hq := large_card hF
    rw [label_card]
    refine ⟨?_,by omega⟩
    rcases t with ⟨z,b|r⟩
    · exact (Nat.le_of_lt hq).trans_eq (block_card z (eps_sign b)).symm
    · exact (pair_card z).ge
  · exact fun _ b _ _ hi hj hne => simple_contact hF (eps_sign b) hi hj hne
  · intro z
    refine ⟨(z,true),(z,false),by simp,?_,pair_contact hF z⟩
    ext i
    rcases i with ⟨w,b⟩
    cases b <;> simp [pair,eq_comm]

/-- Standard boundary and cotangent rules on the surface with the extra
mark. Here δ is extended by zero to subsets that do not index boundary
divisors. The linear identity uses the forgetful pullback from §2.
The two local rules specify a node contribution for each blow-up, and a
unit decrease in self-intersection each time the section is blown up. -/
structure IntersectionFacts (X : Space) (F : Type) [Field F] [Fintype F] [DecidableEq F] where
  divisor : Height (Label F) → X.Divisor
  curve : X.Curve
  δ : Finset (Label F) → ℚ
  ψ : Label F → ℚ
  flags : ∀ h, (∀ S, h S = h (univ \ S)) → ∀ f, X.IsF f →
    ∃ A B C D, Partition A B C D ∧ X.degree (divisor h) f = fDegree h A B C D
  linear : ∀ h, (∀ S, h S = h (univ \ S)) →
    X.degree (divisor h) curve = (∑ S, h S * δ S) - ∑ i, h {i} * ψ i
  nodes : ∀ A B, Classes (F := F) A B → ∀ S,
    δ S = ∑ t, if S = points A B t then 1 else 0
  cotangent : ∀ A B, Classes (F := F) A B → ∀ i,
    ψ i = (∑ t, if i ∈ points A B t then 1 else 0) - ((Fintype.card F / 2 : ℕ) : ℚ)

variable {X : Space}

theorem degree_from_classes (g : IntersectionFacts X F)
    {A : Option F → Bool → Finset V} {B : Option F → Finset V} (hc : Classes A B)
    (h : Height V) (hs : ∀ S, h S = h (univ \ S)) :
    X.degree (g.divisor h) g.curve = liftedDegree h (points A B) ((q / 2 : ℕ) : ℚ) := by
  rw [g.linear h hs,liftedDegree]
  simp only [g.nodes A B hc,g.cotangent A B hc,Intersection.multiplicity,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  simp

def realization (g : IntersectionFacts X F) (hF : ringChar F ≠ 2) : Realization X F where
  hDiv := g.divisor
  paired := g.curve
  flag := g.flags
  curve := fun h hs => degree_from_classes g (actual_classes hF) h hs

theorem paired_psi (g : IntersectionFacts X F) (hF : ringChar F ≠ 2) (i : V) :
    g.ψ i = (q : ℚ) := by
  rw [g.cotangent _ _ (actual_classes hF)]
  change Intersection.multiplicity recorded i - _ = _
  rw [incidence]
  ring

theorem paired_3_2 (g : IntersectionFacts X F) (hF : ringChar F ≠ 2)
    (h : Height V) (hs : ∀ S, h S = h (univ \ S)) :
    X.degree (g.divisor h) g.curve =
      (∑ z : Option F, (h (block z 1) + h (block z (-1)) +
        ((q/2 : ℕ) : ℚ) * h (pair z))) - q * ∑ i, h {i} :=
  ((realization g hF).curve h hs).trans (paired_degree h)

theorem paired_large (g : IntersectionFacts X F) (hF : ringChar F ≠ 2) (ho : 17 ≤ q) :
    X.AtDegree (-2*((q:ℚ)+1)) := by
  have odd := FiniteField.odd_card_of_char_ne_two hF
  rcases oddOrders (FiniteField.isPrimePow_card F) (by omega) (by omega) with u|w|t
  · exact uniform_atDegree (realization g hF) hF u
  · exact weighted_degree (realization g hF) hF w.symm
  · omega

#print axioms paired_3_2
#print axioms paired_large
end FP.Uniform.Incidence
