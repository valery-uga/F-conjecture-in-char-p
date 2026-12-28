import PairedMapSurface
import TablePrime

/-! Linking the immersion, the surface formula, and the actual
divisors of §8. The map in the degree assertion is the very same
paired map on which point and tangent separation were checked. -/
namespace FP.PairedMap
open FP.Blocks FP.Uniform FP.Uniform.Incidence FP.Numerical FP.Intersection Finset
noncomputable section
variable {F K : Type} [Field F] [Fintype F] [DecidableEq F] [Field K]
    {X : Space} {ι : F →+* K} {G : SurfaceFacts X F}
local notation "q" => Fintype.card F
local notation "V" => Label F

/-- Integral means the coefficient system of the split divisor is
integer-valued. The symmetry identifies the two orientations. -/
def Conclusion (R : MapFacts G.intersections ι) : Prop :=
  Fintype.card V = 2*(q+1) ∧
  R.closedImmersion G.curve ∧ (∃ t, R.interior (R.image G.curve t)) ∧
  ∃ h : Height V, Surface.Sym h ∧ (∀ S, ∃ n : ℤ, h S = (n : ℚ)) ∧
    X.FNef (G.system.divisor h) ∧ X.degree (G.system.divisor h) G.curve = -2*((q:ℚ)+1)

section Geometric
variable [IsAlgClosed K] (R : MapFacts G.intersections ι)

theorem realize (hF : ringChar F ≠ 2) {h : Height V} (proof : Table.Odd.Result h) :
    Conclusion R := by
  obtain ⟨hc,hi⟩ := proposition_3_3 R hF
  refine ⟨label_card,hc,hi,h,sym proof.1,proof.2.1,?_,?_⟩
  · intro f hf
    obtain ⟨A,B,C,D,hp,eq⟩ := Surface.flags G.system h (sym proof.1) f hf
    rw [eq]
    exact proof.2.2.1 _ _ _ _ hp
  · exact ((realization G.intersections hF).curve h proof.1).trans proof.2.2.2

/-- For all odd orders from 17 on there are no numerical hypotheses. -/
theorem theorem_1_2_large (hF : ringChar F ≠ 2) (hq : 17 ≤ q) :
    Conclusion R := by
  have ho := FiniteField.odd_card_of_char_ne_two hF
  rcases oddOrders (FiniteField.isPrimePow_card F) ho (show 11 ≤ q by omega) with a|b|c
  · exact realize R hF (h := (Odd.uniform hF hq).divisor) (Odd.theorem_8_16 hF a)
  · rcases b with e|e
    · exact realize R hF (h := (Odd.weighted25 hF e).divisor) (theorem25 hF e)
    · exact realize R hF (h := (Odd.weighted17 hF e).divisor) (theorem17 hF e)
  · omega

/-- A single geometric assembly theorem. The two finite tests below
are used only in orders 11 and 13. They are independent of the map. -/
theorem theorem_1_2 (hF : ringChar F ≠ 2) (hq : 11 ≤ q)
    (tests11 : q = 11 → ∃ o : Table.Packing V,
      Table.Lookup.FirstBits o ∧ Table.Lookup.rank o Table.Moves.Gen
        (mask (signedBlock (none,true))) = 3365 ∧
      Table.System.Tests o (Table.Moves.system F) (Table.Odd.metric hF (by omega))
        (Table.Final.table11 o))
    (tests13 : q = 13 → ∃ o : Table.Packing V,
      Table.Lookup.FirstBits o ∧ Table.Lookup.rank o Table.Moves.Gen
        (mask (signedBlock (none,true))) = 31726 ∧
      Table.System.Tests o (Table.Moves.system F) (Table.Odd.metric hF (by omega))
        (Table.Final.table13 o)) :
    Conclusion R := by
  have ho := FiniteField.odd_card_of_char_ne_two hF
  rcases oddOrders (FiniteField.isPrimePow_card F) ho hq with a|b|c
  · exact theorem_1_2_large R hF (by omega)
  · exact theorem_1_2_large R hF (by omega)
  · rcases c with e|e
    · obtain ⟨o,hb,hr,ht⟩ := tests13 e
      exact realize R hF (Table.Final.q13 hF e o hb hr ht)
    · obtain ⟨o,hb,hr,ht⟩ := tests11 e
      exact realize R hF (Table.Final.q11 hF e o hb hr ht)
end Geometric

theorem Conclusion.failure {R : MapFacts G.intersections ι} (h : Conclusion R) :
    ¬ X.FConjecture := by
  obtain ⟨_,_,_,D,_,_,hn,hd⟩ := h
  exact (X.negative hn (hd.trans_lt (by linarith [Nat.cast_nonneg (α := ℚ) q]))).2.2

end
end FP.PairedMap
