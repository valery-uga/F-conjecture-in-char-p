import PairedMapOdd
import TableCount

/-! Transport of the two prime-field tables to every presentation of
a field with the same order. Neither the code of a subset nor a chosen
ordering of the geometric labels needs to be invariant. We transport
the height itself and check the intersections on the new labels. -/
namespace FP.PairedMap
open FP.Blocks FP.Uniform FP.Numerical FP.Intersection Finset
noncomputable section

namespace Transport

section Partitions
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def pull (e : I ≃ J) (h : Height J) : Height I := fun S => h (S.map e.toEmbedding)

theorem symmetric (e : I ≃ J) (h : Height J) (hs : ∀ S, h S = h (univ \ S)) :
    ∀ S, pull e h S = pull e h (univ \ S) := by
  intro S
  rw [pull,pull,map_sdiff,map_univ_equiv,← hs]

theorem partition (e : I ≃ J) {A B C D : Finset I} (hp : Partition A B C D) :
    Partition (A.map e.toEmbedding) (B.map e.toEmbedding)
      (C.map e.toEmbedding) (D.map e.toEmbedding) := by
  obtain ⟨a,b,c,d,ab,ac,bc,hd⟩ := hp
  exact ⟨a.map,b.map,c.map,d.map,(disjoint_map _).mpr ab,(disjoint_map _).mpr ac,
    (disjoint_map _).mpr bc,by rw [hd,map_sdiff,map_univ_equiv,map_union,map_union]⟩

theorem flags (e : I ≃ J) (h : Height J) (hf : AllF h) : AllF (pull e h) := by
  intro A B C D hp
  simp only [fDegree,pull,map_union]
  exact hf _ _ _ _ (partition e hp)
end Partitions

section Directions
variable {F E : Type} [Field F] [Field E]
    [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E]
    (e : F ≃+* E)

def directions : Option F ≃ Option E := Equiv.optionCongr e.toEquiv

def labels : Label F ≃ Label E := Equiv.prodCongr (directions e) (Equiv.refl Bool)

omit [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E] in
theorem evaluation (z i : Option F) :
    ev (directions e z) (directions e i) = e (ev z i) := by
  change ev (Option.map e z) (Option.map e i) = e (ev z i)
  cases z <;> cases i <;> simp [ev,pt,coeff,FP.Four.atPoint]

theorem character (x : F) : quadraticChar E (e x) = quadraticChar F x := by
  by_cases hx : x = 0
  · simp [hx]
  have hy := (map_ne_zero e).mpr hx
  have square : IsSquare (e x) ↔ IsSquare x :=
    ⟨fun h => by simpa using IsSquare.map e.symm h,IsSquare.map e⟩
  have hu : quadraticChar E (e x) = 1 ↔ quadraticChar F x = 1 := by
    rw [quadraticChar_one_iff_isSquare hy,quadraticChar_one_iff_isSquare hx,square]
  rcases quadraticChar_dichotomy hx with hp|hn
  · exact (hu.mpr hp).trans hp.symm
  · have hne : quadraticChar F x ≠ 1 := by omega
    exact ((quadraticChar_dichotomy hy).resolve_left (mt hu.mp hne)).trans hn.symm

theorem block_map (z : Option F) (s : ℤ) :
    (block z s).map (labels e).toEmbedding = block (directions e z) s := by
  ext y
  obtain ⟨i,rfl⟩ := (labels e).surjective y
  rw [← Equiv.toEmbedding_apply,mem_map',Blocks.mem,Blocks.mem]
  change Blocks.eps i.2 * quadraticChar F (ev z i.1) = s ↔
    Blocks.eps i.2 * quadraticChar E (ev (directions e z) (directions e i.1)) = s
  rw [evaluation,character]

theorem pair_map (z : Option F) :
    (pair z).map (labels e).toEmbedding = pair (directions e z) := by
  ext y
  obtain ⟨i,rfl⟩ := (labels e).surjective y
  rw [← Equiv.toEmbedding_apply,mem_map']
  simp only [pair,mem_filter,mem_univ,true_and]
  exact (directions e).injective.eq_iff.symm

theorem degree (h : Height (Label E)) :
    liftedDegree (pull (labels e) h) recorded ((Fintype.card F/2:ℕ) : ℚ) =
    liftedDegree h recorded ((Fintype.card E/2:ℕ) : ℚ) := by
  rw [paired_degree,paired_degree,Fintype.card_congr e.toEquiv]
  congr 1
  · refine Fintype.sum_equiv (directions e) _ _ (fun z => ?_)
    simp only [pull,block_map,pair_map]
  · congr 1
    refine Fintype.sum_equiv (labels e) _ _ (fun i => ?_)
    rw [pull,map_singleton,Equiv.toEmbedding_apply]

theorem result {h : Height (Label E)} (hw : Table.Odd.Result h) :
    Table.Odd.Result (pull (labels e) h) := by
  refine ⟨symmetric _ _ hw.1,fun S => hw.2.1 _,flags _ _ hw.2.2.1,?_⟩
  rw [degree,hw.2.2.2,Fintype.card_congr e.toEquiv]

end Directions
end Transport

section AllOrders
open Table.Prime Table.Lookup Table.Moves Table.Final

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

variable {F K : Type} [Field F] [Fintype F] [DecidableEq F] [Field K] [IsAlgClosed K]
    {X : Space} {ι : F →+* K} {G : SurfaceFacts X F} (R : MapFacts G.intersections ι)
local notation "q" => Fintype.card F

/-- The finite field of order p may be presented in arbitrary coordinates.
Only the height on the standard prime field is required. -/
theorem prime_case (hF : ringChar F ≠ 2) {p : ℕ} [hp : Fact p.Prime] (ho : q = p)
    {h : Height (Label (ZMod p))} (hw : Table.Odd.Result h) : Conclusion R :=
  realize R hF (Transport.result (ZMod.ringEquivOfPrime F hp.out ho).symm hw)

/-- Two height witnesses on the literal fields of orders 11 and 13
suffice for the whole odd-order theorem. -/
theorem from_prime_fields (hF : ringChar F ≠ 2) (hq : 11 ≤ q)
    {h11 : Height (Label (ZMod 11))} {h13 : Height (Label (ZMod 13))}
    (r11 : Table.Odd.Result h11) (r13 : Table.Odd.Result h13) : Conclusion R := by
  rcases oddOrders (FiniteField.isPrimePow_card F) (FiniteField.odd_card_of_char_ne_two hF)
      hq with u|w|t
  · exact theorem_1_2_large R hF (by omega)
  · exact theorem_1_2_large R hF (by omega)
  · rcases t with e|e
    · exact prime_case R hF e r13
    · exact prime_case R hF e r11

/-- Theorem 1.2, with all field-dependent hypotheses of the table
calculation reduced to the two explicit prime-field enumerations. -/
theorem theorem_1_2_from_counts (hF : ringChar F ≠ 2) (hq : 11 ≤ q)
    (count11 : (before (bits 11) Gen 1398101).card = 3365)
    (cases11 : Table.System.Tests (bits 11) (system (ZMod 11))
      (Table.Odd.metric odd11 (by rw [order11];decide)) (table11 (bits 11)))
    (count13 : (before (bits 13) Gen 22369621).card = 31726)
    (cases13 : Table.System.Tests (bits 13) (system (ZMod 13))
      (Table.Odd.metric odd13 (by rw [order13];decide)) (table13 (bits 13))) :
    Conclusion R :=
  from_prime_fields R hF hq (result11 count11 cases11) (result13 count13 cases13)

/-- With the orbit counts and the ranks now proved by TableCount, the
two systems of representative inequalities are the only finite inputs. -/
theorem theorem_1_2_prime (hF : ringChar F ≠ 2) (hq : 11 ≤ q)
    (cases11 : Table.System.Tests (bits 11) (system (ZMod 11))
      (Table.Odd.metric odd11 (by rw [order11];decide)) (table11 (bits 11)))
    (cases13 : Table.System.Tests (bits 13) (system (ZMod 13))
      (Table.Odd.metric odd13 (by rw [order13];decide)) (table13 (bits 13))) :
    Conclusion R :=
  from_prime_fields R hF hq (Table.Count.P11.result cases11) (Table.Count.P13.result cases13)

#print axioms theorem_1_2_prime
end AllOrders
end
end FP.PairedMap
