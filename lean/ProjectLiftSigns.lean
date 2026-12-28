import Sample
import Projected

/-! Passing from the sign test in a finite quadratic extension to the
geometric separation and tangent tests for the special discriminant map. -/
namespace FP.ProjectLift
open Finset Polynomial FP.SpecialMap FP.Blocks FP.Sample
noncomputable section

variable {F K : Type} [Field F] [Fintype F] [Field K] {T : Finset (Option F)}
local notation "q" => Fintype.card F

def A (T : Finset (Option F)) (i : ↥T) : F := (coeff i.val).1
def B (T : Finset (Option F)) (i : ↥T) : F := (coeff i.val).2

omit [Fintype F] in
theorem indep (σ : F →+* K) (T : Finset (Option F)) :
    Independent (σ ∘ A T) (σ ∘ B T) := by
  intro i j hij
  have h := independent (show i.val ≠ j.val from fun h => hij (Subtype.ext h))
  change σ _ * σ _ - σ _ * σ _ ≠ 0
  rw [← map_mul,← map_mul,← map_sub]
  exact fun h' => h (σ.injective (h'.trans (map_zero σ).symm))

/-- An element of any extension with exact Frobenius orbit of length
two generates the whole fixed field of the second Frobenius iterate. -/
theorem fixed_field (σ : F →+* K) (x : K) (hx : (x^q)^q = x) (hne : x^q ≠ x) :
    ∃ E : Subfield K, (∀ a, σ a ∈ E) ∧ x ∈ E ∧ Nonempty ((F × F) ≃ ↥E) := by
  classical
  obtain ⟨n,hp,hq⟩ := FiniteField.card F (ringChar F)
  have : Fact (Nat.Prime (ringChar F)) := ⟨hp⟩
  have : CharP K (ringChar F) := charP_of_injective_ringHom σ.injective _
  let φ := iterateFrobenius K (ringChar F) (n*2)
  let E := φ.eqLocusField (RingHom.id K)
  have hE (u : K) : u ∈ E ↔ u^(q^2) = u := by
    simp only [E,RingHom.mem_eqLocusField,φ,iterateFrobenius_def,pow_mul,← hq,RingHom.id_apply]
  have hs (a : F) : σ a ∈ E := by
    rw [hE,pow_two q,pow_mul,← map_pow,FiniteField.pow_card,← map_pow,FiniteField.pow_card]
  have hxe : x ∈ E := by rw [hE,pow_two q,pow_mul]; exact hx
  refine ⟨E,hs,hxe,?_⟩
  let f : F × F → K := fun p => σ p.1 + σ p.2*x
  have him (p) : f p ∈ E := E.add_mem (hs _) (E.mul_mem (hs _) hxe)
  have hinj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    change σ a + σ b*x = σ c + σ d*x at h
    have hx' (u) : σ u ≠ x := fun hh => hne (by rw [← hh,← map_pow,FiniteField.pow_card])
    obtain ⟨e₁,e₂⟩ := affine_independent σ hx' (a:=a-c) (b:=b-d)
      (by rw [map_sub,map_sub]; linear_combination h)
    exact Prod.ext (sub_eq_zero.mp e₁) (sub_eq_zero.mp e₂)
  let P : K[X] := X^(q^2)-X
  have hq2 : 1 < q^2 := one_lt_pow₀ Fintype.one_lt_card (by decide)
  have hr (t : K) : t ∈ P.roots.toFinset ↔ t ∈ E := by
    have hn : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hq2
    rw [Multiset.mem_toFinset,mem_roots hn,IsRoot.def,hE]
    unfold P
    rw [eval_sub,eval_pow,eval_X,sub_eq_zero]
  have he : univ.image f = P.roots.toFinset := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun p _ => (hr _).mpr (him p)
    · rw [card_image_of_injective _ hinj,card_univ,Fintype.card_prod,← pow_two]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' P).trans
        (FiniteField.X_pow_card_sub_X_natDegree_eq K hq2).le)
  refine ⟨Equiv.ofBijective (fun p => (⟨f p,him p⟩ : ↥E)) ⟨?_,?_⟩⟩
  · exact fun _ _ h => hinj (congrArg Subtype.val h)
  · intro y
    obtain ⟨a,_,ha⟩ := mem_image.mp (show y.val ∈ univ.image f by rw [he]; exact (hr _).mpr y.property)
    exact ⟨a,Subtype.ext ha⟩

theorem separation (σ : F →+* K) (hF : ringChar F ≠ 2) (hs : NonliftingSigns T) :
    Separate q (σ ∘ A T) (σ ∘ B T) := by
  classical
  intro x hx hne
  obtain ⟨E,he,hx',⟨equiv⟩⟩ := fixed_field σ x hx hne
  let : Fintype ↥E := Fintype.ofEquiv _ equiv
  let τ := σ.codRestrict E he
  let t : ↥E := ⟨x,hx'⟩
  have hc : Fintype.card ↥E = q^2 := by
    rw [← Fintype.card_congr equiv,Fintype.card_prod,pow_two]
  have ht (a) : t ≠ τ a := by
    intro h
    have hh : x = σ a := congrArg Subtype.val h
    exact hne (by rw [hh,← map_pow,FiniteField.pow_card])
  obtain ⟨⟨i,hi,ei⟩,⟨j,hj,ej⟩⟩ := hs _ τ hc t ht
  have hχ (i : ↥T) : (quadraticChar ↥E (line τ i.val t) : K) =
      linear ((σ ∘ A T) i) ((σ ∘ B T) i) x ^ ((q^2-1)/2) := by
    have h := congrArg E.subtype (quadraticChar_eq_pow_of_char_ne_two' (char_transfer τ hF)
      (line τ i.val t))
    rw [map_intCast,map_pow,hc] at h
    have hq' := FiniteField.odd_card_of_char_ne_two hF
    have h2 : q^2%2 = 1 := by rw [pow_two,Nat.mul_mod,hq']
    rw [show (q^2-1)/2 = q^2/2 by omega]
    exact h
  refine ⟨⟨⟨i,hi⟩,?_⟩,⟨⟨j,hj⟩,?_⟩⟩
  · rw [← hχ]; simpa using congrArg (fun u : ℤ => (u:K)) ei
  · rw [← hχ]; simpa using congrArg (fun u : ℤ => (u:K)) ej

/-- The large projections and the sparse projections require the same
geometric tests. Quantification over extensions includes geometric points. -/
structure Immersed (T : Finset (Option F)) (σ : F →+* K) : Prop where
  affine : ∀ x y r : K, (∀ i, coords q (σ ∘ A T) (σ ∘ B T) y i =
      r*coords q (σ ∘ A T) (σ ∘ B T) x i) → y = x
  infinity : ∀ x r : K, (∀ i, coords q (σ ∘ A T) (σ ∘ B T) x i =
      r * σ (B T i)^(q/2+1)) → False
  finiteTangent : ∀ x r : K, (∀ i, velocity q (σ ∘ A T) (σ ∘ B T) x i =
      r*coords q (σ ∘ A T) (σ ∘ B T) x i) → False
  otherTangent : ∀ x r : K, (∀ i, velocity q (σ ∘ B T) (σ ∘ A T) x i =
      r*coords q (σ ∘ B T) (σ ∘ A T) x i) → False

theorem immersed (hF : ringChar F ≠ 2) (hm : 8 ≤ T.card)
    (hs : NonliftingSigns T ∨ q/2+1 < T.card) (σ : F →+* K) : Immersed T σ := by
  have hm' : 3 ≤ Fintype.card ↥T := by rw [Fintype.card_coe]; omega
  have hd := indep σ T
  have hd' : Independent (σ ∘ B T) (σ ∘ A T) := by
    intro i j h
    exact fun e => hd i j h (by linear_combination -e)
  have hsep : Separate q (σ ∘ A T) (σ ∘ B T) := by
    rcases hs with h|h
    · exact separation σ hF h
    · exact automatic σ hF (by rw [Fintype.card_coe]; exact h) _ _ hd
  exact ⟨affine_injective σ hF hm' _ _ hd hsep, infinite_point σ hF hm' _ _ hd,
    tangent σ hF hm' _ _ hd,tangent σ hF hm' _ _ hd'⟩

end
end FP.ProjectLift
