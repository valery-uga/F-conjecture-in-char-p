import ProjectLift

/-! Arbitrary representatives for the directions of a projection.
Rescaling a form may exchange the two ordered labels of a pair.
The geometric interface uses the normalized directions obtained here. -/
namespace FP.ProjectLift
open FP.SpecialMap FP.Blocks Finset
noncomputable section

variable {F I : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I]
local notation "q" => Fintype.card F

def Signs (a b : I → F) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (σ : F →+* K),
    Fintype.card K = q^2 → ∀ t : K, (∀ r, t ≠ σ r) →
    (∃ i, quadraticChar K (linear (σ (a i)) (σ (b i)) t) = 1) ∧
    (∃ i, quadraticChar K (linear (σ (a i)) (σ (b i)) t) = -1)

theorem arbitrary_forms (a b : I → F) (hd : Independent a b)
    (hF : ringChar F ≠ 2) (hm : 8 ≤ Fintype.card I)
    (hs : Signs a b ∨ q/2+1 < Fintype.card I) :
    ∃ (T : Finset (Option F)) (π : I ≃ ↥T), T.card = Fintype.card I ∧
      (∀ i, ∃ ε : F, (ε = 1 ∨ ε = -1) ∧
        ∀ (K : Type) [Field K] (σ : F →+* K) (x y : K),
          (σ (a i)*x + σ (b i)*y)^(q/2) =
            σ ε * (σ (A T (π i))*x + σ (B T (π i))*y)^(q/2)) ∧
      ∀ geo : Geometry T, ¬ geo.specializes ∧ IsEmpty geo.Cover := by
  classical
  have hn (i) : (a i,b i) ≠ (0,0) := by
    obtain ⟨l,m,n,hl,_,_⟩ := three (show 3 ≤ Fintype.card I by omega)
    obtain ⟨j,hj⟩ : ∃ j, i ≠ j := by
      by_cases he : i = l
      · exact ⟨m,he ▸ hl⟩
      · exact ⟨l,he⟩
    intro he
    obtain ⟨h,h'⟩ := Prod.mk.inj he
    exact hd i j hj (by rw [h,h'];ring)
  choose f u hu hf using fun i => decompose (hn i)
  have ha (i) : a i = u i*(coeff (f i)).1 := congrArg Prod.fst (hf i)
  have hb (i) : b i = u i*(coeff (f i)).2 := congrArg Prod.snd (hf i)
  have hi : Function.Injective f := by
    intro i j he
    by_contra hne
    apply hd i j hne
    rw [ha i,hb i,ha j,hb j,he]
    ring
  let T := univ.image f
  have hT : T.card = Fintype.card I := (card_image_of_injective _ hi).trans card_univ
  have mem (i) : f i ∈ T := mem_image_of_mem f (mem_univ i)
  let π : I ≃ ↥T := Equiv.ofBijective (fun i => ⟨f i,mem i⟩)
    ⟨fun _ _ h => hi (congrArg Subtype.val h),fun j => by
      obtain ⟨i,_,e⟩ := mem_image.mp j.property
      exact ⟨i,Subtype.ext e⟩⟩
  refine ⟨T,π,hT,?_,?_⟩
  · intro i
    have hp : (u i ^ (q/2)) ^ 2 = 1 := by
      have ho := FiniteField.odd_card_of_char_ne_two hF
      apply mul_right_cancel₀ (hu i)
      rw [← pow_mul,← pow_succ,show q/2*2+1=q by omega,FiniteField.pow_card,one_mul]
    refine ⟨_,sq_eq_one_iff.mp hp,?_⟩
    intro K _ σ x y
    have h : σ (a i)*x + σ (b i)*y = σ (u i)*(σ (A T (π i))*x + σ (B T (π i))*y) := by
      change _ = σ (u i)*(σ (coeff (f i)).1*x + σ (coeff (f i)).2*y)
      rw [ha i,hb i,map_mul,map_mul]
      ring
    rw [h,mul_pow,map_pow]
  · have hs' : Sample.NonliftingSigns T ∨ q/2+1 < T.card := by
      rcases hs with hs|hs
      · left
        intro K _ _ _ σ hc t ht
        have h (i) : quadraticChar K (linear (σ (a i)) (σ (b i)) t) =
            quadraticChar K (line σ (f i) t) := by
          have he : linear (σ (a i)) (σ (b i)) t = σ (u i)*line σ (f i) t := by
            rw [linear,line,ha i,hb i,map_mul,map_mul]
            ring
          rw [he,map_mul,Asymptotic.base_sign hF (Sample.char_transfer σ hF) hc σ _ (hu i),one_mul]
        obtain ⟨⟨i,h₁⟩,⟨j,h₂⟩⟩ := hs K σ hc t ht
        exact ⟨⟨_,mem i,(h i).symm.trans h₁⟩,⟨_,mem j,(h j).symm.trans h₂⟩⟩
      · exact Or.inr (hT.symm ▸ hs)
    intro geo
    have hm' : 8 ≤ T.card := hT.symm ▸ hm
    exact ⟨no_specialization hF hm' hs' geo,no_lift hF hm' hs' geo⟩
end
end FP.ProjectLift
