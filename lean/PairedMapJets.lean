import SpecialMap
import Mathlib.Algebra.DualNumber

/-! Point and tangent separation on the smooth locus of the full
paired-power family. We use actual affine sections over F and evaluate
them in the geometric field and over its ring of dual numbers. -/
namespace FP.PairedMap
open FP.Blocks FP.SpecialMap Polynomial TrivSqZeroExt DualNumber
noncomputable section

/-- The cross-multiplied equations for an isomorphism of two affine
marked configurations in the projective line over a local ring. -/
def Equivalent {I R : Type} [CommRing R] (x y : I → R) : Prop :=
  ∃ a b c e : R, IsUnit (a*e-b*c) ∧ ∀ i, a*x i+b = y i*(c*x i+e)

section Dual
variable {K I : Type} [Field K]

/-- A projective transformation fixing three distinct labelled points
is scalar. This works in all characteristics. -/
theorem scalar [Fintype I] (hm : 3 ≤ Fintype.card I)
    (x : I → K) (hi : Function.Injective x) (a b c e : K)
    (eq : ∀ i, a*x i+b = x i*(c*x i+e)) :
    a = e ∧ b = 0 ∧ c = 0 := by
  obtain ⟨i,j,l,hij,hil,hjl⟩ := three hm
  have lin (r s : I) (hrs : r ≠ s) : a-e = c*(x r+x s) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hi.ne hrs))
    linear_combination eq r - eq s
  have hc : c = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hi.ne hjl))
    linear_combination lin i l hil - lin i j hij
  have ha : a = e := by simpa [hc,sub_eq_zero] using lin i j hij
  have hb : b = 0 := by linear_combination eq i - x i*ha + (x i)^2*hc
  exact ⟨ha,hb,hc⟩

/-- Equality with the constant first-order configuration forces the
velocity to be the restriction of a global vector field on the line.
We derive this by expanding the projective matrix over K[ε]. -/
theorem vector_field [Fintype I] (hm : 3 ≤ Fintype.card I)
    (x : I → K) (hi : Function.Injective x) (y : I → K[ε]) (hy : ∀ i, (y i).fst = x i)
    (iso : Equivalent ((inlHom K K) ∘ x) y) :
    ∃ r s t : K, ∀ i, r + s*x i + t*(x i)^2 = (y i).snd := by
  obtain ⟨a,b,c,e,hu,h⟩ := iso
  have eq (i) : a.fst*x i+b.fst = x i*(c.fst*x i+e.fst) := by
    have hf := congrArg fst (h i)
    change a.fst*x i+b.fst = (y i).fst*(c.fst*x i+e.fst) at hf
    rwa [hy] at hf
  obtain ⟨ha,_,hc⟩ := scalar hm x hi _ _ _ _ eq
  have hn : e.fst ≠ 0 := by
    have nz : a.fst*e.fst-b.fst*c.fst ≠ 0 := (hu.map (fstHom K K K)).ne_zero
    intro he
    exact nz (by rw [he,hc]; ring)
  refine ⟨b.snd/e.fst,(a.snd-e.snd)/e.fst,-c.snd/e.fst,?_⟩
  intro i
  have hs := congrArg snd (h i)
  simp only [Function.comp_apply,show (inlHom K K) (x i) = inl (x i) from rfl,
    snd_add,DualNumber.snd_mul,snd_inl,fst_inl,fst_add,fst_mul,hy,hc] at hs
  field_simp
  linear_combination hs

end Dual

variable {F K : Type} [Field F] [Fintype F] [Field K]
local notation "q" => Fintype.card F

def formula (i : Label F) : F[X] :=
  C (eps i.2 : F) * (C (coeff i.1).1 + C (coeff i.1).2 * X)^(q/2)

def values (ι : F →+* K) (x : K) (i : Label F) := (formula i).eval₂ ι x

def jets (ι : F →+* K) (x : K) (i : Label F) : K[ε] :=
  (formula i).eval₂ ((inlHom K K).comp ι) (inl x + ε)

theorem eval_formula (ι : F →+* K) (x : K) : values ι x = sectionValue ι x := by
  funext i
  simp only [values,formula,sectionValue,line,eval₂_mul,eval₂_pow,eval₂_add,eval₂_C,eval₂_X]

theorem reduce (ι : F →+* K) (x : K) (i : Label F) : (jets ι x i).fst = values ι x i := by
  simp only [jets,values,formula,eval₂_mul,eval₂_add,eval₂_pow,eval₂_X,eval₂_C,
    RingHom.comp_apply,fst_mul,fst_pow,fst_add,fst_inl,fst_eps]
  change ι _ * (ι _ + ι _ * (x+0)) ^ (q/2) = _
  rw [add_zero]

theorem normalized (ι : F →+* K) (x : K) :
    values ι x (none,true) = 1 ∧ values ι x (none,false) = -1 ∧
    (∀ i, values ι x (some i,true) = (x-ι i)^(q/2)) ∧
    (∀ i, values ι x (some i,false) = -(x-ι i)^(q/2)) := by
  simp [eval_formula,sectionValue,line,Blocks.coeff,Blocks.eps,sub_eq_neg_add]

theorem speed (ι : F →+* K) (x : K) :
    (jets ι x (none,true)).snd = 0 ∧ (jets ι x (none,false)).snd = 0 ∧
    (jets ι x (some 0,true)).snd = ((q/2:ℕ):K)*x^(q/2-1) ∧
    (jets ι x (some 0,false)).snd = -(((q/2:ℕ):K)*x^(q/2-1)) := by
  simp only [jets,formula,eval₂_mul,eval₂_pow,eval₂_add,eval₂_C,eval₂_X]
  simp [Blocks.eps,Blocks.coeff,TrivSqZeroExt.snd_pow,Nat.pred_eq_sub_one,nsmul_eq_mul]

theorem distinct (ι : F →+* K) (hF : ringChar F ≠ 2)
    {x : K} (hx : ∀ u, ι u ≠ x) : Function.Injective (values ι x) := by
  rw [eval_formula]
  exact no_other_collisions ι hF hx

theorem separate (ι : F →+* K) (hF : ringChar F ≠ 2) (x y : K)
    (eq : Equivalent (values ι x) (values ι y)) : x = y := by
  obtain ⟨a,b,c,e,det,eq⟩ := eq
  obtain ⟨x₁,x₂,x₃,x₄⟩ := normalized ι x
  obtain ⟨y₁,y₂,y₃,y₄⟩ := normalized ι y
  apply interior_points ι hF x y a b c e det.ne_zero
  · simpa only [x₁,y₁,mul_one,one_mul] using eq (none,true)
  · simpa only [x₂,y₂,mul_neg_one,neg_one_mul] using eq (none,false)
  · intro i; simpa only [x₃,y₃] using eq (some i,true)
  · intro i; simpa only [x₄,y₄] using eq (some i,false)

theorem moving (ι : F →+* K) (hF : ringChar F ≠ 2) {x : K} (hx : ∀ u, ι u ≠ x) :
    ¬ Equivalent ((inlHom K K) ∘ values ι x) (jets ι x) := by
  intro h
  have hm : 3 ≤ Fintype.card (Label F) := by rw [label_card];have := large_card hF;omega
  obtain ⟨r,s,t,e⟩ := vector_field hm (values ι x) (distinct ι hF hx) _ (reduce ι x) h
  obtain ⟨x₁,x₂,x₃,x₄⟩ := normalized ι x
  obtain ⟨v₁,v₂,v₃,v₄⟩ := speed ι x
  apply interior_velocity ι hF x hx r s t
  · simpa [x₁,v₁] using e (none,true)
  · simpa [x₂,v₂,sub_eq_add_neg] using e (none,false)
  · simpa [x₃,v₃] using e (some 0,true)
  · simpa [x₄,v₄] using e (some 0,false)

end
end FP.PairedMap
