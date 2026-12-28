import Three

/-! The local geometry of the marked sections in §5.1. A center is specified
by a rational base coordinate and a value in the affine chart of the ruled
surface. We determine its labels by evaluation, before using any block data. -/
noncomputable section
namespace FP.Three
open Descent Finset Polynomial

abbrev K := Rank.Cubic.F
abbrev Sections := K → K[X]
abbrev CenterPoint := K × K

def sections : Sections := fun i => (X - C i)^13 - X^13

def coordinate (d : ℕ) (f : Sections) : Option K → K → K
  | none => fun i => (f i).coeff d
  | some z => fun i => (f i).eval z

/-- Local conditions under which one blow-up at each collision point
separates all finite sections. The section labelled 27 is at infinity
in the fibers and never meets a finite section. -/
structure Simple (d : ℕ) (f : Sections) : Prop where
  bounded : ∀ i, (f i).natDegree ≤ d
  infinity : Function.Injective (coordinate d f none)
  away : ∀ (E : Type) [Field E] (ι : K →+* E) (t : E), (∀ a, ι a ≠ t) →
    Function.Injective (fun i => (f i).eval₂ ι t)
  separate : ∀ z : K, ∃ i j, (f i).eval z ≠ (f j).eval z
  order : ∀ z i j : K, i ≠ j → (f i).eval z = (f j).eval z →
    rootMultiplicity z (f i - f j) = 1

theorem value (i z : K) : (sections i).eval z = (z-i)^13 - z^13 := by
  simp [sections]

theorem value_infinity (i : K) : coordinate 12 sections none i = -i :=
  (infinity_coefficient Rank.Cubic.char3 i).2

theorem infinity_injective : Function.Injective (coordinate 12 sections none) := by
  intro i j h
  rwa [value_infinity,value_infinity,neg_inj] at h

theorem separated {E : Type} [Field E] (ι : K →+* E) (t : E) (ht : ∀ a, ι a ≠ t) :
    Function.Injective (fun i => (sections i).eval₂ ι t) := by
  intro i j hij
  by_contra hn
  simp only [sections,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C] at hij
  obtain ⟨r,_,hr⟩ := (collisions Rank.Cubic.card Rank.Cubic.char3 ι i j hn t).mp hij
  exact ht _ hr.symm

theorem first_derivative (i z : K) :
    (derivative (sections i)).eval z = 13 * (z-i)^12 - 13 * z^12 := by
  simp [sections,derivative_pow]

theorem order_of_derivative {R : Type} [Field R] (z : R) (f g : R[X])
    (he : f.eval z = g.eval z) (hd : (derivative f).eval z ≠ (derivative g).eval z) :
    rootMultiplicity z (f - g) = 1 := by
  have hr : IsRoot (f - g) z := by
    rw [IsRoot.def,eval_sub,he,sub_self]
  have hh : ¬IsRoot (derivative (f - g)) z := by
    rw [IsRoot.def,map_sub,eval_sub,sub_eq_zero]
    exact hd
  have hn : f - g ≠ 0 := by
    intro h
    exact hh (by rw [h,map_zero,IsRoot.def,eval_zero])
  have hpos := (rootMultiplicity_pos hn).mpr hr
  have hle : ¬1 < rootMultiplicity z (f - g) :=
    fun h => hh ((one_lt_rootMultiplicity_iff_isRoot hn).mp h).2
  omega

theorem contact_order (z i j : K) (hne : i ≠ j)
    (he : (sections i).eval z = (sections j).eval z) :
    rootMultiplicity z (sections i - sections j) = 1 := by
  apply order_of_derivative _ _ _ he
  rw [first_derivative,first_derivative]
  rw [value,value] at he
  exact transverse Rank.Cubic.char3 z i j hne he

theorem simple : Simple 12 sections := by
  refine ⟨fun i => (infinity_coefficient Rank.Cubic.char3 i).1,infinity_injective,
    fun _ _ ι t ht => separated ι t ht,?_,contact_order⟩
  intro z
  refine ⟨z,z-1,?_⟩
  rw [value,value,ne_eq,sub_left_inj,sub_self,sub_sub_cancel,zero_pow (by decide : 13 ≠ 0),one_pow]
  exact zero_ne_one

def fiber (f : Sections) (p : CenterPoint) : Finset K :=
  univ.filter fun i => (f i).eval p.1 = p.2

def centers (f : Sections) : Finset CenterPoint :=
  univ.filter fun p => 2 ≤ (fiber f p).card

def marked (f : Sections) (p : CenterPoint) : S := (fiber f p).map labels

def sign (b : Bool) : K := if b then 1 else -1

theorem sign_cases (b : Bool) : sign b = 1 ∨ sign b = -1 := by
  cases b <;> simp [sign]

theorem sign_injective : Function.Injective sign := by
  intro b c h
  cases b <;> cases c <;> first | rfl | exact False.elim (by revert h; decide +kernel)

def point (a : K × Bool) : CenterPoint := (a.1,sign a.2 - a.1^13)

theorem point_fiber (a : K × Bool) :
    fiber sections (point a) = block a.1 (sign a.2) := by
  ext i
  simp [fiber,point,value,mem_block]

theorem point_size (a : K × Bool) : (fiber sections (point a)).card = 13 := by
  rw [point_fiber]
  exact block_card Rank.Cubic.card Rank.Cubic.char3 _ _ (sign_cases _)

theorem point_injective : Function.Injective point := by
  rintro ⟨z,b⟩ ⟨w,c⟩ h
  change (z,sign b - z^13) = (w,sign c - w^13) at h
  obtain ⟨rfl,he⟩ := Prod.mk.inj h
  exact Prod.ext rfl (sign_injective (sub_left_inj.mp he))

/-- A repeated value must come from a label different from z.
The two signs give exactly all such values. -/
theorem all_centers : centers sections = univ.image point := by
  ext p
  rw [centers,mem_filter,and_iff_right (mem_univ _),mem_image]
  constructor
  · intro hp
    obtain ⟨i,hi,hne⟩ := Finset.exists_mem_ne (s := fiber sections p)
      (by omega : 1 < (fiber sections p).card) p.1
    have hm : i ∈ block p.1 1 ∪ block p.1 (-1) := by
      rw [sign_partition Rank.Cubic.card]
      exact mem_erase.mpr ⟨hne,mem_univ _⟩
    obtain ⟨b,hb⟩ : ∃ b, (p.1 - i)^13 = sign b := by
      rcases mem_union.mp hm with h|h
      · exact ⟨true,mem_block.mp h⟩
      · exact ⟨false,mem_block.mp h⟩
    have he := (mem_filter.mp hi).2
    rw [value,hb] at he
    refine ⟨(p.1,b),mem_univ _,?_⟩
    change (p.1,sign b - p.1^13) = p
    rw [he]
  · rintro ⟨a,_,rfl⟩
    rw [point_size]
    decide

theorem marked_point (a : K × Bool) :
    marked sections (point a) = (block a.1 (sign a.2)).map labels := by
  rw [marked,point_fiber]

theorem marked_injective : Function.Injective (marked sections ∘ point) := by
  intro a b he
  simp only [Function.comp_apply,marked_point] at he
  obtain ⟨h₁,h₂⟩ := blocks_distinct Rank.Cubic.card Rank.Cubic.char3 _ _ _ _
    (sign_cases _) (sign_cases _) (map_injective labels he)
  exact Prod.ext h₁ (sign_injective h₂)

theorem no_star (f : Sections) (p : CenterPoint) : 27 ∉ marked f p := by
  intro h
  obtain ⟨i,_,hi⟩ := mem_map.mp h
  exact encode_ne i hi

theorem degree_count (i : K) :
    (∑ p ∈ centers sections, if labels i ∈ marked sections p then (1 : ℤ) else 0) = 26 := by
  rw [all_centers,sum_image point_injective.injOn,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,marked_point,mem_map',sign,↓reduceIte,Bool.false_eq_true]
  exact_mod_cast incidences Rank.Cubic.card Rank.Cubic.char3 i

/-- After forgetting label 27 the central component keeps the finite
mark z and both nodes. -/
theorem residual_label (z : K) :
    fiber sections (point (z,true)) ∪ fiber sections (point (z,false)) = univ.erase z ∧
    Disjoint (fiber sections (point (z,true))) (fiber sections (point (z,false))) := by
  rw [point_fiber,point_fiber]
  exact ⟨sign_partition Rank.Cubic.card z,disjoint_signs Rank.Cubic.char3 z⟩

end FP.Three
