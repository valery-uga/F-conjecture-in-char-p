import ThreeMap

/-! Local charts on the blown-up ruled surface in §5.1. -/
noncomputable section
namespace FP.Three
open Descent Finset Polynomial

/-- In the blow-up chart with exceptional coordinate
u = (y − p₂)/(t − p₁), this polynomial describes the strict transform. -/
def transform (f : Sections) (p : CenterPoint) (i : K) :=
  (f i - C p.2) /ₘ (X - C p.1)

theorem chart_identity (f : Sections) (p : CenterPoint) {i : K} (hi : i ∈ fiber f p) :
    (X - C p.1) * transform f p i = f i - C p.2 := by
  apply mul_divByMonic_eq_iff_isRoot.mpr
  rw [IsRoot.def,eval_sub,eval_C,sub_eq_zero]
  exact (mem_filter.mp hi).2

theorem exceptional_value (f : Sections) (p : CenterPoint) {i : K} (hi : i ∈ fiber f p) :
    (transform f p i).eval p.1 = (derivative (f i)).eval p.1 := by
  have h := congrArg (fun g : K[X] => (derivative g).eval p.1) (chart_identity f p hi)
  simpa only [derivative_mul,derivative_sub,derivative_C,derivative_X,sub_zero,one_mul,eval_add,
    eval_mul,eval_sub,eval_C,eval_X,sub_self,zero_mul,add_zero] using h

theorem tangent_ne {R : Type} [Field R] (z : R) (f g : R[X])
    (he : f.eval z = g.eval z) (h : rootMultiplicity z (f-g) = 1) :
    (derivative f).eval z ≠ (derivative g).eval z := by
  have hn : f-g ≠ 0 := by
    intro hz
    rw [hz] at h
    simp at h
  intro hh
  have hm : 1 < rootMultiplicity z (f-g) := by
    apply (one_lt_rootMultiplicity_iff_isRoot hn).mpr
    simp only [IsRoot.def,derivative_sub,eval_sub,he,hh,sub_self,and_self]
  omega

theorem separated_after_blowup {d : ℕ} {f : Sections} (h : Simple d f) (p : CenterPoint) :
    Set.InjOn (fun i => (transform f p i).eval p.1) (fiber f p : Set K) := by
  intro i hi j hj he
  change (transform f p i).eval p.1 = (transform f p j).eval p.1 at he
  rw [exceptional_value f p hi,exceptional_value f p hj] at he
  by_contra hne
  have hv : (f i).eval p.1 = (f j).eval p.1 :=
    (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  exact tangent_ne _ _ _ hv (h.order _ _ _ hne hv) he

/-- On the strict transform of a rational fiber, each distinct finite
value gives one mark or one node. The remaining special point is 27. -/
def central (f : Sections) (z : K) := univ.image (fun i => (f i).eval z)

/-- The node at infinity of this affine chart is additional to these marks. -/
def tail (f : Sections) (p : CenterPoint) :=
  (fiber f p).image (fun i => (transform f p i).eval p.1)

def splits : Finset S := univ.filter fun A => 27 ∉ A ∧ 2 ≤ A.card ∧ A.card ≤ 26

/-- Conditions on arbitrary sections of the ruled surface. The two stability
inequalities include the extra point on the central component and the node
on each exceptional component. -/
structure StableSurface (d : ℕ) (f : Sections) : Prop extends Simple d f where
  chart : ∀ p ∈ centers f, ∀ i ∈ fiber f p, (X - C p.1) * transform f p i = f i - C p.2
  distinct : ∀ p ∈ centers f,
    Set.InjOn (fun i => (transform f p i).eval p.1) (fiber f p : Set K)
  central_stable : ∀ z, 3 ≤ (central f z).card + 1
  tail_stable : ∀ p ∈ centers f, 3 ≤ (tail f p).card + 1
  split : ∀ p ∈ centers f, marked f p ∈ splits

theorem stable {d : ℕ} {f : Sections} (h : Simple d f) : StableSurface d f := by
  refine ⟨h, fun p _ _ hi => chart_identity f p hi,fun p _ => separated_after_blowup h p,?_,?_,?_⟩
  · intro z
    obtain ⟨i,j,hne⟩ := h.separate z
    have hh : 1 < (central f z).card := one_lt_card_iff.mpr
      ⟨_,_,mem_image_of_mem _ (mem_univ i),mem_image_of_mem _ (mem_univ j),hne⟩
    omega
  · intro p hp
    rw [tail,card_image_of_injOn (separated_after_blowup h p)]
    exact Nat.succ_le_succ (mem_filter.mp hp).2
  · intro p hp
    have hne : (fiber f p).card < Fintype.card K := by
      obtain ⟨i,j,hij⟩ := h.separate p.1
      by_cases hi : i ∈ fiber f p
      · apply card_lt_univ_of_notMem (x := j)
        intro hj
        exact hij ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
      · exact card_lt_univ_of_notMem hi
    rw [Rank.Cubic.card] at hne
    refine mem_filter.mpr ⟨mem_univ _,no_star _ _,?_⟩
    rw [marked,card_map]
    exact ⟨(mem_filter.mp hp).2,Nat.le_of_lt_succ hne⟩

/-- Each fiber at z has precisely three finite values. In particular, its
central component stays stable after forgetting the mark at infinity. -/
theorem central_values (z : K) :
    central sections z = ({0,1,-1} : Finset K).image (fun x => x - z^13) := by
  ext y
  rw [central,mem_image,mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩
    refine ⟨(z-i)^13,?_,(value i z).symm⟩
    by_cases he : i = z
    · simp [he]
    have hm : i ∈ block z 1 ∪ block z (-1) := by
      rw [sign_partition Rank.Cubic.card]
      exact mem_erase.mpr ⟨he,mem_univ i⟩
    exact mem_insert_of_mem (by simpa only [mem_union,mem_block,mem_insert,mem_singleton] using hm)
  · rintro ⟨b,hb,rfl⟩
    rcases mem_insert.mp hb with rfl|hb
    · exact ⟨z,mem_univ _,by rw [value,sub_self,zero_pow (by decide : 13 ≠ 0)]⟩
    have hsign : b = 1 ∨ b = -1 := by simpa using hb
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (block z b).card by
      rw [block_card Rank.Cubic.card Rank.Cubic.char3 z b hsign]; decide)
    exact ⟨i,mem_univ _,by rw [value,mem_block.mp hi]⟩

theorem after_forgetting (z : K) : (central sections z).card = 3 := by
  rw [central_values,card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)]
  have h₁ : (0 : K) ∉ ({1,-1} : Finset K) := by simp
  have h₂ : (1 : K) ≠ -1 := by decide +kernel
  rw [card_insert_of_notMem h₁,card_pair h₂]

theorem tail_size {p : CenterPoint} (hp : p ∈ centers sections) :
    (tail sections p).card = 13 := by
  rw [tail,card_image_of_injOn (separated_after_blowup simple p)]
  rw [all_centers] at hp
  obtain ⟨a,_,rfl⟩ := mem_image.mp hp
  exact point_size a

end FP.Three
