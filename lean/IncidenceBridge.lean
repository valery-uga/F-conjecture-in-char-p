import IncidenceMap
import Incidence

namespace FP.Uniform.Incidence
open Finset Ties
variable {α : Type} [DecidableEq α] [Fintype α] {n : ℕ}
variable (ι : α ≃ Fin n) (v : α → State)

noncomputable def side (p : State → Bool) := code ι (traceOn v p univ)

theorem side_mem (p : State → Bool) (T : Finset α) :
    code ι (traceOn v p T) = code ι T &&& side ι v p := by
  rw [side,← code_and]
  congr 1
  ext x
  simp [traceOn]

theorem side_hit (p : State → Bool) (T : Finset α) :
    (code ι T &&& side ι v p != 0) = hits v T p := by
  rw [← side_mem,Bool.eq_iff_iff,code_hit,hits_iff]
  simp [traceOn,Finset.Nonempty]

theorem side_cross (p : State → Bool) (T : Finset α) :
    cross (code ι T) (side ι v p) = crosses (hits v T) p := by
  unfold cross crosses
  rw [side_hit]
  congr 1
  rw [Bool.eq_iff_iff,hits_iff,← side_mem]
  simp only [bne_iff_ne,ne_eq,(code_inj ι).eq_iff]
  constructor
  · intro hn
    by_contra! h
    apply hn
    ext x
    by_cases hx : x ∈ T
    · have hv := h x hx
      simp [traceOn,hx] at hv ⊢
      exact hv
    · simp [traceOn,hx]
  · rintro ⟨x,hx,hv⟩ he
    have hh := (mem_filter.mp (show x ∈ traceOn v p T by rwa [he])).2
    simp [hh] at hv

theorem cellR : side ι v R = side ι v State.z &&& side ι v State.w := by
  unfold side
  rw [← code_and]
  congr 1
  ext x
  simp [traceOn,R]
theorem cellS : side ι v S = (2^n - 1) ^^^ (side ι v State.z ||| side ι v State.w) := by
  unfold side
  rw [← code_or,← code_compl]
  congr 1
  ext x
  simp [traceOn,S]
theorem cellP : side ι v P = side ι v State.z ^^^ (side ι v State.z &&& side ι v State.w) := by
  rw [← cellR]
  unfold side
  rw [← code_diff _ _ _ (by intro x; simp [traceOn,R]; tauto)]
  congr 1
  ext x
  cases hz : (v x).z <;> simp [traceOn,P,R,hz]
theorem cellQ : side ι v Q = side ι v State.w ^^^ (side ι v State.z &&& side ι v State.w) := by
  rw [← cellR]
  unfold side
  rw [← code_diff _ _ _ (by intro x; simp [traceOn,R])]
  congr 1
  ext x
  cases hw : (v x).w <;> simp [traceOn,Q,R,hw]

theorem both_code (T : Finset α) :
    both (code ι T) (side ι v State.z) (side ι v State.w) = Ties.both (hits v T) := by
  simp only [both,Ties.both,side_cross]

theorem miss_code (p : State → Bool) (T : Finset α) :
    missed (side ι v State.z) (side ι v State.w) (side ι v p) (code ι T) =
      (Ties.both (hits v T) && !hits v T p) := by
  unfold missed
  rw [both_code,← side_hit ι v]
  generalize code ι T &&& side ι v p = x
  cases x <;> rfl

omit [Fintype α] [DecidableEq α] in
theorem population (T : Finset α) : pop n (code ι T) = T.card := code_pop ι T

open FP.Uniform.Odd FP.Blocks
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "V" => Label F
local notation "small" => base F false
local notation "mixed" => base F true

structure Encoded (idx : Label F ≃ Fin n) (z w m : ℕ) (es ks : List ℕ) : Prop where
  full : m = 2^n - 1
  first : z = side idx (base F false) State.z
  last : w = side idx (base F false) State.w
  e : ∀ T ∈ E F, code idx T ∈ es
  k : ∀ T ∈ K F, code idx T ∈ ks

variable {idx : Label F ≃ Fin n} {z w m : ℕ} {es ks : List ℕ}

theorem code_zm : side idx mixed State.z = side idx small State.z := rfl
theorem code_wm : side idx mixed State.w = (2^n-1) ^^^ side idx small State.w := by
  unfold side
  rw [← code_compl]
  congr 1
  ext x
  simp [traceOn,base,ec,pairState,sideAt,Blocks.center,mask]

theorem code_common (h : Encoded idx z w m es ks) (hc : common z w m es ks) :
    C1 mixed ∧ C2 small := by
  simp only [common,Bool.and_eq_true,List.all_eq_true] at hc
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hc
  have hr : z &&& w = side idx small R := by rw [cellR,h.first,h.last]
  have hs : m ^^^ (z ||| w) = side idx small S := by rw [cellS,h.full,h.first,h.last]
  have hw : m ^^^ w = side idx mixed State.w := by rw [code_wm,h.full,h.last]
  have hz : z = side idx mixed State.z := h.first
  have hr' : z &&& (m ^^^ w) = side idx mixed R := by rw [cellR,hw,hz]
  have hs' : m ^^^ (z ||| (m ^^^ w)) = side idx mixed S := by rw [cellS,hw,hz,h.full]
  have hp : z ^^^ (z &&& w) = side idx small P := by rw [cellP,h.first,h.last]
  have hq : w ^^^ (z &&& w) = side idx small Q := by rw [cellQ,h.first,h.last]
  refine ⟨?_,?_,?_,?_⟩
  · intro T ht hb
    have hv := h₁ _ (h.e _ ht)
    rw [Nat.and_assoc,hr',hs',hw,hz,both_code,side_hit,side_hit,hb] at hv
    simpa using hv
  · intro T ht hb
    have hv := h₂ _ (h.e _ ht)
    rw [hs,h.first,h.last,miss_code,hb] at hv
    simpa using hv
  · intro T ht hb
    have hv := h₃ _ (h.k _ ht)
    rw [hr,h.first,h.last,miss_code,hb] at hv
    simpa using hv
  · intro T ht hm U hu
    obtain ⟨hu,he⟩ := mem_filter.mp hu
    have ht' : missed z w (m ^^^ (z ||| w)) (code idx T) = true := by
      rw [hs,h.first,h.last,miss_code]
      exact hm
    have hu' : missed z w (z &&& w) (code idx U) = true := by
      rw [hr,h.first,h.last,miss_code]
      exact he
    have hv := h₄ (code idx T) (List.mem_filter.mpr ⟨h.k _ ht,ht'⟩)
      (code idx U) (List.mem_filter.mpr ⟨h.e _ hu,hu'⟩)
    rw [hp,hq,← code_and,side_hit,side_hit] at hv
    exact ⟨filter_nonempty_iff.mpr ((hits_iff _ _ _).mp hv.1),
      filter_nonempty_iff.mpr ((hits_iff _ _ _).mp hv.2)⟩

theorem code_bad (h : Encoded idx z w m es ks) {T : Finset V}
    (ht : T ∈ exList small) : code idx T ∈ es.filter (missed z w (z &&& w)) := by
  obtain ⟨ht,he⟩ := mem_filter.mp ht
  apply List.mem_filter.mpr
  refine ⟨h.e _ ht,?_⟩
  rw [h.first,h.last,← cellR,miss_code]
  exact he

theorem code_union (p : State → Bool) (T U : Finset α) :
    code ι (unionTwo v p T U) = (code ι T ||| code ι U) &&& side ι v p := by
  rw [← code_or,← side_mem]
  congr 1
  ext x
  simp [traceOn,unionTwo,or_and_right]

theorem proof25 (idx : V ≃ Fin 52) (h : Encoded idx z25 w25 m25 E25 K25) :
    residual25 F := by
  obtain ⟨h₁,h₂⟩ := code_common h common25
  refine ⟨h₁,h₂,?_⟩
  intro T ht U hu hne
  have hh := List.all_eq_true.mp (List.all_eq_true.mp c3 _ (code_bad h ht)) _ (code_bad h hu)
  have hP : z25 ^^^ (z25 &&& w25) = side idx small P := by rw [cellP,h.first,h.last]
  have hQ : w25 ^^^ (z25 &&& w25) = side idx small Q := by rw [cellQ,h.first,h.last]
  have hd := (code_inj idx).ne hne
  rw [hP,hQ,← code_union,← code_union,population,population] at hh
  simpa [hd] using hh

end FP.Uniform.Incidence
