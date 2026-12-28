import FiveTestExact
import FiveTestReduced

/-! The first family, including both orientations of each third center.
The two equality cases use the packed kernel proofs from FiveTestExact. -/
namespace FP.Five.Test
open Centers

theorem empty_price : h ∅ = 0 := by
  have t : wt ∅ = 0 := by simp [wt,weight]
  have := wt_compl ∅
  exact (small_value _ (by omega) (by omega)).trans t

theorem same {x : Set V} (hx : h x ≤ 14029) : Short x x := by
  unfold Short flags
  simp only [diff,Set.inter_self,Set.union_self,Set.sdiff_self,empty_price]
  omega

theorem disjoint {x y : Set V} (hx : h x ≤ 14029) (hy : h y ≤ 14029)
    (hd : x ∩ y = ∅) (hs : wt (x ∪ y)ᶜ ≤ 28058) : Short x y := by
  have a : x \ y = x := by
    ext i
    have n : i ∉ x ∩ y := by simp [hd]
    simp only [Set.mem_sdiff,Set.mem_inter_iff] at *
    tauto
  have b : y \ x = y := by
    ext i
    have n : i ∉ x ∩ y := by simp [hd]
    simp only [Set.mem_sdiff,Set.mem_inter_iff] at *
    tauto
  have c := cap (x ∪ y)ᶜ
  rw [symm] at c
  unfold Short flags
  rw [hd,empty_price,a,b,diff,a,b]
  omega

theorem first_case : ∀ q : G, word 0 q = 153388102923 ∨ word 0 q = 843044309748 ∨
    word 0 q = 730793292148 ∨ word 0 q = 368718334091 := by decide +kernel

theorem first_all (q : G) : Short (set (rep 0)) (set (word 0 q)) := by
  have hx : h (set (rep 0)) ≤ 14029 := (rep_le 0).trans_eq first_row.2
  have hy : h (set (word 0 q)) ≤ 14029 := (word_le 0 q false).trans_eq first_row.2
  rw [first_row.1] at hx ⊢
  rcases first_case q with t|t|t|t <;> rw [t] at hy ⊢
  · exact same hx
  · apply disjoint hx hy
    · rw [← and_set,show (153388102923:ℕ) &&& 843044309748 = 0 by decide]
      ext v; simp [set]
    · rw [← or_set,← reverse_set,raw_eq]
      decide +kernel
  · exact crossing₁
  · exact crossing₂

theorem first_pair (q : G) (b : Bool) :
    let x := rep 0
    let y := flip b (word 0 q)
    ∃ k l, rawPrice (x &&& y) k + rawPrice (x ||| y) l ≤ radius 0 + radius 0 := by
  intro x y
  simp only [raw_price,and_set,or_set]
  apply bound_pair
  rw [first_row.2,show (14029:ℤ) + 14029 = 28058 by decide]
  have a := first_all q
  cases b
  · exact a.1
  · have e : set y = (set (word 0 q))ᶜ := reverse_set _
    have f : set x ∪ (set (word 0 q))ᶜ = (set (word 0 q) \ set x)ᶜ := by ext; simp; tauto
    rw [e,f,symm]
    exact a.2.1

theorem first_triple (k : I) (q r : G) (b : Bool) :
    let x := rep 0
    let y := word 0 q
    let z := flip b (word k r)
    let u := radius k + rawWeight (x ^^^ y ^^^ z)
    ∃ a d e f, rawPrice (x &&& y) a + rawPrice (x &&& reverse y) d +
      rawPrice (y &&& reverse x) e + rawPrice (x ||| y) f ≤ radius 0 + radius 0 + u := by
  intro x y z u
  simp only [raw_price,and_set,or_set,reverse_set]
  apply bound_triple
  rw [first_row.2,show (14029:ℤ) + 14029 = 28058 by decide]
  refine (first_all q).2.2.trans (add_le_add le_rfl ?_)
  unfold u
  rw [raw_dist,xor_set]
  exact (lip _ (set z)).trans (add_le_add (word_le k r b) le_rfl)

end FP.Five.Test
