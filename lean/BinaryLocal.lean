import BinaryCharge

namespace FP.BinF.Data
open Finset FP.Matching
open scoped Classical
variable {α β : Type*} [DecidableEq α] [Fintype α]
variable {A B C D Z W J : Finset α} {m : Data α β}
namespace Near
variable (n : m.Near A B C D Z W J) {i : β}
include n

theorem cellR (a : m.E i ⊆ Z) (b : m.E i ⊆ W) :
    m.award Z W i + m.award Zᶜ Wᶜ i + m.u i (B ∪ C) ≤ m.u i A + m.μ (J ∩ m.E i) := by
  obtain ⟨x,hx⟩ := m.nonempty i
  have z : ¬m.E i ⊆ Zᶜ ∩ Wᶜ := fun h => (mem_compl.mp (mem_inter.mp (h hx)).1) (a hx)
  have u : m.E i \ A ⊆ J ∩ m.E i := by
    intro y hy
    obtain ⟨e,t⟩ := mem_sdiff.mp hy
    exact mem_inter.mpr ⟨Classical.byContradiction (fun j => t (n.ra y j (a e) (b e))),e⟩
  have s : m.E i ⊆ (m.E i \ (B ∪ C)) ∪ J := by
    intro y e
    by_cases j : y ∈ J
    · exact mem_union_right _ j
    have r := n.ra y j (a e) (b e)
    exact mem_union_left _ (mem_sdiff.mpr ⟨e,fun h =>
      (mem_union.mp h).elim (disjoint_left.mp n.ab r) (disjoint_left.mp n.ac r)⟩)
  have h : 0.9895 ≤ m.μ (m.E i) := (m.size i).1
  have o : m.u i (B ∪ C) = 0 := Binary.zero (x := m.μ (m.E i \ (B ∪ C)))
    (by linarith only [h,m.ni s,n.small])
  have l : 0.0405 - m.μ (m.E i \ A) ≤ m.u i A := Binary.ramp _
  rw [award, if_pos (subset_inter a b),award,if_neg z,o]
  linarith only [l,m.mono u]

theorem cellP (a : m.E i ⊆ Z) (b : m.E i ⊆ Wᶜ) :
    m.award Z W i + m.award Zᶜ Wᶜ i + m.u i (B ∪ C) ≤ m.u i B + m.μ (J ∩ m.E i) := by
  obtain ⟨x,hx⟩ := m.nonempty i
  have z : ¬m.E i ⊆ Zᶜ ∩ Wᶜ := fun h => (mem_compl.mp (mem_inter.mp (h hx)).1) (a hx)
  have w : ¬m.E i ⊆ Z ∩ W := fun h => mem_compl.mp (b hx) (mem_inter.mp (h hx)).2
  rw [award,if_neg w,award,if_neg z,zero_add,zero_add]
  apply Binary.lipschitz (m.nn _)
  apply m.ni
  intro y hy
  obtain ⟨e,t⟩ := mem_sdiff.mp hy
  by_cases j : y ∈ J
  · exact mem_union_right _ (mem_inter.mpr ⟨j,e⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨e,fun q =>
    (mem_union.mp q).elim t (fun c => (n.cq y j c).1 (a e))⟩)

theorem inside (h : m.inner Z W i) :
    m.award Z W i + m.award Zᶜ Wᶜ i + m.u i (B ∪ C) ≤
      m.u i A + m.u i B + m.u i C + m.u i D + m.μ (J ∩ m.E i) := by
  have a : 0 ≤ m.u i A := c_nonneg _ _ _
  have b : 0 ≤ m.u i B := c_nonneg _ _ _
  have c : 0 ≤ m.u i C := c_nonneg _ _ _
  have d : 0 ≤ m.u i D := c_nonneg _ _ _
  rcases either_side h.1 with z|z <;> rcases either_side h.2 with w|w
  · linarith only [n.cellR z w,b,c,d]
  · linarith only [n.cellP z w,a,c,d]
  · have t := n.swap.cellP w z
    have r : m.award W Z i = m.award Z W i := by unfold award; rw [inter_comm]
    have s : m.award Wᶜ Zᶜ i = m.award Zᶜ Wᶜ i := by unfold award; rw [inter_comm]
    rw [r,s,union_comm C B] at t
    linarith only [t,a,b,d]
  · have t := n.turn.cellR z w
    rw [compl_compl,compl_compl,union_comm C B] at t
    linarith only [t,a,b,c]

theorem single_center (cr : Cross (m.E i) Z) :
    m.v i Z (A ∪ B) + m.v i W (A ∪ C) ≤
      m.u i A + m.u i D + m.payment J (m.paid Z (A ∪ B)) i := by
  have a : 0 ≤ m.u i A := c_nonneg _ _ _
  have d : 0 ≤ m.u i D := c_nonneg _ _ _
  have y : m.v i W (A ∪ C) = 0 := by
    by_cases w : Cross (m.E i) W
    · have f : ¬0 < m.first W (A ∪ C) i := fun t =>
        cr.2 (disjoint_left.mpr (fun _ e => mem_compl.mp ((n.swap.first_support t).1 e)))
      have g : ¬0 < m.first Wᶜ (A ∪ C)ᶜ i := fun t => cr.1 ((n.swap.second_support t).1)
      rw [m.clauses]
      exact le_antisymm (max_le (le_of_not_gt f) (le_of_not_gt g))
        (le_trans (m.first_bound _ _ _).1 (le_max_left _ _))
    · simp [v,center,w]
  rw [y,add_zero]
  by_cases h : m.paid Z (A ∪ B) i
  · rw [payment,if_pos h,m.clauses]
    apply max_le
    · rcases le_or_gt (m.first Z (A ∪ B) i) 0 with f|f
      · linarith only [a,d,f,m.nn (J ∩ m.E i)]
      · linarith only [a,(n.first_support f).2]
    · rcases le_or_gt (m.first Zᶜ (A ∪ B)ᶜ i) 0 with f|f
      · linarith only [a,d,f,m.nn (J ∩ m.E i)]
      · linarith only [d,(n.second_support f).2]
  · exact le_trans (le_of_not_gt h) (add_nonneg (add_nonneg a d) (m.pay_nonneg _ _ _))

theorem crossing (cr : Cross (m.E i) Z) :
    m.award Z W i + m.award Zᶜ Wᶜ i + m.u i (B ∪ C) +
      m.v i Z (A ∪ B) + m.v i W (A ∪ C) ≤
    m.u i A + m.u i B + m.u i C + m.u i D + m.payment J (m.paid Z (A ∪ B)) i := by
  have a : ¬m.E i ⊆ Z ∩ W := fun h => cr.1 (Subset.trans h inter_subset_left)
  have b : ¬m.E i ⊆ Zᶜ ∩ Wᶜ := fun h =>
    cr.2 (disjoint_left.mpr (fun _ e => mem_compl.mp (mem_inter.mp (h e)).1))
  rw [award,if_neg a,award,if_neg b,n.no_ordinary cr]
  have bc : 0 ≤ m.u i B := c_nonneg _ _ _
  have cc : 0 ≤ m.u i C := c_nonneg _ _ _
  linarith only [bc,cc,n.single_center cr]

theorem local_bound (i : β) :
    m.award Z W i + m.award Zᶜ Wᶜ i + m.u i (B ∪ C) +
      m.v i Z (A ∪ B) + m.v i W (A ∪ C) ≤
    m.u i A + m.u i B + m.u i C + m.u i D + m.payment J (m.inner Z W) i +
      m.payment J (m.paid Z (A ∪ B)) i + m.payment J (m.paid W (A ∪ C)) i := by
  have a := m.pay_nonneg J (m.inner Z W) i
  have b := m.pay_nonneg J (m.paid Z (A ∪ B)) i
  have c := m.pay_nonneg J (m.paid W (A ∪ C)) i
  by_cases z : Cross (m.E i) Z
  · linarith only [n.crossing z,a,c]
  by_cases w : Cross (m.E i) W
  · have t := n.swap.crossing w
    have r : m.award W Z i = m.award Z W i := by unfold award; rw [inter_comm]
    have s : m.award Wᶜ Zᶜ i = m.award Zᶜ Wᶜ i := by unfold award; rw [inter_comm]
    rw [r,s,union_comm C B] at t
    linarith only [t,a,b]
  have h : m.inner Z W i := ⟨z,w⟩
  have f : m.v i Z (A ∪ B) = 0 := by simp [v,center,z]
  have g : m.v i W (A ∪ C) = 0 := by simp [v,center,w]
  have k : m.payment J (m.inner Z W) i = m.μ (J ∩ m.E i) := if_pos h
  linarith only [n.inside h,b,c,k,f,g]

end Near
end FP.BinF.Data
