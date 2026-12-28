import BinaryPart
namespace FP.BinF
open Finset FP.Matching
open scoped Classical
variable {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β]
variable {A B C D Z W J : Finset α}
namespace Data
variable {m : Data α β}

/-- Equalities of the cells outside the error set are used only as
inclusions, so this argument also allows a larger error set. -/
structure Near (m : Data α β) (A B C D Z W J : Finset α) : Prop extends Part A B C D where
  z : Z ∈ m.blocks
  w : W ∈ m.blocks
  diff : Different Z W
  small : m.μ J < 0.084
  ra : ∀ x, x ∉ J → x ∈ Z → x ∈ W → x ∈ A
  sd : ∀ x, x ∉ J → x ∉ Z → x ∉ W → x ∈ D
  bp : ∀ x, x ∉ J → x ∈ B → x ∈ Z ∧ x ∉ W
  cq : ∀ x, x ∉ J → x ∈ C → x ∉ Z ∧ x ∈ W

omit [Fintype β] in
theorem mono (m : Data α β) {X Y : Finset α} (sub : X ⊆ Y) : m.μ X ≤ m.μ Y :=
  monotone_mass m.pos.le sub

omit [Fintype β] in
theorem ni (m : Data α β) {X Y H : Finset α} (sub : X ⊆ Y ∪ H) : m.μ X ≤ m.μ Y + m.μ H :=
  cover m.pos.le sub

omit [Fintype β] in
theorem bigR (m : Data α β) (z : Z ∈ m.blocks) (w : W ∈ m.blocks)
    (h : Different Z W) (i : β) (cr : Cross (m.E i) Z)
    (mi : m.μ (m.E i ∩ (Z ∩ W)) < 0.234) : m.E i ⊆ Wᶜ := by
  by_cases a : m.E i ⊆ W
  · have eq : m.E i ∩ (Z ∩ W) = m.E i ∩ Z := by
      ext x
      have : x ∈ m.E i → x ∈ W := fun t => a t
      simp only [mem_inter]; tauto
    rw [eq] at mi
    have b : 0.486 ≤ m.μ (m.E i ∩ Z) := m.cross i Z z cr
    linarith only [mi,b]
  by_cases b : Disjoint (m.E i) W
  · exact fun _ hx => mem_compl.mpr (disjoint_left.mp b hx)
  exact False.elim (not_lt_of_ge (m.compatible i Z W z w h cr ⟨a,b⟩) mi)

namespace Near
variable (n : m.Near A B C D Z W J)
include n
omit [Fintype β]
theorem swap : m.Near A C B D W Z J := by
  refine ⟨n.toPart.swapBC,n.w,n.z,⟨Ne.symm n.diff.1,?_⟩,n.small,?_,?_,?_,?_⟩
  · intro h
    exact n.diff.2 (by rw [← h,compl_compl])
  · exact fun x h a b => n.ra x h b a
  · exact fun x h a b => n.sd x h b a
  · exact fun x h a => (n.cq x h a).symm
  · exact fun x h a => (n.bp x h a).symm

theorem turn : m.Near D C B A Zᶜ Wᶜ J := by
  have t := n.toPart.swapAB.swapBC.swapCD.swapAB.swapBC.swapAB
  refine ⟨t,m.comp Z n.z,m.comp W n.w,⟨?_,?_⟩,n.small,?_,?_,?_,?_⟩
  · exact fun h => n.diff.1 (compl_injective h)
  · exact fun h => n.diff.2 (compl_injective h)
  · exact fun x h a b => n.sd x h (mem_compl.mp a) (mem_compl.mp b)
  · simp only [mem_compl,not_not]
    exact n.ra
  · simp only [mem_compl,not_not]
    exact n.cq
  · simp only [mem_compl,not_not]
    exact n.bp

theorem first_support {i : β} (h : 0 < m.first Z (A ∪ B) i) :
    m.E i ⊆ Wᶜ ∧ m.first Z (A ∪ B) i ≤ m.u i D + m.μ (J ∩ m.E i) := by
  obtain ⟨cr,k⟩ := m.first_active h
  have sub : m.E i ∩ (Z ∩ W) ⊆ (m.E i ∩ Z ∩ (A ∪ B)) ∪ J := by
    intro x hx
    obtain ⟨e,zw⟩ := mem_inter.mp hx
    obtain ⟨z,w⟩ := mem_inter.mp zw
    by_cases j : x ∈ J
    · exact mem_union_right _ j
    exact mem_union_left _ (mem_inter.mpr ⟨mem_inter.mpr ⟨e,z⟩,
      mem_union_left _ (n.ra x j z w)⟩)
  have a := m.bigR n.z n.w n.diff i cr (by linarith only [m.ni sub,n.small,k])
  refine ⟨a,?_⟩
  rw [first,if_pos cr]
  apply Binary.lipschitz (m.nn _)
  apply m.ni
  intro x hx
  obtain ⟨e,d⟩ := mem_sdiff.mp hx
  by_cases j : x ∈ J
  · exact mem_union_right _ (mem_inter.mpr ⟨j,e⟩)
  have w := mem_compl.mp (a e)
  have z : x ∈ Z := Classical.byContradiction (fun nz => d (n.sd x j nz w))
  have c : x ∉ C := fun c => w (n.cq x j c).2
  have f := (n.toPart.facts x).1
  exact mem_union_left _ (mem_inter.mpr ⟨mem_inter.mpr ⟨e,z⟩,mem_union.mpr (by tauto)⟩)

theorem second_support {i : β} (h : 0 < m.first Zᶜ (A ∪ B)ᶜ i) :
    m.E i ⊆ W ∧ m.first Zᶜ (A ∪ B)ᶜ i ≤ m.u i A + m.μ (J ∩ m.E i) := by
  rw [n.toPart.opp,union_comm C D] at h ⊢
  simpa only [compl_compl] using n.turn.first_support h

theorem no_ordinary_aux {i : β} (cr : Cross (m.E i) Z)
    (h : 0 < m.u i (B ∪ C)) : m.E i ⊆ Wᶜ := by
  have sub : m.E i ∩ (Z ∩ W) ⊆ (m.E i \ (B ∪ C)) ∪ J := by
    intro x hx
    obtain ⟨e,zw⟩ := mem_inter.mp hx
    obtain ⟨z,w⟩ := mem_inter.mp zw
    by_cases j : x ∈ J
    · exact mem_union_right _ j
    have a := n.ra x j z w
    exact mem_union_left _ (mem_sdiff.mpr ⟨e,fun t =>
      (mem_union.mp t).elim (disjoint_left.mp n.ab a) (disjoint_left.mp n.ac a)⟩)
  change 0 < Binary.L (m.μ (m.E i \ (B ∪ C))) at h
  exact m.bigR n.z n.w n.diff i cr (by linarith only [m.ni sub,n.small,h,Binary.active h])

theorem no_ordinary {i : β} (cr : Cross (m.E i) Z) : m.u i (B ∪ C) = 0 := by
  refine le_antisymm (le_of_not_gt ?_) (c_nonneg _ _ _)
  intro h
  have a := n.no_ordinary_aux cr h
  have b := n.turn.no_ordinary_aux ((cross_comp _ _).mpr cr) (by rwa [union_comm])
  rw [compl_compl] at b
  exact cr.1 (fun _ hx => False.elim ((mem_compl.mp (a hx)) (b hx)))
end Near
end Data
end FP.BinF
