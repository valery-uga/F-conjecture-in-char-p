import BinaryNear

namespace FP.BinF.Data
open Finset FP.Matching
open scoped Classical
variable {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β]
variable {A B C D Z W J : Finset α} {m : Data α β}

noncomputable def payment (m : Data α β) (J : Finset α) (P : β → Prop) (i : β) : ℚ :=
  if P i then m.μ (J ∩ m.E i) else 0

omit [Fintype β] in
theorem pay_nonneg (m : Data α β) (J : Finset α) (P : β → Prop) (i : β) :
    0 ≤ m.payment J P i := by
  unfold payment
  split
  · exact m.nn _
  · exact le_rfl

/-- Each label of J can pay once for each of the three disjoint families. -/
theorem pay_sum (m : Data α β) (J : Finset α) (P : β → Prop)
    (sep : ∀ i j, P i → P j → ∀ x, x ∈ m.E i → x ∈ m.E j → i = j) :
    ∑ i, m.payment J P i ≤ m.μ J := by
  let I := univ.filter P
  unfold payment μ
  rw [← sum_filter,charge]
  apply sum_le_sum
  intro x _
  by_cases a : ∃ i ∈ I, x ∈ m.E i
  · obtain ⟨i,hi,xi⟩ := a
    unfold load
    rw [sum_eq_single_of_mem i hi,if_pos xi]
    intro j hj ne
    exact if_neg (fun xj => ne (sep j i (mem_filter.mp hj).2 (mem_filter.mp hi).2 x xj xi))
  · refine le_trans (le_of_eq (sum_eq_zero ?_)) m.pos.le
    intro i hi
    exact if_neg (fun xi => a ⟨i,hi,xi⟩)

def inner (m : Data α β) (Z W : Finset α) (i : β) :=
  ¬ Cross (m.E i) Z ∧ ¬ Cross (m.E i) W

def paid (m : Data α β) (Z I : Finset α) (i : β) := 0 < m.v i Z I

def award (m : Data α β) (Z W : Finset α) (i : β) : ℚ :=
  if m.E i ⊆ Z ∩ W then 0.0405 else 0

theorem award_sum (m : Data α β) (z : Z ∈ m.blocks) (w : W ∈ m.blocks) (d : Different Z W) :
    0.0405 ≤ ∑ i, m.award Z W i := by
  obtain ⟨i,e⟩ := m.full Z z W w d
  have h : m.award Z W i = 0.0405 := if_pos (by rw [e])
  rw [← h]
  apply single_le_sum _ (mem_univ i)
  intro j _
  unfold award
  split <;> norm_num

omit [Fintype β] in
theorem nonempty (m : Data α β) (i : β) : (m.E i).Nonempty := by
  by_contra h
  have k := (m.size i).1
  rw [not_nonempty_iff_eq_empty.mp h] at k
  norm_num [mass] at k

omit [Fintype β] in
theorem either_side {E : Finset α} (h : ¬ Cross E Z) : E ⊆ Z ∨ E ⊆ Zᶜ := by
  by_cases a : E ⊆ Z
  · exact Or.inl a
  have t : Disjoint E Z := Classical.byContradiction (fun b => h ⟨a,b⟩)
  exact Or.inr (fun _ x => mem_compl.mpr (disjoint_left.mp t x))

omit [Fintype β] in
theorem contained_eq (m : Data α β) {i j : β} (h : m.E i ⊆ m.E j) : i = j := by
  by_contra ne
  have u := m.sep i j ne
  rw [inter_eq_left.mpr h] at u
  linarith only [u,(m.size i).1]

namespace Near
variable (n : m.Near A B C D Z W J)
include n
omit [Fintype β]

theorem inner_exists {i : β} (h : m.inner Z W i) :
    ∃ X ∈ m.blocks, ∃ Y ∈ m.blocks, Different X Y ∧ m.E i = X ∩ Y ∧
      (X = Z ∨ X = Zᶜ) ∧ (Y = W ∨ Y = Wᶜ) := by
  obtain ⟨X,x,hx,sx⟩ : ∃ X ∈ m.blocks, m.E i ⊆ X ∧ (X = Z ∨ X = Zᶜ) := by
    rcases either_side h.1 with g|g
    · exact ⟨Z,n.z,g,.inl rfl⟩
    · exact ⟨Zᶜ,m.comp _ n.z,g,.inr rfl⟩
  obtain ⟨Y,y,hy,sy⟩ : ∃ Y ∈ m.blocks, m.E i ⊆ Y ∧ (Y = W ∨ Y = Wᶜ) := by
    rcases either_side h.2 with g|g
    · exact ⟨W,n.w,g,.inl rfl⟩
    · exact ⟨Wᶜ,m.comp _ n.w,g,.inr rfl⟩
  have f : Different X Y := by
    rcases sx with rfl|rfl <;> rcases sy with rfl|rfl
    · exact n.diff
    · exact ⟨fun e => n.diff.2 (by rw [e,compl_compl]),fun e => n.diff.1 (compl_injective e)⟩
    · exact ⟨n.diff.2,by rw [compl_compl]; exact n.diff.1⟩
    · exact n.turn.diff
  obtain ⟨j,ej⟩ := m.full X x Y y f
  have eq : i = j := m.contained_eq (by rw [ej]; exact subset_inter hx hy)
  exact ⟨X,x,Y,y,f,eq.symm ▸ ej,sx,sy⟩

theorem unique_inner (i j : β) (a : m.inner Z W i) (b : m.inner Z W j)
    (x : α) (xi : x ∈ m.E i) (xj : x ∈ m.E j) : i = j := by
  obtain ⟨X,_,Y,_,_,e,r,s⟩ := n.inner_exists a
  rw [e] at xi
  have t {Q U : Finset α} (h : Q = U ∨ Q = Uᶜ) (xq : x ∈ Q)
      (v : ¬ Cross (m.E j) U) : m.E j ⊆ Q := by
    have l : ¬ Cross (m.E j) Q := by
      rcases h with h|h
      · rwa [h]
      · rwa [h,cross_comp]
    rcases either_side l with g|g
    · exact g
    · exact False.elim ((mem_compl.mp (g xj)) xq)
  exact (m.contained_eq (by
    rw [e]
    exact subset_inter (t r (mem_inter.mp xi).1 b.1) (t s (mem_inter.mp xi).2 b.2))).symm

variable [Fintype β]
theorem unique_paid (k : m.Keep (A ∪ B) (m.cen Z (A ∪ B))) (i j : β)
    (a : m.paid Z (A ∪ B) i) (b : m.paid Z (A ∪ B) j)
    (x : α) (xi : x ∈ m.E i) (xj : x ∈ m.E j) : i = j := by
  unfold paid at a b
  rw [m.clauses,lt_max_iff] at a b
  rcases a with a|a <;> rcases b with b|b
  · exact m.unique n.z k a b
  · exact False.elim ((mem_compl.mp ((n.first_support a).1 xi)) ((n.second_support b).1 xj))
  · exact False.elim ((mem_compl.mp ((n.first_support b).1 xj)) ((n.second_support a).1 xi))
  · exact m.unique (m.comp Z n.z) (m.keep_flip k) a b

end Near
end FP.BinF.Data
