import BinaryBase
namespace FP.BinF
open Finset FP.Matching
open scoped Classical
variable {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β] [DecidableEq β]
namespace Data
variable (m : Data α β)

/-- The two conclusions of the graph lemma used below. -/
structure Graph : Prop where
  incidence : ∀ Y, m.Keep Y (m.ord Y) → ∀ x,
    ((active m.w m.E Y).filter fun i => x ∈ m.E i).card ≤ 4
  total : ∀ Y, m.Keep Y (m.ord Y) → ∑ i, m.u i Y ≤ 4 * 0.0405

def PicksO (Y : Finset α) := m.Keep Y (m.ord Y) ∧ m.h Y = m.O Y
def PicksZ (I Z : Finset α) := Z ∈ m.blocks ∧ m.Keep I (m.cen Z I) ∧ m.h I = m.C Z I
def PicksC (I : Finset α) := ∃ Z, m.PicksZ I Z

omit [DecidableEq β] in
theorem keep_comp {I : Finset α} {r : Entry} (k : m.Keep I r) : m.Keep Iᶜ r := by
  unfold Keep
  rwa [m.entries_symm]

omit [DecidableEq β] in
theorem picks_comp {I : Finset α} (h : m.PicksC I) : m.PicksC Iᶜ := by
  obtain ⟨Z,z,k,o⟩ := h
  refine ⟨Zᶜ,m.comp Z z,?_,?_⟩
  · rw [m.cen_symm]
    exact m.keep_comp k
  · rw [m.symm,o]
    exact (congrArg Prod.snd (m.cen_symm Z I)).symm

omit [DecidableEq β] in
theorem choose (I : Finset α) : m.PicksO I ∨ m.PicksO Iᶜ ∨ m.PicksC I := by
  let t := (m.best I).choose
  have h : m.h I = t.2 := rfl
  have p : t ∈ m.retained I := (m.best I).choose_spec.1
  obtain ⟨a,k⟩ := mem_filter.mp p
  simp only [entries, mem_insert, mem_image] at a
  rcases a with a|a|⟨Z,z,a⟩
  · rw [a] at k h; exact Or.inl ⟨k,h⟩
  · rw [a] at k h; exact Or.inr (Or.inl ⟨m.keep_comp k, (m.symm I).trans h⟩)
  · rw [← a] at k h; exact Or.inr (Or.inr ⟨Z,z,k,h⟩)

omit [DecidableEq β] in
theorem close {I Z : Finset α} (z : Z ∈ m.blocks) (k : m.Keep I (m.cen Z I)) :
    m.μ (Z \ I) ≤ 0.598 ∧ m.μ (I \ Z) ≤ 0.598 := by
  have a : 1 + m.μ (delta I Z) ≤ m.μ I + 0.196 := k _ (m.mem_ord I)
  have b : 1 + m.μ (delta I Z) ≤ m.μ Iᶜ + 0.196 := k _ (m.mem_other I)
  rw [m.compl] at b
  have e := split m.w Z I
  rw [inter_comm Z I] at e
  unfold μ at *
  constructor <;> linarith only [a,b,e,m.half Z z,split m.w I Z,delta_size m.w I Z]

def first (Z I : Finset α) (i : β) : ℚ :=
  if Cross (m.E i) Z then Binary.L (m.μ (m.E i ∩ Z ∩ I)) else 0

omit [DecidableEq β] [Fintype β] in
theorem first_bound (Z I : Finset α) (i : β) :
    0 ≤ m.first Z I i ∧ m.first Z I i ≤ 0.0405 := by
  unfold first
  split
  · exact ⟨Binary.nonneg _,max_le (by norm_num) (by linarith [m.nn (m.E i ∩ Z ∩ I)])⟩
  · norm_num

omit [DecidableEq β] [Fintype β] in
theorem first_active {Z I : Finset α} {i : β} (h : 0 < m.first Z I i) :
    Cross (m.E i) Z ∧ m.μ (m.E i ∩ Z ∩ I) < 0.0405 := by
  unfold first at h
  split at h
  · exact ⟨by assumption,by linarith [Binary.active h]⟩
  · exact False.elim (lt_irrefl _ h)

omit [DecidableEq β] in
theorem unique {Z I : Finset α} (z : Z ∈ m.blocks) (k : m.Keep I (m.cen Z I))
    {i j : β} (a : 0 < m.first Z I i) (b : 0 < m.first Z I j) : i = j := by
  by_contra ne
  obtain ⟨p,hp⟩ := m.first_active a
  obtain ⟨q,hq⟩ := m.first_active b
  apply Binary.active_unique _ _ _ _ hp hq (m.upper i j Z z ne p q) (m.close z k).1
  let X := m.E i ∩ Z
  let Y := m.E j ∩ Z
  have sub : X ∪ Y ⊆ ((X ∩ I) ∪ (Y ∩ I)) ∪ (Z \ I) := by
    intro x; simp only [X,Y,mem_union,mem_inter,mem_sdiff]; tauto
  have co := cover m.pos.le sub
  have du := cover (X := (X ∩ I) ∪ (Y ∩ I)) (Y := X ∩ I) (Z := Y ∩ I)
      m.pos.le (Subset.refl _)
  have eq : m.μ (X ∪ Y) + m.μ (X ∩ Y) = m.μ X + m.μ Y := sum_union_inter
  have e : X ∩ Y = m.E i ∩ m.E j ∩ Z := by ext x; simp [X,Y]
  rw [e] at eq
  have h : 0.486 ≤ m.μ X := m.cross i Z z p
  have h' : 0.486 ≤ m.μ Y := m.cross j Z z q
  change _ ≤ m.μ (X ∩ I) + m.μ (Y ∩ I) + m.μ _ + m.μ _
  unfold μ at *
  linarith only [eq,co,du,h,h']

omit [DecidableEq β] in
theorem keep_flip {I Z : Finset α} (k : m.Keep I (m.cen Z I)) :
    m.Keep Iᶜ (m.cen Zᶜ Iᶜ) := by rw [m.cen_symm]; exact m.keep_comp k

omit [Fintype β] [DecidableEq β] in
theorem second (Z I : Finset α) (i : β) :
    m.first Zᶜ Iᶜ i = if Cross (m.E i) Z then m.u i (Z ∪ I) else 0 := by
  have e : m.E i ∩ Zᶜ ∩ Iᶜ = m.E i \ (Z ∪ I) := by ext x; simp
  simp only [first, cross_comp,e]
  rfl

omit [Fintype β] [DecidableEq β] in
theorem clauses (Z I : Finset α) (i : β) :
    m.v i Z I = max (m.first Z I i) (m.first Zᶜ Iᶜ i) := by
  rw [m.second]
  unfold v center first
  split
  · rfl
  · simp

omit [DecidableEq β] in
theorem unique_second {Z I : Finset α} (z : Z ∈ m.blocks) (k : m.Keep I (m.cen Z I))
    (i j : β) (a : Cross (m.E i) Z ∧ 0 < m.u i (Z ∪ I))
    (b : Cross (m.E j) Z ∧ 0 < m.u j (Z ∪ I)) : i = j := by
  apply m.unique (m.comp Z z) (m.keep_flip k)
  · rw [m.second, if_pos a.1]; exact a.2
  · rw [m.second, if_pos b.1]; exact b.2

omit [DecidableEq β] in
theorem first_sum {Z I : Finset α} (z : Z ∈ m.blocks) (k : m.Keep I (m.cen Z I)) :
    ∑ i, m.first Z I i ≤ 0.0405 := by
  by_cases h : ∃ i, 0 < m.first Z I i
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · exact (m.first_bound Z I i).2
    intro j _ ne
    exact le_antisymm (le_of_not_gt (fun p => ne (m.unique z k p hi))) (m.first_bound Z I j).1
  · push Not at h
    exact le_trans (sum_nonpos (fun i _ => h i)) (by norm_num)

omit [DecidableEq β] in
theorem center_sum {Z I : Finset α} (z : Z ∈ m.blocks) (k : m.Keep I (m.cen Z I)) :
    ∑ i, m.v i Z I ≤ 2 * 0.0405 := by
  have a := m.first_sum z k
  have b := m.first_sum (m.comp Z z) (m.keep_flip k)
  rw [two_mul]
  refine le_trans ?_ (add_le_add a b)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [m.clauses]
  exact max_le (le_add_of_nonneg_right (m.first_bound _ _ _).1)
    (le_add_of_nonneg_left (m.first_bound _ _ _).1)

omit [DecidableEq β] in
theorem o_lower (g : m.Graph) {I : Finset α} (a : m.PicksO I) :
    m.μ I - 0.0648 ≤ m.h I := by
  rw [a.2]
  unfold O ordValue μ
  have h := g.total I a.1
  unfold u at h
  linarith only [h]

omit [DecidableEq β] in
theorem z_lower {I Z : Finset α} (a : m.PicksZ I Z) :
    1 + m.μ (delta I Z) - 0.0381 ≤ m.h I := by
  rw [a.2.2]
  unfold C cenValue μ
  have h := m.center_sum a.1 a.2.1
  unfold v at h
  linarith only [h]

omit [DecidableEq β] in
theorem h_le (I : Finset α) : m.h I ≤ m.μ I := m.cost_bound (m.mem_ord I)

end Data
end FP.BinF
