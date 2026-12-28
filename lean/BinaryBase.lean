import Binary
import Matching
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Tauto

/-! §A. The retained minimum, the structural intersection bounds, and
the two clauses of a center correction. All masses are rational. -/
namespace FP.BinF
open Finset FP.Matching
open scoped Classical

variable {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β] [DecidableEq β]

/-- A direction consists of a complementary pair of blocks. -/
def Different (Z W : Finset α) := Z ≠ W ∧ Zᶜ ≠ W

/-- Normalized incidences of §§A.1–A.3. E enumerates the intersections
of two nonparallel blocks. The numerical inputs are exactly the bounds on
the indicated nonempty intersections of two through five blocks. -/
structure Data (α β : Type*) [DecidableEq α] [Fintype α] where
  w : ℚ
  pos : 0 < w
  total : mass w (univ : Finset α) = 4
  blocks : Finset (Finset α)
  comp : ∀ Z ∈ blocks, Zᶜ ∈ blocks
  half : ∀ Z ∈ blocks, mass w Z = 2
  swap : α ≃ α
  flip : ∀ Z ∈ blocks, ∀ x, swap x ∈ Z ↔ x ∉ Z
  E : β → Finset α
  full : ∀ Z ∈ blocks, ∀ W ∈ blocks, Different Z W → ∃ i, E i = Z ∩ W
  size : ∀ i, 0.9895 ≤ mass w (E i) ∧ mass w (E i) ≤ 1.0105
  sep : ∀ i j, i ≠ j → mass w (E i ∩ E j) ≤ 0.514
  cross : ∀ i Z, Z ∈ blocks → Cross (E i) Z → 0.486 ≤ mass w (E i ∩ Z)
  four : ∀ i j, (E i ∩ E j).Nonempty → 0.234 ≤ mass w (E i ∩ E j)
  upper : ∀ i j Z, Z ∈ blocks → i ≠ j → Cross (E i) Z → Cross (E j) Z →
    mass w (E i ∩ E j ∩ Z) ≤ 0.266
  compatible : ∀ i Z W, Z ∈ blocks → W ∈ blocks → Different Z W →
    Cross (E i) Z → Cross (E i) W → 0.234 ≤ mass w (E i ∩ (Z ∩ W))
  five : ∀ i j Z, Z ∈ blocks → ((E i ∩ E j) \ Z).Nonempty →
    0.105 ≤ mass w ((E i ∩ E j) \ Z)

omit [Fintype α] in
theorem split (w : ℚ) (X Y : Finset α) :
    mass w (X \ Y) + mass w (X ∩ Y) = mass w X := by
  have d : Disjoint (X \ Y) (X ∩ Y) := by
    apply disjoint_left.mpr; intro i; simp only [mem_sdiff, mem_inter]; tauto
  rw [← mass_union w d]
  congr 1
  ext i; simp only [mem_sdiff, mem_union, mem_inter]; tauto

omit [Fintype α] in
theorem delta_size (w : ℚ) (X Y : Finset α) :
    mass w (delta X Y) = mass w X + mass w Y - 2 * mass w (X ∩ Y) := by
  have d : Disjoint (X \ Y) (Y \ X) := by
    apply disjoint_left.mpr; intro i; simp only [mem_sdiff]; tauto
  rw [delta, mass_union w d]
  have t := split w Y X
  rw [inter_comm Y X] at t
  linarith [split w X Y]

theorem cross_comp (E Z : Finset α) : Cross E Zᶜ ↔ Cross E Z := by
  have a : E ⊆ Zᶜ ↔ Disjoint E Z := by simp [subset_iff, disjoint_left]
  have b : Disjoint E Zᶜ ↔ E ⊆ Z := by simp [subset_iff, disjoint_left]
  unfold Cross
  rw [a,b,and_comm]

theorem center_symm (w : ℚ) (E Z I : Finset α) : center w E Zᶜ Iᶜ = center w E Z I := by
  have a : E ∩ Zᶜ ∩ Iᶜ = E \ (Z ∪ I) := by ext i; simp
  have b : E \ (Zᶜ ∪ Iᶜ) = E ∩ Z ∩ I := by ext i; simp
  simp only [center, correction, Matching.ramp, cross_comp, a, b, max_comm]

theorem delta_symm (X Y : Finset α) : delta Xᶜ Yᶜ = delta X Y := by
  ext i; simp [delta]; tauto

namespace Data
variable (m : Data α β)

abbrev μ (X : Finset α) := mass m.w X
abbrev u (i : β) (Y : Finset α) := correction m.w (m.E i) Y
abbrev v (i : β) (Z I : Finset α) := center m.w (m.E i) Z I
abbrev O (Y : Finset α) := ordValue m.w m.E Y
abbrev C (Z I : Finset α) := cenValue m.w m.E Z I

omit [Fintype β] [DecidableEq β] in
theorem nn (Y : Finset α) : 0 ≤ m.μ Y := mass_nonneg m.pos.le Y

omit [Fintype β] [DecidableEq β] in
theorem compl (Y : Finset α) : m.μ Yᶜ = 4 - m.μ Y := by
  have t := split m.w univ Y
  rw [univ_inter,m.total] at t
  change mass m.w (univ \ Y) = _
  unfold μ
  linarith

omit [Fintype β] [DecidableEq β] in
theorem outside (i : β) (Z : Finset α) (z : Z ∈ m.blocks) (cr : Cross (m.E i) Z) :
    0.486 ≤ m.μ (m.E i \ Z) := by
  have t := m.cross i Zᶜ (m.comp Z z) ((cross_comp _ _).mpr cr)
  rwa [show m.E i ∩ Zᶜ = m.E i \ Z by ext x; simp] at t

/-- An entry is represented by its cost and its corrected value. -/
abbrev Entry := ℚ × ℚ
abbrev ord (Y : Finset α) : Entry := (m.μ Y, m.O Y)
abbrev cen (Z I : Finset α) : Entry := (1 + m.μ (delta I Z), m.C Z I)

omit [DecidableEq β] in
theorem cen_symm (Z I : Finset α) : m.cen Zᶜ Iᶜ = m.cen Z I := by
  simp only [cen, C, cenValue, delta_symm, center_symm]

def entries (I : Finset α) : Finset Entry :=
  insert (m.ord I) (insert (m.ord Iᶜ) (m.blocks.image fun Z => m.cen Z I))

def Keep (I : Finset α) (t : Entry) := ∀ r ∈ m.entries I, t.1 ≤ r.1 + 0.196

noncomputable def retained (I : Finset α) := (m.entries I).filter (m.Keep I)

omit [DecidableEq β] in
theorem mem_ord (I : Finset α) : m.ord I ∈ m.entries I := mem_insert_self _ _

omit [DecidableEq β] in
theorem mem_other (I : Finset α) : m.ord Iᶜ ∈ m.entries I :=
  mem_insert_of_mem (mem_insert_self _ _)

omit [DecidableEq β] in
theorem mem_cen {Z : Finset α} (z : Z ∈ m.blocks) (I : Finset α) :
    m.cen Z I ∈ m.entries I :=
  mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ z))

omit [DecidableEq β] in
theorem entries_symm (I : Finset α) : m.entries Iᶜ = m.entries I := by
  have sub (X : Finset α) : m.entries X ⊆ m.entries Xᶜ := by
    intro r hr
    simp only [entries, mem_insert, mem_image] at hr
    rcases hr with h|h|⟨Z,z,h⟩
    · subst r
      simpa using m.mem_other Xᶜ
    · subst r; exact m.mem_ord _
    · subst r
      rw [← m.cen_symm Z X]
      exact m.mem_cen (m.comp Z z) Xᶜ
  exact Subset.antisymm (by simpa using sub Iᶜ) (sub I)

omit [DecidableEq β] in
theorem cheap (I : Finset α) : ∃ t ∈ m.retained I, ∀ r ∈ m.entries I, t.1 ≤ r.1 := by
  obtain ⟨t,ht,lt⟩ := exists_min_image (m.entries I) Prod.fst ⟨_,m.mem_ord I⟩
  exact ⟨t, mem_filter.mpr ⟨ht, fun r hr => by linarith [lt r hr]⟩, lt⟩

omit [DecidableEq β] in
theorem best (I : Finset α) : ∃ t ∈ m.retained I, ∀ r ∈ m.retained I, t.2 ≤ r.2 :=
  exists_min_image (m.retained I) Prod.snd ⟨_, (m.cheap I).choose_spec.1⟩

noncomputable def h (I : Finset α) := (m.best I).choose.2

omit [DecidableEq β] in
theorem bound {I : Finset α} {t : Entry} (a : t ∈ m.entries I) (b : m.Keep I t) :
    m.h I ≤ t.2 := (m.best I).choose_spec.2 t (mem_filter.mpr ⟨a,b⟩)

omit [DecidableEq β] in
theorem symm (I : Finset α) : m.h Iᶜ = m.h I := by
  have le (Y : Finset α) : m.h Yᶜ ≤ m.h Y := by
    apply (m.best Yᶜ).choose_spec.2
    have ht := (m.best Y).choose_spec.1
    simpa only [retained, mem_filter, Keep, m.entries_symm] using ht
  exact le_antisymm (le I) (by simpa using le Iᶜ)

omit [DecidableEq β] in
theorem ord_upper (Y : Finset α) : m.O Y ≤ m.μ Y := by
  unfold O ordValue μ
  exact sub_le_self _ (mul_nonneg (by norm_num) (sum_nonneg (fun i _ => c_nonneg _ _ _)))

omit [DecidableEq β] in
theorem cen_upper (Z I : Finset α) : m.C Z I ≤ 1 + m.μ (delta I Z) := by
  unfold C cenValue μ
  apply sub_le_self
  apply add_nonneg (by norm_num)
  apply mul_nonneg (by norm_num)
  apply sum_nonneg
  intro i _
  unfold center
  split
  · exact le_trans (Binary.nonneg _) (le_max_left _ _)
  · exact le_rfl

omit [DecidableEq β] in
theorem cost_bound {I : Finset α} {r : Entry} (a : r ∈ m.entries I) : m.h I ≤ r.1 := by
  obtain ⟨t,ht,hc⟩ := m.cheap I
  have h := (m.best I).choose_spec.2 t ht
  refine le_trans h (le_trans ?_ (hc r a))
  have p := (mem_filter.mp ht).1
  simp only [entries, mem_insert, mem_image] at p
  rcases p with p|p|⟨Z,_,p⟩
  · subst t; exact m.ord_upper _
  · subst t; exact m.ord_upper _
  · subst t; exact m.cen_upper _ _

omit [DecidableEq β] in
theorem keep_of_close {I : Finset α} {r : Entry} (a : r.1 ≤ m.h I + 0.196) :
    m.Keep I r := fun t ht => by linarith [m.cost_bound ht]

end Data
end FP.BinF
