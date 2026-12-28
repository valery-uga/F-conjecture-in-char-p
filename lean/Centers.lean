import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Tauto

/-!
The finite center criteria of fp.tex, §§4.3 and 6.2. A move can change a
whole subset at once. We obtain the radius cutoff in §4.3 by using radii
as the family indices in the weighted criterion of §6.2.
-/

namespace FP.Centers
open scoped Classical

variable {α β : Type*}

/-- Symmetric difference of two sides. -/
def diff (x y : Set α) : Set α := (x \ y) ∪ (y \ x)

theorem diff_comm (x y : Set α) : diff x y = diff y x := Set.union_comm _ _

/-- Sum over the four flags, writing the fourth as the complement of its side. -/
def flags (h : Set α → ℤ) (x y : Set α) :=
  h (x ∩ y) + h (x \ y) + h (y \ x) + h (x ∪ y)

def Bad (h : Set α → ℤ) (x y : Set α) : Prop :=
  h x + h y + h (diff x y) < flags h x y

def Proper (x : Set α) : Prop := x ≠ ∅ ∧ x ≠ Set.univ

variable [Fintype α]

noncomputable def weight (w : α → ℤ) (x : Set α) : ℤ :=
  ∑ i, if i ∈ x then w i else 0

noncomputable def d (w : α → ℤ) (x y : Set α) := weight w (diff x y)

theorem d_refl (w : α → ℤ) (x : Set α) : d w x x = 0 := by
  simp [d, weight, diff]

theorem d_comm (w : α → ℤ) (x y : Set α) : d w x y = d w y x := by
  simp only [d, diff_comm x y]

theorem d_compl (w : α → ℤ) (x y : Set α) : d w xᶜ yᶜ = d w x y := by
  have e : diff xᶜ yᶜ = diff x y := by ext i; simp [diff]; tauto
  simp only [d, e]

theorem d_triangle (w : α → ℤ) (hw : ∀ i, 0 ≤ w i) (x y z : Set α) :
    d w x z ≤ d w x y + d w y z := by
  unfold d weight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have := hw i
  by_cases a : i ∈ x <;> by_cases b : i ∈ y <;> by_cases c : i ∈ z <;>
    simp [diff, a, b, c] <;> omega

theorem d_between (w : α → ℤ) {x y z : Set α}
    (l : x ∩ z ⊆ y) (u : y ⊆ x ∪ z) :
    d w x z = d w x y + d w y z := by
  unfold d weight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hl : i ∈ x ∧ i ∈ z → i ∈ y := fun v => l v
  have hu : i ∈ y → i ∈ x ∨ i ∈ z := fun v => u v
  by_cases a : i ∈ x <;> by_cases b : i ∈ y <;> by_cases c : i ∈ z <;>
    simp [diff, a, b, c] at hl hu ⊢

theorem sorting (w : α → ℤ) (hw : ∀ i, 0 ≤ w i) (x y X Y : Set α) :
    d w (x ∩ y) (X ∩ Y) + d w (x ∪ y) (X ∪ Y) ≤ d w x X + d w y Y := by
  unfold d weight
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have := hw i
  by_cases a : i ∈ x <;> by_cases b : i ∈ y <;>
    by_cases c : i ∈ X <;> by_cases e : i ∈ Y <;>
    simp [diff, a, b, c, e] <;> omega

/-- A center is specified by an index in β. The last two fields express
exactly the definition h(x) = minᵢ (rᵢ + w(x △ Sᵢ)). -/
structure Cost (α β : Type*) [Fintype α] where
  w : α → ℤ
  S : β → Set α
  r : β → ℤ
  h : Set α → ℤ
  nonneg : ∀ i, 0 ≤ w i
  radii : ∀ i, 0 ≤ r i
  empty : ∃ i, S i = ∅ ∧ r i = 0
  complement : ∀ i, ∃ j, S j = (S i)ᶜ ∧ r j = r i
  bound : ∀ x i, h x ≤ r i + d w x (S i)
  attain : ∀ x, ∃ i, h x = r i + d w x (S i)

namespace Cost

variable (c : Cost α β)

theorem lip (x y : Set α) : c.h x ≤ c.h y + d c.w x y := by
  obtain ⟨i, hi⟩ := c.attain y
  have := c.bound x i
  have := d_triangle c.w c.nonneg x y (c.S i)
  omega

theorem symm (x : Set α) : c.h xᶜ = c.h x := by
  have le (y : Set α) : c.h yᶜ ≤ c.h y := by
    obtain ⟨i, hi⟩ := c.attain y
    obtain ⟨j, hj, hj'⟩ := c.complement i
    have := c.bound yᶜ j
    rwa [hj, hj', d_compl, ← hi] at this
  exact le_antisymm (le x) (by simpa using le xᶜ)

theorem cap (x : Set α) : c.h x ≤ weight c.w x := by
  obtain ⟨i, hi, hi'⟩ := c.empty
  simpa [hi, hi', d, diff] using c.bound x i

theorem exact_min (x : Set α) (i : β) (h : c.h x = c.r i + d c.w x (c.S i)) :
    c.h (c.S i) = c.r i := by
  have he := c.bound (c.S i) i
  rw [d_refl] at he
  have := c.lip x (c.S i)
  omega

/-- The pair test (two:sub) or (five:two). -/
def PairTest : Prop := ∀ i j,
    c.h (c.S i ∩ c.S j) + c.h (c.S i ∪ c.S j) ≤ c.r i + c.r j

theorem submodular (p : c.PairTest) (x y : Set α) :
    c.h (x ∩ y) + c.h (x ∪ y) ≤ c.h x + c.h y := by
  obtain ⟨i, hi⟩ := c.attain x
  obtain ⟨j, hj⟩ := c.attain y
  have := sorting c.w c.nonneg x y (c.S i) (c.S j)
  have := p i j
  have := c.lip (x ∩ y) (c.S i ∩ c.S j)
  have := c.lip (x ∪ y) (c.S i ∪ c.S j)
  omega

theorem swap {x y : Set α} (v : Bad c.h x y) : Bad c.h y x := by
  unfold Bad flags at *
  rw [diff_comm y x, Set.inter_comm y x, Set.union_comm y x]
  omega

theorem flip {x y : Set α} (v : Bad c.h x y) : Bad c.h xᶜ y := by
  have e : diff xᶜ y = (diff x y)ᶜ := by ext i; simp [diff]; tauto
  have a : xᶜ ∩ y = y \ x := by ext i; simp; tauto
  have b : xᶜ \ y = (x ∪ y)ᶜ := by ext i; simp
  have f : y \ xᶜ = x ∩ y := by ext i; simp; tauto
  have g : xᶜ ∪ y = (x \ y)ᶜ := by ext i; simp; tauto
  unfold Bad flags at *
  rw [e, a, b, f, g, c.symm, c.symm, c.symm, c.symm]
  omega

theorem third {x y : Set α} (v : Bad c.h x y) : Bad c.h x (diff x y) := by
  have e : diff x (diff x y) = y := by ext i; simp [diff]; tauto
  have a : x ∩ diff x y = x \ y := by ext i; simp [diff]; tauto
  have b : x \ diff x y = x ∩ y := by ext i; simp [diff]; tauto
  have f : diff x y \ x = y \ x := by ext i; simp [diff]; tauto
  have g : x ∪ diff x y = x ∪ y := by ext i; simp [diff]; tauto
  unfold Bad flags at *
  rw [e, a, b, f, g]
  omega

theorem proper {x y : Set α} (v : Bad c.h x y) : Proper x := by
  have ne {z : Set α} (u : Bad c.h z y) : z ≠ ∅ := by
    rintro rfl
    have hc := c.cap ∅
    simp [weight] at hc
    simp [Bad, diff, flags] at u
    omega
  refine ⟨ne v, ?_⟩
  intro e
  exact ne (c.flip v) (by simp [e])

/-- A move from x to z along which h falls by the distance also has
this property on each subinterval. -/
theorem split_drop {x y z : Set α} (l : x ∩ z ⊆ y) (u : y ⊆ x ∪ z)
    (drop : c.h z + d c.w x z ≤ c.h x) :
    c.h y + d c.w x y ≤ c.h x ∧ c.h z + d c.w y z ≤ c.h y := by
  rw [d_between c.w l u] at drop
  have := c.lip x y
  have := c.lip y z
  omega

/-- Move a subset of flag A to flag C. -/
theorem move_in (p : c.PairTest) {x y z : Set α}
    (v : Bad c.h x y) (sub : z ⊆ x) (inside : x \ z ⊆ y)
    (drop : c.h z + d c.w x z ≤ c.h x) : Bad c.h z y := by
  have facts (i : α) : (i ∈ z → i ∈ x) ∧ (i ∈ x ∧ i ∉ z → i ∈ y) :=
    ⟨fun t => sub t, fun t => inside t⟩
  have a : diff (x ∩ y) (z ∩ y) = diff x z := by
    ext i; have := facts i; simp [diff]; tauto
  have b : z \ y = x \ y := by
    ext i; have := facts i; simp; tauto
  have e : z ∪ y = x ∪ y := by
    ext i; have := facts i; simp; tauto
  have f : (y \ z) ∩ diff x y = y \ x := by
    ext i; have := facts i; simp [diff]; tauto
  have g : (y \ z) ∪ diff x y = diff z y := by
    ext i; have := facts i; simp [diff]; tauto
  have hs := c.submodular p (y \ z) (diff x y)
  rw [f, g] at hs
  have hl := c.lip (x ∩ y) (z ∩ y)
  unfold d at hl drop
  rw [a] at hl
  unfold Bad flags at v ⊢
  rw [b, e]
  omega

/-- First remove labels belonging to y, then the others. -/
theorem move_down (p : c.PairTest) {x y z : Set α}
    (v : Bad c.h x y) (sub : z ⊆ x)
    (drop : c.h z + d c.w x z ≤ c.h x) : Bad c.h z y := by
  let t := (x \ y) ∪ z
  have st : t ⊆ x := Set.union_subset Set.sdiff_subset sub
  have zt : z ⊆ t := Set.subset_union_right
  have a : x \ t ⊆ y := by intro i; simp [t]; tauto
  have b : t \ z ⊆ yᶜ := by intro i; simp [t]; tauto
  obtain ⟨l, r⟩ := c.split_drop (Set.inter_subset_right.trans zt)
    (st.trans Set.subset_union_left) drop
  have v' := c.move_in p v st a l
  have v'' := c.move_in p (c.swap (c.flip (c.swap v'))) zt b r
  simpa using c.swap (c.flip (c.swap v''))

/-- A violation survives moving one side to any minimizing center. -/
theorem move (p : c.PairTest) {x y z : Set α}
    (v : Bad c.h x y) (drop : c.h z + d c.w x z ≤ c.h x) :
    Bad c.h z y := by
  obtain ⟨l, r⟩ := c.split_drop (Set.Subset.refl (x ∩ z))
    (Set.inter_subset_left.trans Set.subset_union_left) drop
  have v' := c.move_down p v Set.inter_subset_left l
  have s : zᶜ ⊆ (x ∩ z)ᶜ := Set.compl_subset_compl.mpr Set.inter_subset_right
  have r' : c.h zᶜ + d c.w (x ∩ z)ᶜ zᶜ ≤ c.h (x ∩ z)ᶜ := by
    rwa [c.symm, c.symm, d_compl]
  simpa using c.flip (c.move_down p (c.flip v') s r')

/-- Test (five:three). Ties are allowed, and the order of the family
indices is otherwise arbitrary. -/
def TripleTest (idx : β → ℕ) : Prop :=
  ∀ i j k, Proper (c.S i) → Proper (c.S j) → Proper (c.S k) →
    idx i ≤ idx j → idx j ≤ idx k →
    flags c.h (c.S i) (c.S j) ≤
      c.r i + c.r j + c.r k + d c.w (diff (c.S i) (c.S j)) (c.S k)

/-- The output of the two reductions on the sides x=AB and y=AC. -/
def Sides : Prop :=
  ∀ x y, flags c.h x y ≤ c.h x + c.h y + c.h (diff x y)

/-- A minimizing center can be used as the first side of a new violation. -/
theorem choose (p : c.PairTest) {x y : Set α} (v : Bad c.h x y) :
    ∃ i, c.h (c.S i) = c.r i ∧ Bad c.h (c.S i) y ∧
      c.h x = c.r i + d c.w x (c.S i) := by
  obtain ⟨i, hi⟩ := c.attain x
  have e := c.exact_min x i hi
  exact ⟨i, e, c.move p v (by rw [e, hi]), hi⟩

/-- The general weighted criterion of §6.2. -/
theorem weighted (p : c.PairTest) (idx : β → ℕ) (t : c.TripleTest idx) :
    c.Sides := by
  intro x y
  by_contra! v
  obtain ⟨i, ei, vi, _⟩ := c.choose p (show Bad c.h x y from v)
  obtain ⟨j, ej, vj, _⟩ := c.choose p (c.swap vi)
  let candidates (m : ℕ) := ∃ a b, c.h (c.S a) = c.r a ∧ c.h (c.S b) = c.r b ∧
    Bad c.h (c.S a) (c.S b) ∧ idx a ≤ idx b ∧ idx a + idx b = m
  have start : ∃ m, candidates m := by
    rcases le_total (idx i) (idx j) with ij | ji
    · exact ⟨_, i, j, ei, ej, c.swap vj, ij, rfl⟩
    · exact ⟨_, j, i, ej, ei, vj, ji, rfl⟩
  obtain ⟨a, b, ea, eb, vb, ab, eq⟩ := Nat.find_spec start
  obtain ⟨k, ek, vk, ek'⟩ := c.choose p (c.swap (c.third vb))
  have low : Nat.find start ≤ idx a + idx k := by
    apply Nat.find_min' start
    rcases le_total (idx a) (idx k) with ak | ka
    · exact ⟨a, k, ea, ek, c.swap vk, ak, rfl⟩
    · exact ⟨k, a, ek, ea, vk, ka, Nat.add_comm _ _⟩
  have high := t a b k (c.proper vb) (c.proper (c.swap vb))
    (c.proper vk) ab (by omega)
  unfold Bad at vb
  omega

theorem flags_bound (x y : Set α) : flags c.h x y ≤ weight c.w Set.univ := by
  have total : weight c.w (x ∩ y) + weight c.w (x \ y) +
      weight c.w (y \ x) + weight c.w (x ∪ y)ᶜ = weight c.w Set.univ := by
    unfold weight
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases a : i ∈ x <;> by_cases b : i ∈ y <;> simp [a, b]
  have := c.cap (x ∩ y)
  have := c.cap (x \ y)
  have := c.cap (y \ x)
  have lc := c.cap (x ∪ y)ᶜ
  rw [c.symm] at lc
  unfold flags
  omega

/-- Test (two:pair), with the total label weight in place of 33. -/
def CutoffTest (m : ℤ) : Prop :=
  ∀ i j, Proper (c.S i) → Proper (c.S j) → c.r i ≤ c.r j →
    c.r i + 2 * c.r j < m →
    flags c.h (c.S i) (c.S j) ≤ c.r i + c.r j + c.h (diff (c.S i) (c.S j))

/-- §4.3 follows by ordering the centers by radius. -/
theorem cutoff (p : c.PairTest) (t : c.CutoffTest (weight c.w Set.univ)) :
    c.Sides := by
  apply c.weighted p (fun i => (c.r i).toNat)
  intro i j k pi pj _ ij jk
  have := c.radii i
  have := c.radii j
  have := c.radii k
  change (c.r i).toNat ≤ (c.r j).toNat at ij
  change (c.r j).toNat ≤ (c.r k).toNat at jk
  by_cases b : c.r i + 2 * c.r j < weight c.w Set.univ
  · have := t i j pi pj (by omega) b
    have := c.bound (diff (c.S i) (c.S j)) k
    omega
  · have := c.flags_bound (c.S i) (c.S j)
    have n : 0 ≤ d c.w (diff (c.S i) (c.S j)) (c.S k) := by
      apply Finset.sum_nonneg
      intro a _
      split
      · exact c.nonneg a
      · exact le_rfl
    omega

/-- Unit weights on 33 labels give precisely the cutoff used in §4.3. -/
theorem unit33 (size : Fintype.card α = 33) (unit : ∀ i, c.w i = 1)
    (p : c.PairTest) (t : c.CutoffTest 33) : c.Sides := by
  apply c.cutoff p
  have total : weight c.w Set.univ = 33 := by
    simp [weight, unit, Finset.sum_const, size]
  rwa [total]

/-- Nonempty proper centers suffice for the pair test. -/
theorem pair_of_proper (p : ∀ i j, Proper (c.S i) → Proper (c.S j) →
    c.h (c.S i ∩ c.S j) + c.h (c.S i ∪ c.S j) ≤ c.r i + c.r j) :
    c.PairTest := by
  intro i j
  have hi := c.bound (c.S i) i
  have hj := c.bound (c.S j) j
  rw [d_refl, add_zero] at hi
  rw [d_refl, add_zero] at hj
  by_cases a : Proper (c.S i)
  · by_cases b : Proper (c.S j)
    · exact p i j a b
    · unfold Proper at b
      push Not at b
      by_cases e : c.S j = ∅
      · simp [e] at hj ⊢
        omega
      · simp [b (Set.nonempty_iff_ne_empty.mpr e)] at hj ⊢
        omega
  · unfold Proper at a
    push Not at a
    by_cases e : c.S i = ∅
    · simp [e] at hi ⊢
      omega
    · simp [a (Set.nonempty_iff_ne_empty.mpr e)] at hi ⊢
      omega

/-- The four-flag inequality of (eq:fineq), even allowing empty flags. -/
theorem four_flags (s : c.Sides) (A B C D : Set α)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (hd : D = (A ∪ B ∪ C)ᶜ) :
    c.h A + c.h B + c.h C + c.h D ≤ c.h (A ∪ B) + c.h (A ∪ C) + c.h (B ∪ C) := by
  have aux (i : α) : (i ∈ A → i ∉ B) ∧ (i ∈ A → i ∉ C) ∧ (i ∈ B → i ∉ C) :=
    ⟨fun t => Set.disjoint_left.mp ab t, fun t => Set.disjoint_left.mp ac t,
      fun t => Set.disjoint_left.mp bc t⟩
  have a : (A ∪ B) ∩ (A ∪ C) = A := by ext i; have := aux i; simp; tauto
  have b : (A ∪ B) \ (A ∪ C) = B := by ext i; have := aux i; simp; tauto
  have f : (A ∪ C) \ (A ∪ B) = C := by ext i; have := aux i; simp; tauto
  have e : A ∪ B ∪ (A ∪ C) = A ∪ B ∪ C := by ext i; simp; tauto
  have t := s (A ∪ B) (A ∪ C)
  unfold flags diff at t
  rw [a, b, f, e] at t
  rwa [hd, c.symm]

/-- Build the height function from a finite family. -/
noncomputable def ofFamily [Fintype β] (w : α → ℤ) (S : β → Set α) (r : β → ℤ)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i)
    (he : ∃ i, S i = ∅ ∧ r i = 0)
    (hc : ∀ i, ∃ j, S j = (S i)ᶜ ∧ r j = r i) : Cost α β := by
  have ne : (Finset.univ : Finset β).Nonempty := ⟨he.choose, Finset.mem_univ _⟩
  let m (x : Set α) := Finset.exists_min_image Finset.univ
    (fun i => r i + d w x (S i)) ne
  exact ⟨w, S, r, (fun x => r (m x).choose + d w x (S (m x).choose)),
    hw, hr, he, hc, fun x i => (m x).choose_spec.2 i (Finset.mem_univ _),
    fun x => ⟨(m x).choose, rfl⟩⟩

end Cost
end FP.Centers
