import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Ring

/-!
# Characteristic seven, Theorem 7.1

The 16 finite labels have code 2i+e for the forms (-1)^e (T-iS)^3,
with i=7 denoting infinity and S^3 the form there. An index 2z+b
denotes the signed block at z with value (-1)^b.
-/
namespace FP.Seven
open Finset

abbrev Label := Fin 16
abbrev Sub := Finset Label

def coreValue (z i : ℕ) : ℕ :=
  if z = i then 0 else if z = 7 ∨ i = 7 then 1 else ((z+7-i)^3) % 7

def block (h : Label) : Sub :=
  univ.filter fun j => coreValue (h.val/2) (j.val/2) =
    if h.val % 2 = j.val % 2 then 1 else 6

def pair (i : Fin 8) : Sub := univ.filter fun j => j.val / 2 = i.val

set_option maxHeartbeats 2000000 in
theorem block_size : ∀ i, (block i).card = 7 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem meets : ∀ i j, (block i ∩ block j).card =
    if i = j then 7 else if i.val/2 = j.val/2 then 0 else 3 := by decide +kernel

theorem pair_size : ∀ i, (pair i).card = 2 := by decide +kernel

theorem block_injective : Function.Injective block := by
  intro i j hij
  by_contra hne
  have h := meets i j
  rw [if_neg hne, hij, inter_self, block_size] at h
  split at h <;> contradiction

/-- The zero pair and the two signed blocks describe all evaluations
in a direction. No two of those three fibers overlap. -/
theorem fibers : ∀ z : Fin 8, ∀ j : Label,
    let x : Label := ⟨2*z.val,by omega⟩
    let y : Label := ⟨2*z.val+1,by omega⟩
    (j ∈ pair z ↔ coreValue z.val (j.val / 2) = 0) ∧
    ((j ∈ pair z ∧ j ∉ block x ∧ j ∉ block y) ∨
     (j ∉ pair z ∧ j ∈ block x ∧ j ∉ block y) ∨
     (j ∉ pair z ∧ j ∉ block x ∧ j ∈ block y)) := by decide +kernel

def a (I : Sub) : ℕ := univ.sup fun i => (I ∩ block i).card
def b (I : Sub) : ℕ := univ.sup fun i => (I \ block i).card
def c (I : Sub) : ℕ := univ.sup fun i => univ.sup fun j =>
  if (block i ∩ block j).card = 3 then (I ∩ (block i ∪ block j)).card else 0

def coeff (m a b c : ℤ) : ℤ :=
  max 0 (max (5*m - 43) (max (3*m + 2*c - 41) (max (5*a - 28)
    (max (3*a + 2*b - 30) (max (m + 3*a + c - 32) (max (a+c-12) (b-6)))))))

def g (I : Sub) := coeff I.card (a I) (b I) (c I)

theorem bounds (I : Sub) : a I ≤ I.card ∧ b I ≤ I.card ∧ c I ≤ I.card := by
  refine ⟨?_,?_,?_⟩
  · exact Finset.sup_le (fun _ _ => card_le_card inter_subset_left)
  · exact Finset.sup_le (fun _ _ => card_le_card sdiff_subset)
  · unfold c
    refine Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_
    split
    · exact card_le_card inter_subset_left
    · omega

theorem a_bound (I : Sub) : a I ≤ 7 := by
  unfold a
  refine Finset.sup_le fun i _ => ?_
  exact (card_le_card inter_subset_right).trans_eq (block_size i)

theorem c_bound (I : Sub) : c I ≤ 11 := by
  unfold c
  refine Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_
  split
  · rename_i h
    apply (card_le_card inter_subset_right).trans
    have hu := card_union_add_card_inter (block i) (block j)
    rw [block_size, block_size,h] at hu
    omega
  · omega

theorem small (I : Sub) (hm : I.card ≤ 2) : g I = 0 := by
  obtain ⟨ha,hb,hc⟩ := bounds I
  unfold g coeff
  omega

theorem block_value (i : Label) : g (block i) = 7 := by
  have hl : 7 ≤ a (block i) := by
    have h := Finset.le_sup (f := fun j => (block i ∩ block j).card) (mem_univ i)
    simp only [inter_self, block_size] at h
    exact h
  have hm := block_size i
  obtain ⟨ha,hb,hc⟩ := bounds (block i)
  unfold g coeff
  omega

theorem full_value : g univ = 37 := by
  have hm : (univ : Sub).card = 16 := card_fin _
  have ha := a_bound univ
  have hb := (bounds univ).2.1
  have hc := c_bound univ
  unfold g coeff
  omega

theorem pair_value (i : Fin 8) : g (pair i) = 0 := small _ (pair_size i).le

/-- Each block occurs once and each pair three times. The cotangent
class of the added mark has degree 3 by the calculation in §7.2. -/
theorem pullback_degree :
    3 * g univ - (∑ i, g (block i)) - 3 * (∑ j, g (pair j)) = -1 := by
  simp [full_value,block_value,pair_value]

/-- An automorphism acts on labels by p and on the signed blocks by q. -/
structure Symmetry where
  p : Equiv.Perm Label
  q : Equiv.Perm Label
  preserves : ∀ i, (block i).image p = block (q i)

variable (σ : Symmetry)

private theorem reindex (q : Equiv.Perm Label) (f g : Label → ℕ)
    (h : ∀ i, f (q i) = g i) : univ.sup f = univ.sup g := by
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    obtain ⟨i,rfl⟩ := q.surjective j
    rw [h]
    exact Finset.le_sup (mem_univ i)
  · refine Finset.sup_le fun i _ => ?_
    rw [← h]
    exact Finset.le_sup (mem_univ _)

theorem a_image (I : Sub) : a (I.image σ.p) = a I := by
  apply reindex σ.q
  intro i
  simp only [← σ.preserves, ← image_inter _ _ σ.p.injective,
    card_image_of_injective _ σ.p.injective]

theorem b_image (I : Sub) : b (I.image σ.p) = b I := by
  apply reindex σ.q
  intro i
  simp only [← σ.preserves, ← image_sdiff _ _ σ.p.injective,
    card_image_of_injective _ σ.p.injective]

theorem c_image (I : Sub) : c (I.image σ.p) = c I := by
  apply reindex σ.q
  intro i
  apply reindex σ.q
  intro j
  simp only [← σ.preserves, ← image_union, ← image_inter _ _ σ.p.injective,
    card_image_of_injective _ σ.p.injective]

theorem invariant (I : Sub) : g (I.image σ.p) = g I := by
  simp only [g, card_image_of_injective _ σ.p.injective, a_image, b_image, c_image]

/-- The left side of (7.1). -/
def margin (A B C : Sub) : ℤ :=
  g (A ∪ B ∪ C) + g A + g B + g C - g (A ∪ B) - g (A ∪ C) - g (B ∪ C)

theorem margin_image (A B C : Sub) :
    margin (A.image σ.p) (B.image σ.p) (C.image σ.p) = margin A B C := by
  simp only [margin, ← image_union, invariant]

structure Triple (A B C : Sub) : Prop where
  a : A.Nonempty
  b : B.Nonempty
  c : C.Nonempty
  ab : Disjoint A B
  ac : Disjoint A C
  bc : Disjoint B C

variable {A B C : Sub}

theorem Triple.image (t : Triple A B C) :
    Triple (A.image σ.p) (B.image σ.p) (C.image σ.p) :=
  ⟨image_nonempty.mpr t.a, image_nonempty.mpr t.b, image_nonempty.mpr t.c,
    (disjoint_image σ.p.injective).mpr t.ab, (disjoint_image σ.p.injective).mpr t.ac,
    (disjoint_image σ.p.injective).mpr t.bc⟩

theorem Triple.card (t : Triple A B C) : 3 ≤ (A ∪ B ∪ C).card := by
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨t.ac,t.bc⟩),
      card_union_of_disjoint t.ab]
  have ha := card_pos.mpr t.a
  have hb := card_pos.mpr t.b
  have hc := card_pos.mpr t.c
  omega

def first (I : Sub) : Label := if h : I.Nonempty then I.min' h else 0

theorem first_mem {I : Sub} (h : I.Nonempty) : first I ∈ I := by
  simp only [first, dif_pos h]
  exact I.min'_mem h

/-- Python puts the first label in A and the first remaining label in B. -/
def Checked (U : Sub) : Prop :=
  ∀ A B C, Triple A B C → A ∪ B ∪ C = U → first U ∈ A → first (B ∪ C) ∈ B →
    0 ≤ margin A B C ∧ margin A B C ≤ 18

private theorem ordered {U : Sub} (checked : Checked U) (t : Triple A B C)
    (e : A ∪ B ∪ C = U) (ha : first U ∈ A) :
    0 ≤ margin A B C ∧ margin A B C ≤ 18 := by
  rcases mem_union.mp (first_mem (t.b.mono (subset_union_left (s₂ := C)))) with hb|hc
  · exact checked _ _ _ t e ha hb
  · have h : A ∪ C ∪ B = A ∪ B ∪ C := by rw [union_assoc,union_comm C B,← union_assoc]
    have hm : margin A B C = margin A C B := by
      unfold margin
      rw [h,union_comm C B]
      ring
    rw [hm]
    exact checked _ _ _ ⟨t.a,t.c,t.b,t.ac,t.ab,t.bc.symm⟩
      (h.trans e) ha (by rwa [union_comm])

theorem unordered {U : Sub} (checked : Checked U) (t : Triple A B C)
    (e : A ∪ B ∪ C = U) : 0 ≤ margin A B C ∧ margin A B C ≤ 18 := by
  have hU : U.Nonempty := card_pos.mp (by rw [← e]; exact lt_of_lt_of_le (by decide) t.card)
  have hmem := first_mem hU
  rw [← e,mem_union,mem_union] at hmem
  rw [e] at hmem
  rcases hmem with (ha|hb)|hc
  · exact ordered checked t e ha
  · have h : B ∪ A ∪ C = A ∪ B ∪ C := by rw [union_comm B A]
    have hm : margin A B C = margin B A C := by
      unfold margin
      rw [union_comm B A]
      ring
    rw [hm]
    exact ordered checked ⟨t.b,t.a,t.c,t.ab.symm,t.bc,t.ac⟩ (h.trans e) hb
  · have h : C ∪ B ∪ A = A ∪ B ∪ C := by
      rw [union_comm (C ∪ B) A, union_comm C B, ← union_assoc]
    have hm : margin A B C = margin C B A := by
      unfold margin
      rw [h,union_comm C B,union_comm C A,union_comm B A]
      ring
    rw [hm]
    exact ordered checked ⟨t.c,t.b,t.a,t.bc.symm,t.ac.symm,t.ab.symm⟩ (h.trans e) hc

/-- Sufficiency of the orbit and partition checks in p7/check.py. -/
theorem all_partitions (reps : Finset Sub)
    (cover : ∀ U : Sub, 3 ≤ U.card → ∃ τ : Symmetry, U.image τ.p ∈ reps)
    (tests : ∀ U ∈ reps, Checked U) (t : Triple A B C) :
    0 ≤ margin A B C ∧ margin A B C ≤ 18 := by
  obtain ⟨τ,hτ⟩ := cover _ t.card
  rw [← margin_image τ]
  exact unordered (tests _ hτ) (t.image τ) (by simp only [image_union])

/-- The generators in p7/check.py act on linear forms by
(x,y) ↦ (x,y+x), (y,x), (3x,y) respectively. The following permutations
of labels and blocks are checked from the block formula. -/
private def perm (f g : Label → Label) (h : ∀ i, g (f i) = i) (h' : ∀ i, f (g i) = i) :
    Equiv.Perm Label := ⟨f,g,h,h'⟩
def gen1 : Symmetry where
  p := perm ![12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15]
    ![2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 1, 14, 15] (by decide +kernel) (by decide +kernel)
  q := perm ![12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15]
    ![2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 1, 14, 15] (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel

def gen2 : Symmetry where
  p := perm ![14, 15, 3, 2, 9, 8, 10, 11, 5, 4, 6, 7, 12, 13, 0, 1]
    ![14, 15, 3, 2, 9, 8, 10, 11, 5, 4, 6, 7, 12, 13, 0, 1] (by decide +kernel) (by decide +kernel)
  q := perm ![14, 15, 2, 3, 8, 9, 11, 10, 4, 5, 7, 6, 13, 12, 0, 1]
    ![14, 15, 2, 3, 8, 9, 11, 10, 4, 5, 7, 6, 13, 12, 0, 1] (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel

def gen3 : Symmetry where
  p := perm ![1, 0, 11, 10, 7, 6, 3, 2, 13, 12, 9, 8, 5, 4, 14, 15]
    ![1, 0, 7, 6, 13, 12, 5, 4, 11, 10, 3, 2, 9, 8, 14, 15] (by decide +kernel) (by decide +kernel)
  q := perm ![0, 1, 10, 11, 6, 7, 2, 3, 12, 13, 8, 9, 4, 5, 15, 14]
    ![0, 1, 6, 7, 12, 13, 4, 5, 10, 11, 2, 3, 8, 9, 15, 14] (by decide +kernel) (by decide +kernel)
  preserves := by decide +kernel

def Symmetry.id : Symmetry :=
  ⟨Equiv.refl Label,Equiv.refl Label,by intro i; simp⟩

def Symmetry.comp (σ τ : Symmetry) : Symmetry where
  p := σ.p.trans τ.p
  q := σ.q.trans τ.q
  preserves i := by
    change (block i).image (τ.p ∘ σ.p) = block (τ.q (σ.q i))
    rw [← image_image, σ.preserves, τ.preserves]

def Symmetry.inv (σ : Symmetry) : Symmetry where
  p := σ.p.symm
  q := σ.q.symm
  preserves i := by
    have e : block i = (block (σ.q.symm i)).image σ.p := by rw [σ.preserves]; simp
    rw [e, image_image]
    simp [Function.comp_def]

/-- Rows of the search queue for a given starting representative. -/
inductive Reached (U : Sub) : Sub → Prop where
  | start : Reached U U
  | next {W} (σ : Symmetry) (generator : σ = gen1 ∨ σ = gen2 ∨ σ = gen3)
      (prev : Reached U W) : Reached U (W.image σ.p)

theorem back {U W} (h : Reached U W) : ∃ τ : Symmetry, W.image τ.p = U := by
  induction h with
  | start => exact ⟨Symmetry.id, by simp [Symmetry.id]⟩
  | next σ _ _ ih =>
    obtain ⟨τ,he⟩ := ih
    refine ⟨σ.inv.comp τ,?_⟩
    simp only [Symmetry.comp, Symmetry.inv, image_image]
    simpa [Function.comp_def] using he

/-- The two submask loops for a representative U. R and C are nonempty
subsets of U and R respectively, omitting their first elements. -/
def loopValue (U R C : Sub) :=
  g U + g (U \ R) - g R + g (R \ C) + g C - g (U \ (R \ C)) - g (U \ C)

def Loops (U : Sub) : Prop :=
  ∀ R, R.Nonempty → R ⊆ U.erase (first U) →
    ∀ C, C.Nonempty → C ⊆ R.erase (first R) →
      0 ≤ loopValue U R C ∧ loopValue U R C ≤ 18

theorem loops_suffice {U : Sub} (h : Loops U) : Checked U := by
  intro A B C t he ha hb
  subst U
  have h1 : Disjoint A (B ∪ C) := disjoint_union_right.mpr ⟨t.ab,t.ac⟩
  have h2 : Disjoint (A ∪ C) B := disjoint_union_left.mpr ⟨t.ab,t.bc.symm⟩
  have h3 : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨t.ac,t.bc⟩
  have sub : B ∪ C ⊆ (A ∪ B ∪ C).erase (first (A ∪ B ∪ C)) :=
    subset_erase.mpr ⟨by rw [union_assoc]; exact subset_union_right,disjoint_left.mp h1 ha⟩
  have sub' : C ⊆ (B ∪ C).erase (first (B ∪ C)) :=
    subset_erase.mpr ⟨subset_union_right,disjoint_left.mp t.bc hb⟩
  have hs := h _ (t.b.mono subset_union_left) sub _ t.c sub'
  have hm : loopValue (A ∪ B ∪ C) (B ∪ C) C = margin A B C := by
    have eqA : (A ∪ B ∪ C) \ (B ∪ C) = A := by rw [union_assoc,union_sdiff_cancel_right h1]
    have eqAC : (A ∪ B ∪ C) \ B = A ∪ C := by
      rw [union_assoc,union_comm B C,← union_assoc,union_sdiff_cancel_right h2]
    unfold loopValue margin
    rw [eqA, union_sdiff_cancel_right t.bc,eqAC,union_sdiff_cancel_right h3]
    ring
  rwa [hm] at hs


theorem Reached.trans {U V W} (h : Reached U V) (k : Reached V W) : Reached U W := by
  induction k with
  | start => exact h
  | next σ hg _ ih => exact .next σ hg ih

/-- All three generators have finite order. All inverses are therefore
seen by forward exploration of the queue. -/
private theorem inverse_step (τ : Symmetry) (hg : τ = gen1 ∨ τ = gen2 ∨ τ = gen3)
    (U : Sub) : Reached (U.image τ.p) U := by
  have ex : ∃ n : ℕ, ∀ i, (τ.p^[n]) (τ.p i) = i := by
    rcases hg with h | h | h <;> subst τ
    · exact ⟨6, by decide +kernel⟩
    · exact ⟨1, by decide +kernel⟩
    · exact ⟨5, by decide +kernel⟩
  have forward (n : ℕ) (W : Sub) : Reached W (W.image (τ.p^[n])) := by
    induction n with
    | zero => simpa using Reached.start (U := W)
    | succ n ih =>
      rw [Function.iterate_succ', ← image_image]
      exact .next τ hg ih
  obtain ⟨n,hn⟩ := ex
  have h := forward n (U.image τ.p)
  rw [image_image, show (τ.p^[n]) ∘ τ.p = id from funext hn] at h
  simpa using h

theorem Reached.symm {U V} (h : Reached U V) : Reached V U := by
  induction h with
  | start => exact .start
  | next σ hg _ ih => exact (inverse_step σ hg _).trans ih

def mask (I : Sub) := ∑ i ∈ I, (2 : ℕ)^i.val
def minimal (I : Sub) := ∀ W, Reached I W → mask I ≤ mask W

theorem decode (I : Sub) : (mask I).bitIndices.toFinset = I.image Fin.val := by
  have he : mask I = ∑ i ∈ I.image Fin.val, (2 : ℕ)^i := by
    rw [sum_image (Fin.val_injective.injOn)]
    rfl
  rw [he, toFinset_bitIndices_sum_two_pow]

theorem mask_injective : Function.Injective mask := by
  intro U V h
  apply Finset.image_injective Fin.val_injective
  rw [← decode,← decode,h]

theorem mask_bound (U : Sub) : mask U < 65536 := by
  have hu : mask univ = 65535 := by decide +kernel
  have hm : mask U ≤ mask univ := Finset.sum_le_sum_of_subset (subset_univ U)
  omega

def code (U : Sub) : Fin 65536 := ⟨mask U,mask_bound U⟩

/-- Scanning the integers from 0 through 65535 scans each subset once. -/
theorem masks_bijective : Function.Bijective code := by
  refine (Fintype.bijective_iff_injective_and_card code).mpr ⟨?_,?_⟩
  · exact fun _ _ h => mask_injective (congrArg Fin.val h)
  · rw [Fintype.card_finset, Fintype.card_fin, Fintype.card_fin]
    decide +kernel

theorem representative_unique {U V : Sub} (u : minimal U) (v : minimal V) (e : Reached U V) :
    U = V := mask_injective (le_antisymm (u _ e) (v _ e.symm))

/-- A least mask is a starting representative in an increasing scan. -/
theorem least_mask (U : Sub) :
    ∃ W, minimal W ∧ Reached W U ∧ W.card = U.card := by
  classical
  let P (n : ℕ) := ∃ W, Reached U W ∧ mask W = n
  have hex : ∃ n, P n := ⟨mask U,U,.start,rfl⟩
  obtain ⟨W,hW,he⟩ := Nat.find_spec hex
  refine ⟨W,?_,hW.symm,?_⟩
  · intro V hV
    rw [he]
    exact Nat.find_min' hex ⟨V,hW.trans hV,rfl⟩
  · obtain ⟨τ,hτ⟩ := back hW
    rw [← hτ, card_image_of_injective _ τ.p.injective]

/-- A union is a representative exactly if no lower code can reach it. -/
theorem first_unseen (U : Sub) :
    minimal U ↔ ¬ ∃ V, mask V < mask U ∧ Reached V U := by
  constructor
  · rintro h ⟨V,hl,hv⟩
    exact not_lt_of_ge (h V hv.symm) hl
  · intro h V hv
    exact le_of_not_gt (fun hl => h ⟨V,hl,hv.symm⟩)

/-- The remaining external input is the range from the two submask
loops at every least mask, as checked by p7/check.py. The reduction to
these particular masks does not need a separate orbit count. -/
def FiniteCheck := ∀ W : Sub, 3 ≤ W.card → minimal W → Loops W

theorem inequality (input : FiniteCheck) (t : Triple A B C) :
    0 ≤ margin A B C ∧ margin A B C ≤ 18 := by
  classical
  let reps := (univ : Finset Sub).filter (fun W => 3 ≤ W.card ∧ minimal W)
  refine all_partitions reps ?_ ?_ t
  · intro U hU
    obtain ⟨W,hw,h,hc⟩ := least_mask U
    obtain ⟨τ,hτ⟩ := back h
    exact ⟨τ,by rw [hτ]; exact mem_filter.mpr ⟨mem_univ _,by rwa [hc],hw⟩⟩
  · intro W hW
    obtain ⟨_,hc,hm⟩ := mem_filter.mp hW
    exact loops_suffice (input W hc hm)

/- Divisor conventions in §2. Label none is the mark at infinity. -/
abbrev Marked := Finset (Option Label)
def rooted (I : Marked) : Sub :=
  univ.filter fun i => if none ∈ I then some i ∉ I else some i ∈ I
def h (I : Marked) := -g (rooted I)
def side (I : Sub) : Marked := I.image some

theorem h_compl (I : Marked) : h Iᶜ = h I := by
  have he : rooted Iᶜ = rooted I := by
    ext i
    by_cases hh : none ∈ I <;> simp [rooted,hh]
  rw [h,he,h]

theorem h_side (I : Sub) : h (side I) = -g I := by
  have he : rooted (side I) = I := by
    ext i
    simp [rooted,side]
  rw [h,he]

theorem star : h {none} = -37 := by
  have he : rooted {none} = univ := by ext i; simp [rooted]
  rw [h,he,full_value]

theorem finite_singleton (i : Label) : h {some i} = 0 := by
  have he : ({some i} : Marked) = side {i} := by simp [side]
  rw [he,h_side,small _ (by simp),neg_zero]

/-- The F-curve formula of Lemma 2.1, with D the flag containing the
extra mark. By symmetry any partition can be put in this form. -/
def fDegree (A B C D : Marked) :=
  h (A ∪ B) + h (A ∪ C) + h (B ∪ C) - h A - h B - h C - h D

theorem rooted_degree (A B C : Sub) :
    fDegree (side A) (side B) (side C) (side (A ∪ B ∪ C))ᶜ = margin A B C := by
  have hu (I J : Sub) : side I ∪ side J = side (I ∪ J) := by simp only [side,image_union]
  simp only [fDegree, h_compl, hu, h_side, margin]
  ring

theorem F_nef (input : FiniteCheck) (t : Triple A B C) :
    0 ≤ fDegree (side A) (side B) (side C) (side (A ∪ B ∪ C))ᶜ := by
  rw [rooted_degree]
  exact (inequality input t).1

/-- Unordered partition of the 17 marked points, with any ordering of
its four nonempty flags. -/
structure Partition (I J K L : Marked) : Prop where
  i : I.Nonempty
  j : J.Nonempty
  k : K.Nonempty
  l : L.Nonempty
  ij : Disjoint I J
  ik : Disjoint I K
  il : Disjoint I L
  jk : Disjoint J K
  jl : Disjoint J L
  kl : Disjoint K L
  cover : I ∪ J ∪ K ∪ L = univ

variable {I J K L : Marked}

theorem Partition.rotate (t : Partition I J K L) : Partition J K L I := by
  refine ⟨t.j,t.k,t.l,t.i,t.jk,t.jl,t.ij.symm,t.kl,t.ik.symm,t.il.symm,?_⟩
  rw [union_comm _ I, ← union_assoc, ← union_assoc,t.cover]

theorem complements {I J : Marked} (hd : Disjoint I J) (hu : I ∪ J = univ) :
    J = Iᶜ := by
  ext x
  rw [mem_compl]
  refine ⟨fun hx => disjoint_right.mp hd hx,fun hx => ?_⟩
  have hh : x ∈ I ∪ J := by rw [hu]; exact mem_univ _
  exact (mem_union.mp hh).resolve_left hx

theorem Partition.rotate_degree (t : Partition I J K L) :
    fDegree I J K L = fDegree J K L I := by
  have hJL : J ∪ L = (I ∪ K)ᶜ := by
    apply complements
    · rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
      exact ⟨⟨t.ij,t.il⟩,t.jk.symm,t.kl⟩
    · rw [← union_assoc, union_assoc I, union_comm K J, ← union_assoc,t.cover]
  have hKL : K ∪ L = (I ∪ J)ᶜ := by
    apply complements
    · rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
      exact ⟨⟨t.ik,t.il⟩,t.jk,t.jl⟩
    · rw [← union_assoc,t.cover]
  rw [fDegree, fDegree, hJL, hKL, h_compl, h_compl]
  ring

private theorem is_side {I : Marked} (h : none ∉ I) : ∃ A : Sub, I = side A := by
  refine ⟨univ.filter (fun i => some i ∈ I),?_⟩
  ext i
  cases i <;> simp [side,h]

private theorem root_last (input : FiniteCheck) (t : Partition I J K L) (hl : none ∈ L) :
    0 ≤ fDegree I J K L := by
  obtain ⟨A,rfl⟩ := is_side (disjoint_right.mp t.il hl)
  obtain ⟨B,rfl⟩ := is_side (disjoint_right.mp t.jl hl)
  obtain ⟨C,rfl⟩ := is_side (disjoint_right.mp t.kl hl)
  have hs : Function.Injective (some : Label → Option Label) := @Option.some.inj _
  have tt : Triple A B C :=
    ⟨image_nonempty.mp t.i,image_nonempty.mp t.j,image_nonempty.mp t.k,
     (disjoint_image hs).mp t.ij,(disjoint_image hs).mp t.ik,(disjoint_image hs).mp t.jk⟩
  have hd : Disjoint (side A ∪ side B ∪ side C) L :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨t.il,t.jl⟩,t.kl⟩
  have he : L = (side (A ∪ B ∪ C))ᶜ := by
    simpa only [side,image_union] using complements hd t.cover
  rw [he]
  exact F_nef input tt

/-- No restriction on the flag containing the added mark. -/
theorem all_F_curves (input : FiniteCheck) (t : Partition I J K L) :
    0 ≤ fDegree I J K L := by
  have hx : none ∈ I ∪ J ∪ K ∪ L := by rw [t.cover]; exact mem_univ _
  simp only [mem_union] at hx
  rcases hx with ((hi|hj)|hk)|hl
  · rw [t.rotate_degree]
    exact root_last input t.rotate hi
  · rw [t.rotate_degree,t.rotate.rotate_degree]
    exact root_last input t.rotate.rotate hj
  · rw [t.rotate_degree,t.rotate.rotate_degree,t.rotate.rotate.rotate_degree]
    exact root_last input t.rotate.rotate.rotate hk
  · exact root_last input t hl

#print axioms pullback_degree
#print axioms all_F_curves
end FP.Seven
