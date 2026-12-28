import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

/-! §A.4. The ordinary entries in the one-center case. A recursive greedy
matching deletes both endpoints whenever an edge is available. The estimate
tracks the maximum of the two remaining incidence counts separately at each
label of J. When the matching is maximal at most one count is nonzero. -/

namespace FP.Matching
open Finset

variable {α β : Type*} [DecidableEq α]

def mass (w : ℚ) (J : Finset α) := ∑ _x ∈ J, w

def load (w : ℚ) (E : β → Finset α) (I : Finset β) (x : α) :=
  ∑ i ∈ I, if x ∈ E i then w else 0

omit [DecidableEq α] in
theorem mass_nonneg {w : ℚ} (hw : 0 ≤ w) (J : Finset α) : 0 ≤ mass w J :=
  sum_nonneg fun _ _ => hw

theorem load_nonneg {w : ℚ} (hw : 0 ≤ w) (E : β → Finset α) (I : Finset β) (x : α) :
    0 ≤ load w E I x := by
  apply sum_nonneg
  intro i _
  split <;> first | exact hw | exact le_rfl

theorem cap {w : ℚ} (hw : 0 ≤ w) (E : β → Finset α) (I : Finset β) (x : α)
    (h : (I.filter fun i => x ∈ E i).card ≤ 4) : load w E I x ≤ 4 * w := by
  unfold load
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hw

theorem charge (w : ℚ) (E : β → Finset α) (I : Finset β) (J : Finset α) :
    ∑ i ∈ I, mass w (J ∩ E i) = ∑ x ∈ J, load w E I x := by
  unfold mass load
  rw [sum_comm (s := J)]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  congr 1

variable [DecidableEq β]

theorem erase_load (w : ℚ) (E : β → Finset α) (I : Finset β) (x : α)
    {i : β} (hi : i ∈ I) :
    load w E (I.erase i) x + (if x ∈ E i then w else 0) = load w E I x :=
  sum_erase_add _ (fun j => if x ∈ E j then w else 0) hi

/-- One matched edge is charged only at labels common to its endpoints. -/
theorem edge_cost {w : ℚ} (hw : 0 ≤ w) (E : β → Finset α) (I K : Finset β)
    {i j : β} (hi : i ∈ I) (hj : j ∈ K) (x : α) :
    max (load w E (I.erase i) x) (load w E (K.erase j) x) +
      (if x ∈ E i ∩ E j then w else 0) ≤ max (load w E I x) (load w E K x) := by
  rw [← erase_load w E I x hi, ← erase_load w E K x hj]
  have t := le_max_left (load w E (I.erase i) x + (if x ∈ E i then w else 0))
    (load w E (K.erase j) x + (if x ∈ E j then w else 0))
  have s := le_max_right (load w E (I.erase i) x + (if x ∈ E i then w else 0))
    (load w E (K.erase j) x + (if x ∈ E j then w else 0))
  rw [← max_add_add_right]
  apply max_le
  · refine le_trans (add_le_add le_rfl ?_) t
    by_cases a : x ∈ E i <;> by_cases b : x ∈ E j <;> simp [a,b,hw]
  · refine le_trans (add_le_add le_rfl ?_) s
    by_cases a : x ∈ E i <;> by_cases b : x ∈ E j <;> simp [a,b,hw]

/-- The maximal matching estimate. The two active families I and K need
not be disjoint, as they index opposite sides of a bipartite graph. -/
theorem greedy {w : ℚ} (hw : 0 ≤ w) (E : β → Finset α) (J : Finset α)
    (edge : β → β → Prop) (common : ∀ x ∈ J, ∀ i j, x ∈ E i → x ∈ E j → edge i j)
    (l r : β → ℚ) (I K : Finset β)
    (left : ∀ i ∈ I, l i ≤ mass w (J ∩ E i))
    (right : ∀ j ∈ K, r j ≤ mass w (J ∩ E j))
    (both : ∀ i ∈ I, ∀ j ∈ K, edge i j → l i + r j ≤ mass w (J ∩ (E i ∩ E j))) :
    (∑ i ∈ I, l i) + (∑ j ∈ K, r j) ≤
      ∑ x ∈ J, max (load w E I x) (load w E K x) := by
  classical
  by_cases there : ∃ i ∈ I, ∃ j ∈ K, edge i j
  · obtain ⟨i,hi,j,hj,g⟩ := there
    have recBound := greedy hw E J edge common l r (I.erase i) (K.erase j)
      (fun a ha => left a (mem_of_mem_erase ha)) (fun b hb => right b (mem_of_mem_erase hb))
      (fun a ha b hb => both a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
    have bound := sum_le_sum (s := J) (fun x _ => edge_cost hw E I K hi hj x)
    rw [sum_add_distrib, ← sum_filter] at bound
    have h : (J.filter fun x => x ∈ E i ∩ E j) = J ∩ (E i ∩ E j) := by ext x; simp
    rw [h] at bound
    have cost := both i hi j hj g
    unfold mass at cost
    linarith [sum_erase_add I l hi, sum_erase_add K r hj]
  · have h := add_le_add (sum_le_sum left) (sum_le_sum right)
    rw [charge, charge, ← sum_add_distrib] at h
    refine le_trans h (sum_le_sum ?_)
    intro x hx
    by_cases a : ∃ i ∈ I, x ∈ E i
    · obtain ⟨i, hi, xi⟩ := a
      have z : load w E K x = 0 := by
        apply sum_eq_zero
        intro j hj
        exact if_neg (fun xj => there ⟨i,hi,j,hj,common x hx i j xi xj⟩)
      rw [z, add_zero]
      exact le_max_left _ _
    · have z : load w E I x = 0 := by
        apply sum_eq_zero
        intro i hi
        exact if_neg (fun xi => a ⟨i,hi,xi⟩)
      rw [z, zero_add]
      exact le_max_right _ _
termination_by I.card
decreasing_by exact card_erase_lt_of_mem hi

theorem four {w : ℚ} (hw : 0 ≤ w) (E : β → Finset α) (J : Finset α)
    (edge : β → β → Prop) (common : ∀ x ∈ J, ∀ i j, x ∈ E i → x ∈ E j → edge i j)
    (l r : β → ℚ) (I K : Finset β)
    (left : ∀ i ∈ I, l i ≤ mass w (J ∩ E i))
    (right : ∀ j ∈ K, r j ≤ mass w (J ∩ E j))
    (both : ∀ i ∈ I, ∀ j ∈ K, edge i j → l i + r j ≤ mass w (J ∩ (E i ∩ E j)))
    (ci : ∀ x ∈ J, (I.filter fun i => x ∈ E i).card ≤ 4)
    (ck : ∀ x ∈ J, (K.filter fun i => x ∈ E i).card ≤ 4) :
    (∑ i ∈ I, l i) + (∑ j ∈ K, r j) ≤ 4 * mass w J := by
  refine le_trans (greedy hw E J edge common l r I K left right both) ?_
  rw [mass, mul_sum]
  exact sum_le_sum fun x hx => max_le (cap hw E I x (ci x hx)) (cap hw E K x (ck x hx))

/-- The normalized correction u_E(Y), with label mass w = 4/n. -/
def correction (w : ℚ) (E Y : Finset α) : ℚ := max 0 (0.0405 - mass w (E \ Y))

theorem cover {w : ℚ} (hw : 0 ≤ w) {X Y Z : Finset α} (h : X ⊆ Y ∪ Z) :
    mass w X ≤ mass w Y + mass w Z := by
  have s := card_le_card h
  have t := card_union_le Y Z
  have r : (X.card : ℚ) ≤ Y.card + (Z.card : ℚ) := by exact_mod_cast s.trans t
  simp only [mass, sum_const, nsmul_eq_mul]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right r hw

theorem unmatched {w : ℚ} (hw : 0 ≤ w) (E B C Z : Finset α) :
    correction w E (B ∪ C) - correction w E ((B ∩ Z) ∪ C) ≤ mass w ((B \ Z) ∩ E) := by
  have sub : E \ ((B ∩ Z) ∪ C) ⊆ E \ (B ∪ C) ∪ ((B \ Z) ∩ E) := by
    intro x
    simp only [mem_sdiff, mem_union, mem_inter]
    tauto
  have h := cover hw sub
  have n := mass_nonneg hw ((B \ Z) ∩ E)
  unfold correction
  rw [sub_le_iff_le_add]
  apply max_le <;> linarith [le_max_left (0:ℚ) (0.0405 - mass w (E \ ((B ∩ Z) ∪ C))),
    le_max_right (0:ℚ) (0.0405 - mass w (E \ ((B ∩ Z) ∪ C)))]

theorem matched {w : ℚ} (hw : 0 ≤ w) (E F B C D Z : Finset α) (cd : Disjoint C D)
    (ea : 0 < correction w E (B ∪ C)) (fa : 0 < correction w F (B ∪ D))
    (big : 0.105 ≤ mass w ((E ∩ F) \ Z)) :
    correction w E (B ∪ C) - correction w E ((B ∩ Z) ∪ C) +
      (correction w F (B ∪ D) - correction w F ((B ∩ Z) ∪ D)) ≤
    mass w ((B \ Z) ∩ (E ∩ F)) := by
  have sub : (E ∩ F) \ Z ⊆ ((B \ Z) ∩ (E ∩ F)) ∪ ((E \ (B ∪ C)) ∪ (F \ (B ∪ D))) := by
    intro x
    have : x ∈ C → x ∉ D := fun hc => Finset.disjoint_left.mp cd hc
    simp only [mem_sdiff, mem_union, mem_inter]
    tauto
  have cov := cover hw sub
  have duo := cover (X := (E \ (B ∪ C)) ∪ (F \ (B ∪ D)))
    (Y := E \ (B ∪ C)) (Z := F \ (B ∪ D)) hw (Subset.refl _)
  have eq (a : ℚ) (ha : 0 < max 0 a) : max 0 a = a :=
    max_eq_right (by by_contra! h; rw [max_eq_left h.le] at ha; exact lt_irrefl _ ha)
  unfold correction at ea fa ⊢
  rw [eq _ ea, eq _ fa]
  linarith [le_max_left (0:ℚ) (0.0405 - mass w (E \ ((B ∩ Z) ∪ C))),
    le_max_left (0:ℚ) (0.0405 - mass w (F \ ((B ∩ Z) ∪ D)))]

variable [Fintype β]

def active (w : ℚ) (E : β → Finset α) (Y : Finset α) :=
  univ.filter fun i => 0 < correction w (E i) Y

omit [DecidableEq β] in
theorem restrict_active (w : ℚ) (E : β → Finset α) (Y Y' : Finset α) :
    (∑ i, (correction w (E i) Y - correction w (E i) Y')) ≤
    ∑ i ∈ active w E Y, (correction w (E i) Y - correction w (E i) Y') := by
  unfold active
  rw [sum_filter]
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  · have : 0 ≤ correction w (E i) Y' := le_max_left _ _
    linarith

/-- Equation (asym:onec2). Inputs are the active-family incidence bound
of the graph lemma, and the lower bound for a nonempty intersection of at
most five blocks. No bound on the replaced entries is needed. -/
theorem ordinary {w : ℚ} (hw : 0 ≤ w) (E : β → Finset α) (B C D Z : Finset α)
    (cd : Disjoint C D)
    (c : ∀ x ∈ B \ Z, ((active w E (B ∪ C)).filter fun i => x ∈ E i).card ≤ 4)
    (d : ∀ x ∈ B \ Z, ((active w E (B ∪ D)).filter fun i => x ∈ E i).card ≤ 4)
    (large : ∀ i j, ((E i ∩ E j) \ Z).Nonempty → 0.105 ≤ mass w ((E i ∩ E j) \ Z)) :
    (∑ i, (correction w (E i) (B ∪ C) + correction w (E i) (B ∪ D))) ≤
      (∑ i, (correction w (E i) ((B ∩ Z) ∪ C) + correction w (E i) ((B ∩ Z) ∪ D))) +
        4 * mass w (B \ Z) := by
  let adj (i j : β) := ((E i ∩ E j) \ Z).Nonempty
  have common : ∀ x ∈ B \ Z, ∀ i j, x ∈ E i → x ∈ E j → adj i j := by
    intro x hx i j hi hj
    exact ⟨x, mem_sdiff.mpr ⟨mem_inter.mpr ⟨hi,hj⟩, (mem_sdiff.mp hx).2⟩⟩
  have h := four hw E (B \ Z) adj common
    (fun i => correction w (E i) (B ∪ C) - correction w (E i) ((B ∩ Z) ∪ C))
    (fun i => correction w (E i) (B ∪ D) - correction w (E i) ((B ∩ Z) ∪ D))
    (active w E (B ∪ C)) (active w E (B ∪ D)) (fun i _ => unmatched hw (E i) B C Z)
    (fun i _ => unmatched hw (E i) B D Z)
    (fun i hi j hj e => matched hw (E i) (E j) B C D Z cd
      (mem_filter.mp hi).2 (mem_filter.mp hj).2 (large i j e)) c d
  have t := le_trans (add_le_add
    (restrict_active w E (B ∪ C) ((B ∩ Z) ∪ C))
    (restrict_active w E (B ∪ D) ((B ∩ Z) ∪ D))) h
  simp only [sum_sub_distrib] at t
  simp only [sum_add_distrib]
  linarith

abbrev Cross (E Z : Finset α) := ¬ E ⊆ Z ∧ ¬ Disjoint E Z
def ramp (x : ℚ) := max (0 : ℚ) (0.0405 - x)

def center (w : ℚ) (E Z I : Finset α) :=
  if Cross E Z then max (ramp (mass w (E ∩ Z ∩ I))) (correction w E (Z ∪ I)) else 0

omit [DecidableEq α] in
theorem monotone_mass {w : ℚ} (hw : 0 ≤ w) {X Y : Finset α} (h : X ⊆ Y) :
    mass w X ≤ mass w Y :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => hw)

theorem positive {x : ℚ} (h : 0 < ramp x) : ramp x = 0.0405 - x := by
  exact max_eq_right (by
    by_contra! t
    unfold ramp at h
    rw [max_eq_left t.le] at h
    exact lt_irrefl _ h)

theorem c_nonneg (w : ℚ) (E X : Finset α) : 0 ≤ correction w E X := le_max_left _ _

theorem off {x : ℚ} (h : 0.0405 ≤ x) : ramp x = 0 :=
  max_eq_left (by linarith)

theorem loss {w : ℚ} (hw : 0 ≤ w) (E A B Z : Finset α)
    (pos : center w E Z (A ∪ (B ∩ Z)) < center w E Z (A ∪ B)) :
    (Cross E Z ∧ 0 < correction w E (Z ∪ (A ∪ B))) ∧
      center w E Z (A ∪ B) ≤ center w E Z (A ∪ (B ∩ Z)) + mass w (B \ Z) := by
  by_cases cs : Cross E Z
  · have eq : E ∩ Z ∩ (A ∪ (B ∩ Z)) = E ∩ Z ∩ (A ∪ B) := by ext i; simp; tauto
    simp only [center, if_pos cs, eq] at pos ⊢
    have h : correction w E (Z ∪ (A ∪ B)) ≤
        correction w E (Z ∪ (A ∪ (B ∩ Z))) + mass w (B \ Z) := by
      have sub : E \ (Z ∪ (A ∪ (B ∩ Z))) ⊆ E \ (Z ∪ (A ∪ B)) ∪ (B \ Z) := by
        intro x; simp; tauto
      have := cover hw sub
      unfold correction
      exact max_le (add_nonneg (le_max_left _ _) (mass_nonneg hw _))
        (by linarith [le_max_right (0:ℚ) (0.0405 - mass w (E \ (Z ∪ (A ∪ (B ∩ Z)))))])
    have m := le_max_left (ramp (mass w (E ∩ Z ∩ (A ∪ B)))) (correction w E (Z ∪ (A ∪ (B ∩ Z))))
    have n := le_max_right (ramp (mass w (E ∩ Z ∩ (A ∪ B)))) (correction w E (Z ∪ (A ∪ (B ∩ Z))))
    have gt := (lt_max_iff.mp pos).resolve_left (not_lt.mpr m)
    exact ⟨⟨cs, by linarith [c_nonneg w E (Z ∪ (A ∪ (B ∩ Z)))]⟩,
      max_le (by linarith [mass_nonneg hw (B \ Z)]) (by linarith)⟩
  · simp [center, cs] at pos

/-- Equation (asym:onec1), with the second-clause uniqueness statement
from the retained-center lemma. -/
theorem replace_center {w : ℚ} (hw : 0 ≤ w) (E : β → Finset α) (A B Z : Finset α)
    (unique : ∀ i j, (Cross (E i) Z ∧ 0 < correction w (E i) (Z ∪ (A ∪ B))) →
      (Cross (E j) Z ∧ 0 < correction w (E j) (Z ∪ (A ∪ B))) → i = j) :
    (∑ i, center w (E i) Z (A ∪ B)) ≤
      (∑ i, center w (E i) Z (A ∪ (B ∩ Z))) + mass w (B \ Z) := by
  let X (i : β) := center w (E i) Z (A ∪ B)
  let Y (i : β) := center w (E i) Z (A ∪ (B ∩ Z))
  change (∑ i, X i) ≤ (∑ i, Y i) + _
  by_cases h : ∃ i, Y i < X i
  · obtain ⟨i, hi⟩ := h
    have l := loss hw (E i) A B Z hi
    have o : ∀ j ∈ univ.erase i, X j ≤ Y j := by
      intro j hj
      by_contra! h'
      exact (mem_erase.mp hj).1 (unique j i (loss hw (E j) A B Z h').1 l.1)
    have a : X i ≤ Y i + mass w (B \ Z) := l.2
    linarith [sum_le_sum o, sum_erase_add univ X (mem_univ i),
      sum_erase_add univ Y (mem_univ i)]
  · push Not at h
    exact le_trans (sum_le_sum (fun i _ => h i)) (le_add_of_nonneg_right (mass_nonneg hw _))

private theorem comparison (x y z u v f g : ℚ)
    (nn : 0 ≤ y) (hf : 0 ≤ f) (hg : 0 ≤ g) (a : x ≤ u) (b : x ≤ v)
    (c : 0.486 ≤ u+v) (d : 0.486 ≤ u+z) (e : 0.486 ≤ v+z)
    (p : ramp u - f ≤ y) (q : ramp v - g ≤ y) :
    max (ramp (x+y)) (ramp z) + ramp u + ramp v ≤ max (ramp x) (ramp z) + f + g := by
  have k (s t : ℚ) (ht : 0 ≤ t) (hx : x ≤ s) (hs : ramp s - t ≤ y) :
      ramp (x+y) + ramp s ≤ ramp x + t := by
    have sm : ramp s ≤ ramp x := max_le_max le_rfl (by linarith)
    rcases le_or_gt (ramp (x+y)) 0 with h | h
    · linarith
    · linarith [positive h, show 0.0405 - x ≤ ramp x from le_max_right _ _]
  have pos (t : ℚ) : 0 ≤ ramp t := le_max_left _ _
  by_cases l : u < 0.0405
  · rw [off (x:=v) (by linarith), off (x:=z) (by linarith),
        max_eq_left (pos _), max_eq_left (pos _)]
    linarith [k u f hf a p]
  by_cases r : v < 0.0405
  · rw [off (x:=u) (by linarith), off (x:=z) (by linarith),
        max_eq_left (pos _), max_eq_left (pos _)]
    linarith [k v g hg b q]
  rw [off (x:=u) (by linarith), off (x:=v) (by linarith)]
  have m : ramp (x+y) ≤ ramp x := max_le_max le_rfl (by linarith)
  linarith [max_le_max m (le_refl (ramp z))]

private theorem correction_sub {w : ℚ} (hw : 0 ≤ w) (E X Y : Finset α) :
    correction w E (X ∪ Y) - correction w E Y ≤ mass w (E ∩ X) := by
  simpa [inter_comm] using unmatched hw E X Y ∅

private theorem outside {w : ℚ} (hw : 0 ≤ w) (E A B C Z : Finset α)
    (big : 0.9895 ≤ mass w E) (small : mass w (Z \ A) ≤ 0.598)
    (ab : Disjoint A B) (ac : Disjoint A C) (sub : E ⊆ Z) :
    correction w E ((B ∩ Z) ∪ C) = 0 := by
  have p : E ⊆ (Z \ A) ∪ (E \ ((B ∩ Z) ∪ C)) := by
    intro x hx
    have z := sub hx
    have b : x ∈ A → x ∉ B := fun h => disjoint_left.mp ab h
    have c : x ∈ A → x ∉ C := fun h => disjoint_left.mp ac h
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  exact off (by linarith [cover hw p])

/-- Equation (asym:onec3), proved from cardinalities of actual subsets. -/
theorem compare_entry {w : ℚ} (hw : 0 ≤ w) (E A B C D Z : Finset α)
    (ab : Disjoint A B) (ac : Disjoint A C) (ad : Disjoint A D) (cd : Disjoint C D)
    (big : 0.9895 ≤ mass w E) (small : mass w (Z \ A) ≤ 0.598)
    (crossing : Cross E Z → 0.486 ≤ mass w (E \ Z)) :
    center w E Z (A ∪ (B ∩ Z)) + correction w E ((B ∩ Z) ∪ C) +
      correction w E ((B ∩ Z) ∪ D) ≤ center w E Z A + correction w E B +
        correction w E C + correction w E D := by
  have b := c_nonneg w E B
  by_cases sub : E ⊆ Z
  · have s : ¬ Cross E Z := fun h => h.1 sub
    simp only [center, if_neg s, outside hw E A B C Z big small ab ac sub,
      outside hw E A B D Z big small ab ad sub]
    linarith [c_nonneg w E C, c_nonneg w E D]
  by_cases dj : Disjoint E Z
  · have s : ¬ Cross E Z := fun h => h.2 dj
    have eq (I : Finset α) : E \ ((B ∩ Z) ∪ I) = E \ I := by
      ext x
      have : x ∈ E → x ∉ Z := fun t => disjoint_left.mp dj t
      simp only [mem_sdiff, mem_inter, mem_union]
      tauto
    simp only [center, if_neg s, correction, eq]
    unfold correction at b
    linarith
  have cr : Cross E Z := ⟨sub,dj⟩
  have lo := crossing cr
  have low (I : Finset α) (ai : Disjoint A I) :
      0.486 ≤ mass w (E \ ((B ∩ Z) ∪ I)) + mass w (E \ (Z ∪ A)) := by
    apply le_trans lo
    apply cover hw
    intro x
    have : x ∈ A → x ∉ I := fun t => disjoint_left.mp ai t
    simp only [mem_sdiff, mem_union, mem_inter]
    tauto
  have high (I : Finset α) (ai : Disjoint A I) :
      mass w (E ∩ Z ∩ A) ≤ mass w (E \ ((B ∩ Z) ∪ I)) := by
    apply monotone_mass hw
    intro x
    have : x ∈ A → x ∉ I := fun t => disjoint_left.mp ai t
    have : x ∈ A → x ∉ B := fun t => disjoint_left.mp ab t
    simp only [mem_sdiff, mem_union, mem_inter]
    tauto
  have sep : 0.486 ≤ mass w (E \ ((B ∩ Z) ∪ C)) + mass w (E \ ((B ∩ Z) ∪ D)) := by
    apply le_trans lo
    apply cover hw
    intro x
    have : x ∈ C → x ∉ D := fun t => disjoint_left.mp cd t
    simp only [mem_sdiff, mem_union, mem_inter]
    tauto
  have first : mass w (E ∩ Z ∩ (A ∪ (B ∩ Z))) =
      mass w (E ∩ Z ∩ A) + mass w (E ∩ (B ∩ Z)) := by
    have sets : E ∩ Z ∩ (A ∪ (B ∩ Z)) = (E ∩ Z ∩ A) ∪ (E ∩ (B ∩ Z)) := by
      ext x; simp; tauto
    rw [sets, mass, mass, mass, sum_union]
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp ab (mem_inter.mp hx).2 (mem_inter.mp (mem_inter.mp hy).2).1
  have second : Z ∪ (A ∪ (B ∩ Z)) = Z ∪ A := by ext x; simp; tauto
  have t := comparison _ _ _ _ _ _ _
    (mass_nonneg hw (E ∩ (B ∩ Z))) (c_nonneg w E C) (c_nonneg w E D)
    (high C ac) (high D ad) sep (low C ac) (low D ad)
    (correction_sub hw E (B ∩ Z) C) (correction_sub hw E (B ∩ Z) D)
  simp only [center, if_pos cr, first, second]
  unfold correction at b ⊢
  unfold correction ramp at t
  unfold ramp
  linarith

def delta (X Y : Finset α) := (X \ Y) ∪ (Y \ X)

theorem mass_union {X Y : Finset α} (w : ℚ) (d : Disjoint X Y) :
    mass w (X ∪ Y) = mass w X + mass w Y := sum_union d

theorem cost (w : ℚ) (A B C D Z : Finset α)
    (ab : Disjoint A B) (bc : Disjoint B C) (bd : Disjoint B D) :
    1 + mass w (delta (A ∪ B) Z) + mass w (B ∪ C) + mass w (B ∪ D) =
    1 + mass w (delta A Z) + mass w B + mass w C + mass w D + 2 * mass w (B \ Z) := by
  have s : delta A Z ∪ (B \ Z) = delta (A ∪ B) Z ∪ (B ∩ Z) := by
    ext x
    have : x ∈ A → x ∉ B := fun h => disjoint_left.mp ab h
    simp only [delta, mem_union, mem_inter, mem_sdiff]
    tauto
  have a : Disjoint (delta A Z) (B \ Z) := by
    apply disjoint_left.mpr
    intro x
    have : x ∈ A → x ∉ B := fun h => disjoint_left.mp ab h
    simp only [delta, mem_union, mem_sdiff]
    tauto
  have b : Disjoint (delta (A ∪ B) Z) (B ∩ Z) := by
    apply disjoint_left.mpr
    intro x
    simp only [delta, mem_union, mem_inter, mem_sdiff]
    tauto
  have t : mass w (B \ Z) + mass w (B ∩ Z) = mass w B := by
    rw [← mass_union w (by
      apply disjoint_left.mpr
      intro x
      simp only [mem_inter, mem_sdiff]
      tauto)]
    congr 1
    ext i; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have h := congrArg (mass w) s
  rw [mass_union w a, mass_union w b] at h
  rw [mass_union w bc, mass_union w bd]
  linarith

omit [DecidableEq β] in
def ordValue (w : ℚ) (E : β → Finset α) (Y : Finset α) :=
  mass w Y - 0.4 * ∑ i, correction w (E i) Y

omit [DecidableEq β] in
def cenValue (w : ℚ) (E : β → Finset α) (Z Y : Finset α) :=
  1 + mass w (delta Y Z) - (0.0057 + 0.4 * ∑ i, center w (E i) Z Y)

/-- The one-center comparison of §A.4 on retained entries. Combines
(asym:onec1), (asym:onec2), (asym:onec3) with the cost difference 2 μ(J). -/
theorem one_center {w : ℚ} (hw : 0 ≤ w) (E : β → Finset α) (A B C D Z : Finset α)
    (ab : Disjoint A B) (ac : Disjoint A C) (ad : Disjoint A D)
    (bc : Disjoint B C) (bd : Disjoint B D) (cd : Disjoint C D)
    (c : ∀ x ∈ B \ Z, ((active w E (B ∪ C)).filter fun i => x ∈ E i).card ≤ 4)
    (d : ∀ x ∈ B \ Z, ((active w E (B ∪ D)).filter fun i => x ∈ E i).card ≤ 4)
    (large : ∀ i j, ((E i ∩ E j) \ Z).Nonempty → 0.105 ≤ mass w ((E i ∩ E j) \ Z))
    (big : ∀ i, 0.9895 ≤ mass w (E i)) (small : mass w (Z \ A) ≤ 0.598)
    (crossing : ∀ i, Cross (E i) Z → 0.486 ≤ mass w (E i \ Z))
    (unique : ∀ i j, (Cross (E i) Z ∧ 0 < correction w (E i) (Z ∪ (A ∪ B))) →
      (Cross (E j) Z ∧ 0 < correction w (E j) (Z ∪ (A ∪ B))) → i = j) :
    cenValue w E Z A + ordValue w E B + ordValue w E C + ordValue w E D ≤
    cenValue w E Z (A ∪ B) + ordValue w E (B ∪ C) + ordValue w E (B ∪ D) := by
  have t := sum_le_sum (s := univ) (fun i _ => compare_entry hw (E i) A B C D Z
    ab ac ad cd (big i) small (crossing i))
  have a := replace_center hw E A B Z unique
  have b := ordinary hw E B C D Z cd c d large
  have g := cost w A B C D Z ab bc bd
  simp only [sum_add_distrib] at t b
  unfold cenValue ordValue
  linarith only [g,a,b,t]

end FP.Matching
