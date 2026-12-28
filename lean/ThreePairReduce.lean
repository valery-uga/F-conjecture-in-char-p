import ThreeTest

/-! A second screening of the characteristic-three pairs. We keep the
original constant 137, without weakening the conclusion of Lemma 5.2.
Summing the elementary-square bounds over a rectangle gives six upper
bounds for each four-flag loss. All require just the three pair costs,
the four flag sizes and the position of the star. -/
noncomputable section
namespace FP.Three
open Descent Finset
open scoped symmDiff

/-- Contribution from one row of elementary squares. -/
def strip (k n : ℕ) := ∑ j ∈ range n, sigma (k+j)

/-- Error allowed by submodularity when adding disjoint sets of sizes m
and n to a base of size k. -/
def rectangle (k m n : ℕ) := ∑ i ∈ range m, strip (k+i) n

variable {T : Lookup}

theorem strip_bound (H : SquareTests T) (A B : S) (ab : Disjoint A B)
    (i : V) (ia : i ∉ A) (ib : i ∉ B) :
    delta T.h i (A ∪ B) - delta T.h i A ≤ strip A.card B.card := by
  induction B using Finset.induction_on with
  | empty => simp [strip]
  | @insert j B hj ih =>
    obtain ⟨ja,ab⟩ := disjoint_insert_right.mp ab
    have hne : i ≠ j := by rintro rfl; exact ib (mem_insert_self _ _)
    have ib' : i ∉ B := fun h => ib (mem_insert_of_mem h)
    have hold := ih ab ib'
    have h := H.squares i j (A ∪ B) (by simp [ia,ib']) (by simp [ja,hj]) hne
    rw [card_union_of_disjoint ab] at h
    rw [union_insert,card_insert_of_notMem hj,strip,sum_range_succ]
    unfold strip at hold
    omega

theorem submodularity (H : SquareTests T) (A B C : S)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) :
    T.h (A ∪ B ∪ C) + T.h A - T.h (A ∪ B) - T.h (A ∪ C) ≤
      rectangle A.card B.card C.card := by
  induction B using Finset.induction_on with
  | empty =>
    rw [union_empty,card_empty,rectangle,range_zero,sum_empty]
    omega
  | @insert i B hi ih =>
    obtain ⟨ia,ab⟩ := disjoint_insert_right.mp ab
    obtain ⟨ic,bc⟩ := disjoint_insert_left.mp bc
    have hold := ih ab bc
    have h := strip_bound H (A ∪ B) C (disjoint_union_left.mpr ⟨ac,bc⟩)
      i (by simp [ia,hi]) ic
    rw [card_union_of_disjoint ab] at h
    unfold delta at h
    rw [union_insert,insert_union,card_insert_of_notMem hi,rectangle,sum_range_succ]
    unfold rectangle at hold
    omega

theorem loss_third (h : Height) (X Y : S) : loss h X (X ∆ Y) = loss h X Y := by
  unfold loss
  rw [show X ∩ (X ∆ Y) = X \ Y by ext; simp [mem_symmDiff]; tauto,
      show X \ (X ∆ Y) = X ∩ Y by ext; simp,
      show (X ∆ Y) \ X = Y \ X by ext; simp,
      show X ∪ (X ∆ Y) = X ∪ Y by ext; simp [mem_symmDiff]; tauto,
      show X ∆ (X ∆ Y) = Y by ext; simp]
  ring

theorem loss_compl_right (T : Lookup) (X Y : S) : loss T.h X Yᶜ = loss T.h X Y := by
  rw [loss_comm,T.loss_compl,loss_comm]

theorem disjoint_loss (T : Lookup) {X Y : S} (h : Disjoint X Y) : loss T.h X Y = 0 := by
  have h₀ : T.h ∅ = 0 := by
    have h := T.bounds ∅
    simp [mass] at h
    omega
  have hx : X \ Y = X := by
    ext i
    exact mem_sdiff.trans ⟨And.left,fun e => ⟨e,disjoint_left.mp h e⟩⟩
  have hy : Y \ X = Y := by
    ext i
    exact mem_sdiff.trans ⟨And.left,fun e => ⟨e,disjoint_left.mp h.symm e⟩⟩
  have hu : X ∆ Y = X ∪ Y := by
    ext i
    rw [mem_symmDiff]
    have e : i ∈ X → i ∉ Y := fun h₁ => disjoint_left.mp h h₁
    simp only [mem_union]
    tauto
  rw [loss,hx,hy,hu,disjoint_iff_inter_eq_empty.mp h,h₀]
  ring

def crossed (X Y : S) :=
  (X ∩ Y).Nonempty ∧ (X \ Y).Nonempty ∧ (Y \ X).Nonempty ∧ (X ∪ Y)ᶜ.Nonempty

theorem crossed_of_ne (T : Lookup) {X Y : S} (h : loss T.h X Y ≠ 0) : crossed X Y := by
  simp only [crossed,nonempty_iff_ne_empty]
  refine ⟨fun e => h (disjoint_loss T (disjoint_iff_inter_eq_empty.mpr e)),?_,?_,?_⟩
  · intro e
    have hh : X ∩ Yᶜ = X \ Y := by ext; simp
    apply h
    rw [← loss_compl_right]
    exact disjoint_loss T (disjoint_iff_inter_eq_empty.mpr (hh.trans e))
  · intro e
    have hh : Xᶜ ∩ Y = Y \ X := by ext; simp [and_comm]
    apply h
    rw [← T.loss_compl]
    exact disjoint_loss T (disjoint_iff_inter_eq_empty.mpr (hh.trans e))
  · intro e
    have hh : Xᶜ ∩ Yᶜ = (X ∪ Y)ᶜ := by ext; simp
    apply h
    rw [← T.loss_compl,← loss_compl_right]
    exact disjoint_loss T (disjoint_iff_inter_eq_empty.mpr (hh.trans e))

def ceiling (A : S) := hi (finiteSide A).card

theorem flag_ceiling (T : Lookup) (A : S) : T.h A ≤ ceiling A := by
  have hh := (T.finite_envelope (finiteSide A) (finiteSide_omits A)).2
  have e : T.h (finiteSide A) = T.h A := by
    unfold finiteSide
    split
    · exact T.symmetry A
    · rfl
  rwa [e] at hh

def diagonal (X Y : S) :=
  rectangle (X ∩ Y).card (X \ Y).card (Y \ X).card + ceiling (X \ Y) + ceiling (Y \ X)

theorem diagonal_bound (H : SquareTests T) (X Y : S) :
    loss T.h X Y + T.h (X ∆ Y) ≤ diagonal X Y := by
  have u := submodularity H (X ∩ Y) (X \ Y) (Y \ X)
    (disjoint_left.mpr (by intro x; simp; tauto))
    (disjoint_left.mpr (by intro x; simp; tauto))
    (disjoint_left.mpr (by intro x; simp; tauto))
  rw [show X ∩ Y ∪ X \ Y = X by ext; simp; tauto,
      show X ∩ Y ∪ Y \ X = Y by ext; simp; tauto,
      show X ∪ Y \ X = X ∪ Y by ext; simp] at u
  have b := flag_ceiling T (X \ Y)
  have c := flag_ceiling T (Y \ X)
  unfold loss diagonal
  omega

def oppositeBound (X Y : S) := min (diagonal X Y) (diagonal X Yᶜ)

theorem opposite_bound (H : SquareTests T) (X Y : S) :
    loss T.h X Y + T.h (X ∆ Y) ≤ oppositeBound X Y := by
  refine le_min (diagonal_bound H _ _) ?_
  have h := diagonal_bound H X Yᶜ
  rwa [loss_compl_right,show X ∆ Yᶜ = (X ∆ Y)ᶜ by ext; simp [mem_symmDiff]; tauto,
    T.symmetry] at h

/-- These six bounds use no flag cost lookups. In particular the two
bounds against the known prices can be applied before consulting the
table for the symmetric difference. -/
def priceScreen (X Y : S) (x y : ℤ) :=
  137 + x < oppositeBound Y (Y ∆ X) ∧ 137 + y < oppositeBound X (X ∆ Y)

theorem price_screen (H : SquareTests T) {X Y : S} (hp : 137 < loss T.h X Y) :
    priceScreen X Y (T.h X) (T.h Y) := by
  have h₁ := opposite_bound H Y (Y ∆ X)
  have h₂ := opposite_bound H X (X ∆ Y)
  rw [loss_third,loss_comm,show Y ∆ (Y ∆ X) = X by ext; simp] at h₁
  rw [loss_third,show X ∆ (X ∆ Y) = Y by ext; simp] at h₂
  unfold priceScreen
  omega

#print axioms price_screen
end FP.Three
