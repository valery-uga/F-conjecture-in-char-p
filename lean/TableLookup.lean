import TableGroup

/-! Coefficient selection by zero-based rank among least representatives.
The group is specified by its forward generators, as in the two programs.
Complementation commutes with every permutation. -/
namespace FP.Table.Lookup
open Ties Uniform Finset

variable {α : Type} (o : Packing α) (G : Perm α → Prop)

def score (X : Mask α) := min (o.code X) (o.code (opposite X))

theorem exists_score (X : Mask α) : ∃ n, ∃ σ, Word G σ ∧ score o (move σ X) = n :=
  ⟨_,_,.empty,rfl⟩

noncomputable def first (X : Mask α) : ℕ := by
  classical
  exact Nat.find (exists_score o G X)

theorem chosen (X : Mask α) : ∃ σ, Word G σ ∧ score o (move σ X) = first o G X := by
  classical
  exact Nat.find_spec (exists_score o G X)

theorem minimal (X : Mask α) {σ : Perm α} (hw : Word G σ) :
    first o G X ≤ score o (move σ X) := by
  classical
  exact Nat.find_min' (exists_score o G X) ⟨σ,hw,rfl⟩

theorem score_opposite (X : Mask α) : score o (opposite X) = score o X := by
  rw [score,Metric.double,min_comm]
  rfl

theorem first_opposite (X : Mask α) : first o G (opposite X) = first o G X := by
  have step (Y : Mask α) : first o G (opposite Y) ≤ first o G Y := by
    obtain ⟨σ,hw,he⟩ := chosen o G Y
    have hh := minimal o G (opposite Y) hw
    rwa [move_opposite,score_opposite,he] at hh
  exact le_antisymm (step X) (by simpa only [Metric.double] using step (opposite X))

theorem first_le (X : Mask α) {σ : Perm α} (hw : Word G σ) :
    first o G X ≤ first o G (move σ X) := by
  obtain ⟨τ,ht,he⟩ := chosen o G (move σ X)
  exact (minimal o G X (hw.trans ht)).trans_eq he

theorem is_leader (X : Mask α) : Leader o G X ↔ first o G X = o.code X := by
  constructor
  · intro h
    have hh := minimal o G X Word.empty
    refine le_antisymm (hh.trans (min_le_left _ _)) ?_
    obtain ⟨σ,hw,he⟩ := chosen o G X
    rw [← he,score,le_min_iff]
    exact h _ hw
  · intro he σ hw
    have hh := minimal o G X hw
    rwa [he,score,le_min_iff] at hh

variable [Fintype α]

/-- Reversibility uses finiteness, without adding inverse generators. -/
theorem reverse (X : Mask α) {σ : Perm α} (hw : Word G σ) :
    ∃ τ, Word G τ ∧ move τ (move σ X) = X := by
  classical
  let O := {Y : Mask α // ∃ τ, Word G τ ∧ move τ (move σ X) = Y}
  let f : O → O := fun y => ⟨move σ y.val, by
    obtain ⟨τ,ht,he⟩ := y.property
    exact ⟨τ.trans σ,ht.trans hw,by rw [move_trans,he]⟩⟩
  have inj : Function.Injective (move σ) := by
    intro U V h
    have h' := congrArg (move σ.symm) h
    rwa [undo,undo] at h'
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (inj (congrArg Subtype.val he))
  let y : O := ⟨move σ X,Equiv.refl α,.empty,rfl⟩
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective hi y
  have he : z.val = X := inj (congrArg Subtype.val hz)
  obtain ⟨τ,ht,ht'⟩ := z.property
  exact ⟨τ,ht,ht'.trans he⟩

theorem first_move (X : Mask α) {σ : Perm α} (hw : Word G σ) :
    first o G (move σ X) = first o G X := by
  obtain ⟨τ,ht,he⟩ := reverse G X hw
  exact le_antisymm (by simpa only [he] using first_le o G (move σ X) ht) (first_le o G X hw)

/-- The representatives before an orbit are the masks of strictly smaller
code that are themselves least in their orbit, including complements. -/
noncomputable def before (i : ℕ) : Finset (Mask α) := by
  classical
  exact univ.filter (fun Y => Leader o G Y ∧ o.code Y < i)

noncomputable def rank (X : Mask α) := (before o G (first o G X)).card

theorem rank_opposite (X : Mask α) : rank o G (opposite X) = rank o G X := by
  rw [rank,first_opposite];rfl

theorem rank_move (X : Mask α) {σ : Perm α} (hw : Word G σ) :
    rank o G (move σ X) = rank o G X := by
  rw [rank,first_move o G X hw];rfl

theorem rank_leader (X : Mask α) (hl : Leader o G X) :
    rank o G X = (before o G (o.code X)).card := by
  rw [rank,(is_leader o G X).mp hl]

theorem rank_lt (X Y : Mask α) (hx : Leader o G X) (hy : Leader o G Y)
    (h : o.code X < o.code Y) : rank o G X < rank o G Y := by
  classical
  rw [rank_leader o G X hx,rank_leader o G Y hy]
  apply card_lt_card
  have mem (Z : Mask α) (i : ℕ) : Z ∈ before o G i ↔ Leader o G Z ∧ o.code Z < i := by
    simp [before]
  refine ⟨?_,?_⟩
  · intro Z hz
    obtain ⟨hl,hz'⟩ := (mem Z _).mp hz
    exact (mem Z _).mpr ⟨hl,hz'.trans h⟩
  · intro hs
    exact lt_irrefl _ ((mem X _).mp (hs ((mem X _).mpr ⟨hx,h⟩))).2

variable (M : ℤ) (coeff : ℕ → ℤ) (positive : 0 < M)
  (lo : ∀ i, 0 ≤ coeff i) (hi : ∀ i, 3 * coeff i ≤ M)

noncomputable def correction : Metric.Correction α where
  M := M
  g X := coeff (rank o G X)
  positive := positive
  symm X := congrArg coeff (rank_opposite o G X)
  lo _ := lo _
  hi _ := hi _

theorem invariant (σ : Perm α) (hσ : G σ) (X : Mask α) :
    (correction o G M coeff positive lo hi).g (move σ X) =
    (correction o G M coeff positive lo hi).g X :=
  congrArg coeff (rank_move o G X (show Word G σ from Word.next Word.empty hσ))

end FP.Table.Lookup
