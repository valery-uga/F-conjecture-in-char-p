import IncidenceCatalog
import IncidenceUpper

/-! Every catalog entry represents an actual member of the corresponding L
family. The exhaustive count at the first block and transitivity of the signed
block action then give equality at every block. -/
namespace FP.Uniform.Incidence
open Finset FP.Uniform.Odd Blocks

theorem no_repetitions (X : List ℕ) : distinct X = true ↔ X.Nodup := by
  induction X with
  | nil => simp [distinct]
  | cons x X ih => simp [distinct,ih]

theorem select_row {R : List ℕ} {A : List (List ℕ)}
    (hh : List.Forall₂ (fun r X => validList r X = true) R A)
    (r : ℕ) (hr : r ∈ R) : ∃ X ∈ A, validList r X = true := by
  induction hh with
  | nil => exact False.elim (List.not_mem_nil hr)
  | cons h _ ih =>
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨_,List.mem_cons_self,h⟩
    · obtain ⟨X,hx,hv⟩ := ih hr
      exact ⟨X,List.mem_cons_of_mem _ hx,hv⟩

variable {α : Type} [Fintype α] (ι : α ≃ Fin 36)

theorem decoding (H : Finset α) (t : ℕ) (ht : (t &&& code ι H == t) = true) :
    ∃ T : Finset α, code ι T = t := by
  let T := univ.filter fun y => t.testBit (ι y).val
  refine ⟨T,?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 36
  · obtain ⟨x,hx⟩ := ι.surjective ⟨i,hi⟩
    have hv : (ι x).val = i := congrArg Fin.val hx
    rw [← hv,Bool.eq_iff_iff,code_mem]
    simp [T]
  · rw [high ι T (le_of_not_gt hi),← eq_of_beq ht,Nat.testBit_and,high ι H (le_of_not_gt hi)]
    simp

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "V" => Label F
variable {idx : Label F ≃ Fin 36}

theorem valid_member (hF : ringChar F ≠ 2) (ho : Fintype.card F = 17)
    (hl : Layout idx rows17 z17 w17 m17) (i : V) (t : ℕ)
    (ht : validPiece (code idx (signedBlock i)) t) :
    t ∈ (pieces i).image (code idx) := by
  simp only [validPiece,Bool.and_eq_true] at ht
  obtain ⟨T,rfl⟩ := decoding idx (signedBlock i) t ht.1.1
  obtain ⟨⟨hs,hc⟩,hg⟩ := ht
  have hs := (code_sub idx _ _).mp hs
  rw [← code_diff _ _ _ hs,population,beq_iff_eq] at hc
  rw [← code_diff _ _ _ hs] at hg
  refine mem_image.mpr ⟨T,?_,rfl⟩
  unfold pieces
  refine mem_image.mpr ⟨signedBlock i \ T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset,
    hc⟩,?_⟩,Finset.sdiff_sdiff_eq_self hs⟩
  exact (histogram_test hF ho hl i _ hc).mpr hg

theorem catalog_matches (hF : ringChar F ≠ 2) (ho : Fintype.card F = 17)
    (hl : Layout idx rows17 z17 w17 m17) (i : V) :
    (pieces i).card = 136 ∧ ∀ T ∈ pieces i, code idx T ∈ L17 := by
  obtain ⟨X,hx,hv⟩ := select_row catalog_ok _ (sign_member hl i)
  simp only [validList,Bool.and_eq_true,no_repetitions] at hv
  have hlx : X.toFinset.card = 136 := by
    rw [List.toFinset_card_of_nodup hv.1.2,eq_of_beq hv.1.1]
  have hh : X.toFinset ⊆ (pieces i).image (code idx) := by
    intro t ht
    exact valid_member hF ho hl i t (List.all_eq_true.mp hv.2 t (List.mem_toFinset.mp ht))
  have hi := card_image_of_injective (pieces i) (code_inj idx)
  have he : X.toFinset = (pieces i).image (code idx) := by
    apply eq_of_subset_of_card_le hh
    rw [hi,hlx,piece_count hF ho.ge i]
    exact upper_first hF ho hl
  constructor
  · rw [← hi,← he,hlx]
  · intro T ht
    apply List.mem_flatten.mpr
    refine ⟨X,hx,List.mem_toFinset.mp ?_⟩
    rw [he]
    exact mem_image_of_mem _ ht

end FP.Uniform.Incidence
