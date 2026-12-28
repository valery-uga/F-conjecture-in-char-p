import IncidenceHistogram

/-! Exhaustiveness of the scan of the four-element subsets of a signed block.
No uniqueness hypothesis on the list produced by the scan is needed here. -/
namespace FP.Uniform.Incidence
open Finset FP.Uniform.Odd Blocks

variable {α : Type} (ι : α ≃ Fin 36)

theorem single_code (x : α) : code ι {x} = 1 <<< (ι x).val := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff]
  simp [bits_code,Nat.shiftLeft_eq,Nat.testBit_two_pow]

theorem choose_covers [DecidableEq α] (xs : List ℕ) (J : Finset α)
    (h : ∀ x ∈ J, code ι {x} ∈ xs) : code ι J ∈ chooseBits J.card xs := by
  induction xs generalizing J with
  | nil =>
    have he : J = ∅ := by
      ext x
      simp only [notMem_empty,iff_false]
      exact fun hx => List.not_mem_nil (h x hx)
    subst J
    simp [chooseBits,code_empty]
  | cons t xs ih =>
    by_cases hj : J = ∅
    · subst J
      simp [chooseBits,code_empty]
    have hh := Finset.card_pos.mpr (nonempty_iff_ne_empty.mpr hj)
    obtain ⟨k,hk⟩ : ∃ k, J.card = k+1 := ⟨J.card-1,by omega⟩
    rw [hk,chooseBits,List.mem_append]
    by_cases ht : ∃ x ∈ J, code ι {x} = t
    · obtain ⟨x,hx,rfl⟩ := ht
      left
      apply List.mem_map.mpr
      refine ⟨code ι (J.erase x), ?_, ?_⟩
      · have hmem : ∀ y ∈ J.erase x, code ι {y} ∈ xs := by
          intro y hy
          obtain ⟨hn,hy⟩ := mem_erase.mp hy
          apply (List.mem_cons.mp (h y hy)).resolve_left
          exact fun he => hn (singleton_inj.mp (code_inj ι he))
        have hu := ih _ hmem
        rwa [card_erase_of_mem hx,hk,Nat.add_sub_cancel] at hu
      · rw [← code_or,union_comm,singleton_union,insert_erase hx]
    · right
      rw [← hk]
      apply ih
      intro x hx
      exact (List.mem_cons.mp (h x hx)).resolve_left fun he => ht ⟨x,hx,he⟩

theorem cover_bits [DecidableEq α] (H J : Finset α) (hs : J ⊆ H) (hc : J.card = 4) :
    code ι J ∈ chooseBits 4 (bits (code ι H)) := by
  rw [← hc]
  apply choose_covers
  intro x hx
  exact List.mem_map.mpr ⟨(ι x).val,List.mem_filter.mpr ⟨List.mem_range.mpr (ι x).isLt,
    (code_mem ι H x).mpr (hs hx)⟩,(single_code ι x).symm⟩

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "V" => Label F

theorem piece_sub {i : V} {T : Finset V} (ht : T ∈ pieces i) : T ⊆ signedBlock i := by
  unfold pieces at ht
  obtain ⟨J,_,rfl⟩ := mem_image.mp ht
  exact sdiff_subset

theorem upper_first (hF : ringChar F ≠ 2) (ho : Fintype.card F = 17)
    {idx : V ≃ Fin 36} (hl : Layout idx rows17 z17 w17 m17) :
    (pieces (firstBlock F)).card ≤ 136 := by
  let i := firstBlock F
  let H := signedBlock i
  apply le_trans _ ((List.toFinset_card_le firstPieces).trans_eq pieces_count)
  apply card_le_card_of_injOn (fun T => code idx (H \ T))
  · intro T ht
    unfold pieces at ht
    obtain ⟨J,hj,rfl⟩ := mem_image.mp ht
    obtain ⟨hm,hg⟩ := mem_filter.mp hj
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hm
    change code idx (H \ (H \ J)) ∈ firstPieces.toFinset
    rw [Finset.sdiff_sdiff_eq_self hs,List.mem_toFinset,firstPieces,hl.first]
    exact List.mem_filter.mpr ⟨cover_bits idx H J hs hc,(histogram_test hF ho hl i J hc).mp hg⟩
  · intro T ht U hu he
    have hh : H \ T = H \ U := code_inj idx he
    calc
      T = H \ (H \ T) := (Finset.sdiff_sdiff_eq_self (piece_sub ht)).symm
      _ = H \ (H \ U) := by rw [hh]
      _ = U := Finset.sdiff_sdiff_eq_self (piece_sub hu)

end FP.Uniform.Incidence
