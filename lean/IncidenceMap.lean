import Uniform

/-! Semantics of the incidence calculations on bit masks. -/
namespace FP.Uniform.Incidence
open Finset
variable {α : Type} {n : ℕ} (ι : α ≃ Fin n)

theorem represent_bits (T : Finset α) :
    ∃ m : ℕ, ∀ i, m.testBit i = true ↔ ∃ x ∈ T, (ι x).val = i := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x T hx ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨(2^(ι x).val) ||| m,?_⟩
    intro i
    simp [Nat.testBit_or,Nat.testBit_two_pow,hm]

noncomputable def code (T : Finset α) := (represent_bits ι T).choose

theorem bits_code (T : Finset α) (i : ℕ) :
    (code ι T).testBit i = true ↔ ∃ x ∈ T, (ι x).val = i := (represent_bits ι T).choose_spec i

theorem code_mem (T : Finset α) (x : α) :
    (code ι T).testBit (ι x).val = true ↔ x ∈ T := by
  rw [bits_code]
  constructor
  · rintro ⟨y,hy,h⟩
    rwa [← ι.injective (Fin.ext h)]
  · exact fun h => ⟨x,h,rfl⟩

theorem high (T : Finset α) {i : ℕ} (hi : n ≤ i) :
    (code ι T).testBit i = false := by
  by_contra! h
  obtain ⟨x,_,hx⟩ := (bits_code ι T i).mp (by simpa using h)
  have := (ι x).isLt
  omega

theorem code_inj : Function.Injective (code ι) := by
  intro A B h
  ext x
  rw [← code_mem ι A,← code_mem ι B,h]

theorem code_empty : code ι ∅ = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff]; simp [bits_code]

theorem code_zero (T : Finset α) : code ι T = 0 ↔ T = ∅ := by
  rw [← code_empty ι,(code_inj ι).eq_iff]

theorem code_hit (T : Finset α) : (code ι T != 0) = true ↔ T.Nonempty := by
  simp [code_zero,Finset.nonempty_iff_ne_empty]

theorem code_pop (T : Finset α) :
    ((List.range n).filter fun i => (code ι T).testBit i).length = T.card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _),List.toFinset_filter]
  symm
  apply card_bij (fun x _ => (ι x).val)
  · intro x hx
    simp [code_mem,hx]
  · exact fun _ _ _ _ h => ι.injective (Fin.ext h)
  · intro i hi
    obtain ⟨x,hx,he⟩ := (bits_code ι T i).mp (mem_filter.mp hi).2
    exact ⟨x,hx,he⟩

variable [DecidableEq α]

theorem code_and (A B : Finset α) :
    code ι (A ∩ B) = code ι A &&& code ι B := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < n
  · obtain ⟨x,hx⟩ := ι.surjective ⟨i,hi⟩
    have hv : (ι x).val = i := congrArg Fin.val hx
    rw [← hv]
    rw [Bool.eq_iff_iff]; simp only [code_mem,mem_inter,Bool.and_eq_true]
  · simp [high ι _ (le_of_not_gt hi)]

theorem code_or (A B : Finset α) :
    code ι (A ∪ B) = code ι A ||| code ι B := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  rw [Bool.eq_iff_iff]; simp [bits_code,or_and_right,exists_or]

theorem code_sub (A B : Finset α) :
    (code ι A &&& code ι B == code ι A) = true ↔ A ⊆ B := by
  rw [beq_iff_eq,← code_and,(code_inj ι).eq_iff,inter_eq_left]

theorem code_diff (A B : Finset α) (hs : B ⊆ A) :
    code ι (A \ B) = code ι A ^^^ code ι B := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hi : i < n
  · obtain ⟨x,hx⟩ := ι.surjective ⟨i,hi⟩
    have hv : (ι x).val = i := congrArg Fin.val hx
    rw [← hv]
    have bit (S : Finset α) : (code ι S).testBit (ι x).val = decide (x ∈ S) := by
      rw [Bool.eq_iff_iff]; simp [code_mem]
    by_cases h : x ∈ B
    · simp [bit,h,hs h]
    · simp [bit,h]
  · simp [high ι _ (le_of_not_gt hi)]

variable [Fintype α]

omit [DecidableEq α] in
theorem code_all : code ι univ = 2^n-1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff,bits_code,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  constructor
  · rintro ⟨x,_,rfl⟩
    exact (ι x).isLt
  · intro hi
    obtain ⟨x,hx⟩ := ι.surjective ⟨i,hi⟩
    exact ⟨x,mem_univ _,congrArg Fin.val hx⟩

theorem code_compl (A : Finset α) : code ι Aᶜ = (2^n-1) ^^^ code ι A := by
  rw [← code_all ι,← code_diff _ _ _ (subset_univ _)]
  congr 1

end FP.Uniform.Incidence
