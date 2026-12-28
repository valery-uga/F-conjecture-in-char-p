import IncidenceBridge
import Incidence5
import IncidencePieces

namespace FP.Uniform.Incidence
open Finset Ties FP.Uniform.Odd Blocks

theorem no_dups (X : List ℕ) (he : X.length ≤ X.toFinset.card) : X.Nodup := by
  induction X with
  | nil => simp
  | cons x X ih =>
    rw [List.toFinset_cons,List.length_cons] at he
    have hx : x ∉ X.toFinset := by
      intro hv
      rw [insert_eq_of_mem hv] at he
      have := X.toFinset_card_le
      omega
    rw [card_insert_of_notMem hx] at he
    exact List.nodup_cons.mpr ⟨by simpa using hx,ih (by omega)⟩

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "V" => Label F
local notation "v₀" => base F false

omit [Field F] [Fintype F] [DecidableEq F] in
theorem count_filter (idx : V ≃ Fin 36) (X : List ℕ) (A : Finset (Finset V))
    (he : X.length = A.card) (hs : ∀ T ∈ A, code idx T ∈ X)
    (p : Finset V → Prop) [DecidablePred p] (b : ℕ → Bool)
    (hp : ∀ T, p T ↔ b (code idx T)) :
    (A.filter p).card = (X.filter b).length := by
  have hsub : A.image (code idx) ⊆ X.toFinset := by
    intro i hi
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hi
    exact List.mem_toFinset.mpr (hs T hT)
  have hcard := card_image_of_injective A (code_inj idx)
  have hle := card_le_card hsub
  have hh := List.toFinset_card_le X
  have eq := eq_of_subset_of_card_le hsub (by omega)
  rw [← List.toFinset_card_of_nodup ((no_dups X (by omega)).filter b),
    List.toFinset_filter,← eq,← card_image_of_injective _ (code_inj idx)]
  congr 1
  ext x
  simp [hp]
  constructor
  · rintro ⟨T,⟨hT,ht⟩,rfl⟩
    exact ⟨⟨T,hT,rfl⟩,ht⟩
  · rintro ⟨⟨T,hT,rfl⟩,ht⟩
    exact ⟨T,⟨hT,ht⟩,rfl⟩

variable {idx : Label F ≃ Fin 36}
abbrev Table17 (ι : Label F ≃ Fin 36) := Encoded ι z17 w17 m17 E17 K17

theorem plane (h : Table17 idx) :
    P17 = side idx v₀ P ∧ Q17 = side idx v₀ Q ∧ S17 = side idx v₀ S := by
  unfold P17 Q17 S17
  rw [cellP,cellQ,cellS,h.first,h.last,h.full]
  exact ⟨rfl,rfl,rfl⟩

theorem C4_of_table (h : Table17 idx) (hl : ∀ T ∈ L F, code idx T ∈ L17) :
    C4 v₀ := by
  have part : ∀ (p : State → Bool) (pc : ℕ), pc = side idx v₀ p →
      check4 pc L17 → C4side v₀ p := by
    intro p pc hp hv
    unfold check4 at hv
    obtain ⟨ha,hb⟩ := (Bool.and_eq_true _ _).mp hv
    have ht (T : Finset V) (hm : T ∈ exList v₀) :=
      List.all_eq_true.mp ha _ (code_bad h hm)
    refine ⟨?_,?_,?_,?_⟩
    · intro T hm
      have hx := (Bool.and_eq_true _ _).mp (ht T hm) |>.1
      rw [hp,← side_mem,population] at hx
      exact eq_of_beq hx
    · intro T hm U hu hne
      have hx := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp (ht T hm)).2 _ (code_bad h hu)
      simp only [Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,bne_iff_ne] at hx
      have hl' := (hx.resolve_left ((code_inj idx).ne hne)).1
      rw [hp,← side_mem,← side_mem] at hl'
      exact fun he => hl' (congrArg _ he)
    · intro T hm U hu W hw h1 h2 h3
      have hx := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp (ht T hm)).2 _ (code_bad h hu)
      simp only [Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true] at hx
      have hh := List.all_eq_true.mp (hx.resolve_left ((code_inj idx).ne h1)).2 _ (code_bad h hw)
      have he : (code idx T ||| code idx U ||| code idx W) &&& pc =
          code idx (unionTwo v₀ p T U ∪ traceOn v₀ p W) := by
        rw [hp,code_or,code_union,side_mem]
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [Nat.testBit_and,Nat.testBit_or]
        cases (side idx v₀ p).testBit i <;> simp
      rw [he,population] at hh
      simpa [(code_inj idx).ne h2,(code_inj idx).ne h3] using hh
    · intro T hT he
      have hx := List.all_eq_true.mp hb _ (hl T hT)
      have hm : missed z17 w17 (z17 &&& w17) (code idx T) = true := by
        rw [h.first,h.last,← cellR,miss_code]
        exact he
      rw [hm,hp,← side_mem,population] at hx
      exact (show (traceOn v₀ p T).card = 5 by simpa using ((Bool.and_eq_true _ _).mp hx).2).ge
  obtain ⟨hp,hq⟩ := (Bool.and_eq_true _ _).mp c4
  refine ⟨?_,part _ _ (plane h).1 hp,part _ _ (plane h).2.1 hq⟩
  intro T ht hv
  have hh := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hp).2 _ (hl T ht)
  have h' := ((Bool.and_eq_true _ _).mp hh).1
  rw [(plane h).2.2,h.first,h.last,miss_code,hv] at h'
  simpa using h'

theorem collections (h : Table17 idx) (A : Finset (Finset V)) (X : List ℕ)
    (he : X.length = A.card) (hs : ∀ T ∈ A, code idx T ∈ X)
    (J : Finset V) (hj : J ⊆ traceOn v₀ P univ) :
    colsA v₀ A J = columnA (code idx J) X ∧ colsB v₀ A J = columnB (code idx J) X := by
  constructor
  · apply count_filter idx X A he hs
    intro T
    rw [(plane h).2.2,side,← code_or,code_sub]
  · apply count_filter idx X A he hs
    intro T
    have heq : (T.filter fun x => !(v₀ x).w) ⊆ traceOn v₀ P univ \ J ↔
        T ⊆ traceOn v₀ State.w univ ∪ (traceOn v₀ P univ \ J) := by
      simp only [subset_iff,mem_filter,mem_union,traceOn,mem_univ,true_and]
      constructor
      · intro hx x ht
        cases h' : (v₀ x).w
        · exact Or.inr (hx ⟨ht,by simp [h']⟩)
        · exact Or.inl rfl
      · intro hx x ht
        exact (hx ht.1).resolve_left (by simpa using ht.2)
    rw [heq,Bool.and_eq_true,h.last,side_cross,(plane h).1,side,side,← code_diff _ _ _ hj,
      ← code_or,code_sub]

set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
theorem table_sizes : E17.length = 612 ∧ L17.length = 4896 := by decide +kernel

theorem double_entry (h : Table17 idx) (T U : Finset V) (ht : T ∈ exList v₀)
    (hu : U ∈ exList v₀) (he : code idx T < code idx U) (hj : (unionTwo v₀ P T U).card = 4) :
    code idx (unionTwo v₀ P T U) ∈ doubles := by
  apply List.mem_flatMap.mpr
  refine ⟨code idx T,code_bad h ht,List.mem_filterMap.mpr ⟨code idx U,code_bad h hu,?_⟩⟩
  simp only [(plane h).1,← code_union,population,hj,he,decide_true,Bool.true_and]
  rfl

theorem proof17 (hF : ringChar F ≠ 2) (ho : Fintype.card F = 17)
    (idx : V ≃ Fin 36) (h : Table17 idx)
    (hl : ∀ T ∈ L F, code idx T ∈ L17)
    (hp : (pieces (firstBlock F)).card = firstPieces.length) :
    residual17 F := by
  rw [pieces_count] at hp
  obtain ⟨h₁,h₂⟩ := code_common h common17
  refine ⟨hp,h₁,h₂,C4_of_table h hl,?_⟩
  intro T ht U hu hne
  dsimp only
  intro hj
  have hm : code idx (unionTwo v₀ P T U) ∈ doubles := by
    rcases lt_or_gt_of_ne ((code_inj idx).ne hne) with hv|hv
    · exact double_entry h T U ht hu hv hj
    · have hs : unionTwo v₀ P T U = unionTwo v₀ P U T := union_comm _ _
      rw [hs] at hj ⊢
      exact double_entry h U T hu ht hv hj
  have hs : unionTwo v₀ P T U ⊆ traceOn v₀ P univ := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_union.mp hx).elim
      (fun h' => (mem_filter.mp h').2) (fun h' => (mem_filter.mp h').2)⟩
  have he : E17.length = (E F).card := by rw [table_sizes.1,(size_EK hF ho.ge).1,ho]
  have hL : L17.length = (L F).card := by rw [table_sizes.2,size_L hF ho,hp]
  obtain ⟨ea,eb⟩ := collections h (E F) E17 he h.e _ hs
  obtain ⟨la,lb⟩ := collections h (L F) L17 hL hl _ hs
  have hh := List.all_eq_true.mp c5 _ hm
  simp only [check5,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hh
  rw [ea,eb,la,lb]
  rcases hh with ⟨⟨a,b⟩,⟨c,d⟩|⟨c,d⟩⟩
  · exact Or.inl ⟨a,c,b,d⟩
  · exact Or.inr ⟨a,c,b,d⟩

#print axioms proof17
#print axioms proof25
end FP.Uniform.Incidence
