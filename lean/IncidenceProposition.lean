import IncidenceCounts
namespace FP.Uniform.Incidence
open Finset Ties FP.Uniform.Odd Blocks

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "V" => Label F
local notation "v₀" => base F false
variable {σ : Label F ≃ Label F} {v w : Label F → State}

theorem ex_card (hs : stable σ (E F)) (h : aligned σ v w) :
    (exList v).card = (exList w).card := by
  apply filter_card hs
  intro T
  rw [mapped_hits h]

theorem doubles_card (hs : stable σ (E F)) (h : aligned σ v w) (p : State → Bool) :
    (doubleSets v p).card = (doubleSets w p).card := by
  have move {T : Finset V} (ht : T ∈ exList v) : T.map σ.toEmbedding ∈ exList w := by
    obtain ⟨he,hx⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hs _ he,by rw [mapped_hits h]; exact hx⟩
  apply card_bij (fun J _ => J.map σ.toEmbedding)
  · intro J hj
    obtain ⟨hc,T,ht,U,hu,hne,rfl⟩ := (doubleSets_mem _ _ _).mp hj
    exact (doubleSets_mem _ _ _).mpr ⟨by rw [card_map,hc],_,move ht,_,move hu,
      (map_injective _).ne hne,(mapped_union h _ _ _).symm⟩
  · exact fun _ _ _ _ he => map_injective _ he
  · intro J hj
    obtain ⟨hc,T,ht,U,hu,hne,rfl⟩ := (doubleSets_mem _ _ _).mp hj
    obtain ⟨A,ha,rfl⟩ := pre_ex hs h ht
    obtain ⟨B,hb,rfl⟩ := pre_ex hs h hu
    rw [mapped_union h,card_map] at hc
    exact ⟨_,(doubleSets_mem _ _ _).mpr ⟨hc,A,ha,B,hb,fun he => hne (by rw [he]),rfl⟩,
      (mapped_union h _ _ _).symm⟩

theorem S_eq_K {i j : V} (hij : i.1 ≠ j.1) : traceOn (ec i j false) S univ ∈ K F := by
  apply (K_def _).mpr
  refine ⟨i,j,hij,?_⟩
  ext x
  simp [traceOn,S,ec,pairState,sideAt,Blocks.center,mask]

abbrev ExactSide (v : V → State) (p : State → Bool) :=
  (doubleSets v p).card = 24 ∧
    ∀ T ∈ L F, Ties.exceptional (hits v T) → (traceOn v p T).card = 5

theorem move_side (hs : stable σ (E F)) (hl : stable σ (L F)) (h : aligned σ v w)
    (p : State → Bool) (hc : ExactSide v p) : ExactSide w p := by
  refine ⟨(doubles_card hs h p).symm.trans hc.1,?_⟩
  intro T ht
  obtain ⟨A,ha,rfl⟩ := transport hl ht
  rw [mapped_hits h,mapped_trace h,card_map]
  exact hc.2 A ha

theorem counts17 (hF : ringChar F ≠ 2) (ho : Fintype.card F = 17) :
    (exList v₀).card = 12 ∧ ExactSide v₀ P ∧ ExactSide v₀ Q := by
  obtain ⟨idx,hl⟩ := numbering17 hF ho
  have ht : Table17 idx := layout_encoded hF idx hl
  have he : E17.length = (E F).card := by rw [table_sizes.1,(size_EK hF ho.ge).1,ho]
  obtain ⟨hbad,hcount⟩ := codes_exceptional ht he
  have part : ∀ (p : State → Bool) (pc : ℕ), pc = side idx v₀ p → check4 pc L17 →
      (doubleCodes pc).length = 24 → distinct (doubleCodes pc) → ExactSide v₀ p := by
    intro p pc hp hv hn hd
    constructor
    · rw [← card_image_of_injective _ (code_inj idx),doubleSets_code ht hbad p pc hp,
        List.toFinset_card_of_nodup ((no_repetitions _).mp hd),hn]
    · intro T hT hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hT
      have hL := (catalog_matches hF ho hl i).2 T hi
      have hh := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hv).2 _ hL
      have hm : missed z17 w17 (z17 &&& w17) (code idx T) = true := by
        rw [ht.first,ht.last,← cellR,miss_code]
        exact hx
      rw [hm,hp,← side_mem,population] at hh
      simpa using ((Bool.and_eq_true _ _).mp hh).2
  obtain ⟨_,_,hp,hp',hq,hq'⟩ := explicit_counts
  obtain ⟨h₁,h₂⟩ := (Bool.and_eq_true _ _).mp c4
  exact ⟨hcount.trans Incidence.exceptional.1,part _ _ (plane ht).1 h₁ hp hp',
    part _ _ (plane ht).2.1 h₂ hq hq'⟩

theorem proposition_8_19_17 (hF : ringChar F ≠ 2) (ho : Fintype.card F = 17) :
    Check17 F ∧ (E F).card = 612 ∧
    scale (weighted F (L F)) (weight 100000000) = 183746885511 ∧
    ∀ i j : V, i.1 ≠ j.1 →
      let u := ec i j false
      traceOn u S univ ∈ K F ∧ (exList u).card = 12 ∧ ExactSide u P ∧ ExactSide u Q := by
  have hc := all17 hF ho
  have he : (E F).card = 612 := by rw [(size_EK hF ho.ge).1,ho]
  refine ⟨hc,he,scale17 _ _ _ _ _ (family_17 hF ho) he hc.1 hc.2.1,?_⟩
  intro i j hij
  obtain ⟨σ,hs,hi,hj⟩ := normalize_blocks hF hij
  have hE := stable_E hF ho.ge hs
  have hL := stable_L hF ho.ge hs
  have ha := ec_aligned hi hj false
  obtain ⟨hx,hp,hq⟩ := counts17 hF ho
  exact ⟨S_eq_K hij,(ex_card hE ha).symm.trans hx,move_side hE hL ha P hp,move_side hE hL ha Q hq⟩

theorem proposition_8_19_25 (hF : ringChar F ≠ 2) (ho : Fintype.card F = 25) :
    Check25 F ∧ (E F).card = 1300 ∧ scale (weighted F ∅) (weight 4000) = 15611703 ∧
    ∀ i j : V, i.1 ≠ j.1 →
      traceOn (ec i j false) S univ ∈ K F ∧ (exList (ec i j false)).card = 12 := by
  have hc := all25 hF ho
  have hq : 17 ≤ Fintype.card F := by omega
  have he : (E F).card = 1300 := by rw [(size_EK hF hq).1,ho]
  refine ⟨hc,he,scale25 _ _ _ _ (family_25 hF) he hc.1,?_⟩
  intro i j hij
  obtain ⟨σ,hs,hi,hj⟩ := normalize_blocks hF hij
  have ha := ec_aligned hi hj false
  obtain ⟨idx,hl⟩ := numbering25 hF ho
  have ht := layout_encoded hF idx hl
  have hx := (codes_exceptional ht (explicit_counts.1.trans he.symm)).2
  exact ⟨S_eq_K hij,(ex_card (stable_E hF hq hs) ha).symm.trans (hx.trans explicit_counts.2.1)⟩

#print axioms proposition_8_19_17
#print axioms proposition_8_19_25
end FP.Uniform.Incidence
