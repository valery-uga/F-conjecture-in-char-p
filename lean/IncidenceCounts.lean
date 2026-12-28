import IncidenceFinal

/-! Exact counts in Proposition 8.19, including the assertions stronger than
the bounds used in the F-inequality argument. -/
namespace FP.Uniform.Incidence
open Finset Ties FP.Uniform.Odd Blocks

def doubleCodes (p : ℕ) : List ℕ :=
  bad17.flatMap fun e => bad17.filterMap fun f =>
    let j := (e ||| f) &&& p
    if e < f && pop 36 j == 4 then some j else none

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem explicit_counts :
    E25.length = 1300 ∧ (E25.filter (missed z25 w25 (z25 &&& w25))).length = 12 ∧
    (doubleCodes P17).length = 24 ∧ distinct (doubleCodes P17) ∧
    (doubleCodes Q17).length = 24 ∧ distinct (doubleCodes Q17) := by decide +kernel

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "V" => Label F
local notation "v₀" => base F false

theorem codes_exceptional {n : ℕ} {idx : V ≃ Fin n} {z w m : ℕ} {es ks : List ℕ}
    (h : Encoded idx z w m es ks) (he : es.length = (E F).card) :
    (exList v₀).image (code idx) = (es.filter (missed z w (z &&& w))).toFinset ∧
      (exList v₀).card = (es.filter (missed z w (z &&& w))).length := by
  have hsub : (E F).image (code idx) ⊆ es.toFinset := by
    intro i hi
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hi
    exact List.mem_toFinset.mpr (h.e T hT)
  have hcard := card_image_of_injective (E F) (code_inj idx)
  have hle := card_le_card hsub
  have hh := List.toFinset_card_le es
  have eq := eq_of_subset_of_card_le hsub (by omega)
  have hm : (exList v₀).image (code idx) = (es.filter (missed z w (z &&& w))).toFinset := by
    rw [List.toFinset_filter,← eq]
    ext x
    constructor
    · intro hx
      obtain ⟨T,hT,rfl⟩ := mem_image.mp hx
      obtain ⟨ht,hx⟩ := mem_filter.mp hT
      refine mem_filter.mpr ⟨mem_image_of_mem _ ht,?_⟩
      rw [h.first,h.last,← cellR,miss_code]
      exact hx
    · intro hx
      obtain ⟨ht,hx⟩ := mem_filter.mp hx
      obtain ⟨T,hT,rfl⟩ := mem_image.mp ht
      rw [h.first,h.last,← cellR,miss_code] at hx
      exact mem_image.mpr ⟨T,mem_filter.mpr ⟨hT,hx⟩,rfl⟩
  refine ⟨hm,?_⟩
  rw [← card_image_of_injective _ (code_inj idx),hm,
    List.toFinset_card_of_nodup ((no_dups es (by omega)).filter _)]

def doubleSets (v : V → State) (p : State → Bool) : Finset (Finset V) :=
  (((exList v ×ˢ exList v).filter fun u => u.1 ≠ u.2).image
    (fun u => unionTwo v p u.1 u.2)).filter fun J => J.card = 4

theorem doubleSets_mem (v : V → State) (p : State → Bool) (J : Finset V) :
    J ∈ doubleSets v p ↔ J.card = 4 ∧
      ∃ T ∈ exList v, ∃ U ∈ exList v, T ≠ U ∧ J = unionTwo v p T U := by
  simp only [doubleSets,mem_filter,mem_image,Prod.exists,mem_product]
  constructor
  · rintro ⟨⟨T,U,⟨⟨ht,hu⟩,hne⟩,rfl⟩,hj⟩
    exact ⟨hj,T,ht,U,hu,hne,rfl⟩
  · rintro ⟨hj,T,ht,U,hu,hne,rfl⟩
    exact ⟨⟨T,U,⟨⟨ht,hu⟩,hne⟩,rfl⟩,hj⟩

theorem doubleCodes_mem (pc j : ℕ) :
    j ∈ doubleCodes pc ↔ pop 36 j = 4 ∧
      ∃ t ∈ bad17, ∃ u ∈ bad17, t < u ∧ j = ((t ||| u) &&& pc) := by
  simp only [doubleCodes,List.mem_flatMap,List.mem_filterMap]
  constructor
  · rintro ⟨t,ht,u,hu,h⟩
    split at h
    · rename_i hc
      obtain ⟨hlt,hp⟩ := (Bool.and_eq_true _ _).mp hc
      obtain rfl := Option.some.inj h
      exact ⟨eq_of_beq hp,t,ht,u,hu,of_decide_eq_true hlt,rfl⟩
    · contradiction
  · rintro ⟨hj,t,ht,u,hu,hlt,rfl⟩
    exact ⟨t,ht,u,hu,by simp [hlt,hj]⟩

theorem doubleSets_code {idx : V ≃ Fin 36} (h : Table17 idx)
    (hbad : (exList v₀).image (code idx) = bad17.toFinset)
    (p : State → Bool) (pc : ℕ) (hp : pc = side idx v₀ p) :
    (doubleSets v₀ p).image (code idx) = (doubleCodes pc).toFinset := by
  ext j
  rw [List.mem_toFinset,doubleCodes_mem]
  constructor
  · intro hj
    obtain ⟨J,hJ,rfl⟩ := mem_image.mp hj
    obtain ⟨hc,T,ht,U,hu,hne,rfl⟩ := (doubleSets_mem _ _ _).mp hJ
    rw [population]
    refine ⟨hc,?_⟩
    rcases lt_or_gt_of_ne ((code_inj idx).ne hne) with he|he
    · exact ⟨_,code_bad h ht,_,code_bad h hu,he,by rw [code_union,hp]⟩
    · exact ⟨_,code_bad h hu,_,code_bad h ht,he,by rw [code_union,hp,Nat.or_comm]⟩
  · rintro ⟨hj,t,ht,u,hu,hlt,rfl⟩
    have pick (x : ℕ) (hx : x ∈ bad17) : ∃ T ∈ exList v₀, code idx T = x := by
      apply mem_image.mp
      rw [hbad]
      exact List.mem_toFinset.mpr hx
    obtain ⟨T,hT,rfl⟩ := pick t ht
    obtain ⟨U,hU,rfl⟩ := pick u hu
    rw [hp,← code_union,population] at hj
    rw [hp,← code_union]
    apply mem_image_of_mem
    exact (doubleSets_mem _ _ _).mpr
      ⟨hj,T,hT,U,hU,fun he => hlt.ne (congrArg _ he),rfl⟩

end FP.Uniform.Incidence
