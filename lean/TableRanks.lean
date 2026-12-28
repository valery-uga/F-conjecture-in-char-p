import TableEntries

/-! From the code order only the first three bit positions are needed
to identify the four smallest orbits. One block rank remains to check. -/
namespace FP.Table.Lookup
open Ties Uniform Uniform.Odd Blocks Finset Moves
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "V" => Label F
local notation "q" => Fintype.card F

variable (o : Packing (Label F))

structure FirstBits : Prop where
  bit0 : o.code (mask {(some 0,true)}) = 1
  bit1 : o.code (mask {(some 0,false)}) = 2
  bit2 : o.code (mask {(some 1,true)}) = 4

theorem first_empty : first o Gen (mask ∅) = 0 := by
  have hd := o.disjoint (mask ∅) (mask ∅) (by intro x; simp [mask])
  have hj : join (mask (∅ : Finset V)) (mask ∅) = mask ∅ := by funext; simp [join,mask]
  rw [hj] at hd
  have hh := minimal o Gen (mask ∅) Word.empty
  rw [move_id,score] at hh
  omega

theorem first_single (hF : ringChar F ≠ 2) (hb : FirstBits o) (x : V) :
    first o Gen (mask {x}) ≤ 1 := by
  have step (y : V) : first o Gen (mask {y}) = first o Gen (mask {(none,true)}) := by
    obtain ⟨σ,hw,rfl,_⟩ := one_label hF y
    rw [←single_mask,first_move o Gen _ hw]
  rw [step,←step (some 0,true)]
  have hh := minimal o Gen (mask {(some 0,true)}) Word.empty
  rw [move_id,score,hb.bit0] at hh
  omega

omit [Field F] [Fintype F] in
theorem code_pair (x y : V) (hne : x ≠ y) :
    o.code (mask {x,y}) = o.code (mask {x}) + o.code (mask {y}) := by
  have hj : mask ({x,y} : Finset V) = join (mask {x}) (mask {y}) := by
    funext z
    by_cases h : z = x <;> simp [mask,join,h]
  rw [hj]
  apply o.disjoint
  intro z
  simp [mask]
  exact fun h₁ h₂ => hne (h₁.symm.trans h₂)

theorem first_pair (hF : ringChar F ≠ 2) (hb : FirstBits o) :
    first o Gen (mask {(none,true),(none,false)}) ≤ 3 := by
  obtain ⟨σ,hw,hx,hs⟩ := one_label hF (some 0,true)
  have hy : σ (none,false) = (some 0,false) := by
    refine Prod.ext hs ?_
    have hne : (σ (none,false)).2 ≠ true := by
      intro he
      have hh := σ.injective ((Prod.ext hs he).trans hx.symm)
      simp at hh
    simpa using hne
  rw [←first_move o Gen _ hw,pair_mask,hx,hy]
  have hh := minimal o Gen (mask {(some 0,true),(some 0,false)}) Word.empty
  rw [move_id,score,code_pair o _ _ (by simp),hb.bit0,hb.bit1] at hh
  omega

theorem first_distinct (hF : ringChar F ≠ 2) (hb : FirstBits o) :
    first o Gen (mask {(none,true),(some 0,true)}) ≤ 5 := by
  obtain ⟨σ,hw,hx,hy⟩ := two_labels hF (some 0,true) (some 1,true) (by simp)
  rw [←first_move o Gen _ hw,pair_mask,hx,hy]
  have hh := minimal o Gen (mask {(some 0,true),(some 1,true)}) Word.empty
  rw [move_id,score,code_pair o _ _ (by simp),hb.bit0,hb.bit2] at hh
  omega

theorem rank_low (hF : ringChar F ≠ 2) (hb : FirstBits o) {X : Mask V}
    (hx : first o Gen X ≤ 5) : rank o Gen X < 4 := by
  classical
  unfold rank
  let T : Finset ℕ := {0,1,3}
  have ht : T.card < 4 := by decide
  refine lt_of_le_of_lt (card_le_card_of_injOn o.code ?_ o.unique.injOn) ht
  intro Y hy
  obtain ⟨_,hl,hy'⟩ := mem_filter.mp hy
  have hh := (is_leader o Gen Y).mp hl
  have h2 : o.code Y ≠ 2 := by
    intro he
    obtain rfl := o.unique (he.trans hb.bit1.symm)
    have := first_single o hF hb (some 0,false)
    omega
  have h4 : o.code Y ≠ 4 := by
    intro he
    obtain rfl := o.unique (he.trans hb.bit2.symm)
    have := first_single o hF hb (some 1,true)
    omega
  change o.code Y ∈ T
  simp [T]
  omega

theorem five (hF : ringChar F ≠ 2) (hb : FirstBits o) (coeff : ℕ → ℤ)
    (h0 : ∀ i : Fin 4, coeff i.val = 0) (k : ℕ) (hk : coeff k = 1)
    (hblock : rank o Gen (mask (signedBlock (none,true))) = k) : Five o coeff where
  empty := h0 ⟨_,rank_low o hF hb (by rw [first_empty];decide)⟩
  singleton := h0 ⟨_,rank_low o hF hb ((first_single o hF hb _).trans (by decide))⟩
  pair := h0 ⟨_,rank_low o hF hb ((first_pair o hF hb).trans (by decide))⟩
  distinct := h0 ⟨_,rank_low o hF hb (first_distinct o hF hb)⟩
  block := by rw [hblock,hk]
end FP.Table.Lookup
