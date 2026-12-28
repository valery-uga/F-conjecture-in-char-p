import TableSquaresPages
import TableSquaresProof

/-! Small representatives for the two orbits of label pairs in the
28-label table. Testing coordinates (0,1) and (0,2) leaves the two high
coordinates unchanged, so the comparisons stay inside single pages. -/
namespace FP.Table.Sq
open Uniform Ties Moves Lookup FP.Table.Prime FP.Table.Count

theorem lower_check (ps : List ℕ) (j : ℕ) (hj : 0 < j) (hl : j < 26)
    (hc : ∀ q < 4, check (ps.map (page 26 q)) 26 0 j = 0)
    (x : ℕ) (hx : x < 2^28) (ha : x.testBit 0) (hb : x.testBit j) :
    readBits x ps + readBits (x-(2^0+2^j)) ps ≤
      readBits (x-2^0) ps + readBits (x-2^j) ps := by
  let q := x / 2^26
  let r := x % 2^26
  have hq : q < 4 := by unfold q;omega
  have hr : r < 2^26 := Nat.mod_lt x (by decide)
  have he : 2^26*q+r = x := by rw [add_comm];exact Nat.mod_add_div x (2^26)
  have h₁ : r.testBit 0 := by
    unfold r
    rw [Nat.testBit_mod_two_pow,ha];decide
  have h₂ : r.testBit j := by
    unfold r
    rw [Nat.testBit_mod_two_pow,hb,decide_eq_true hl];rfl
  have hi : 2^0 + 2^j ≤ r := by
    have ht := lo_pow h₂
    have hn : r ≠ 2^j := by
      intro h
      simp [h,hj.ne'] at h₁
    omega
  have hs := check_sound _ _ _ _ (hc q hq) (by decide) hl r hr h₁ h₂ hi
  have sub (d : ℕ) (hd : d ≤ r) :
      readBits (r-d) (ps.map (page 26 q)) = readBits (x-d) ps := by
    rw [page_read _ _ ((Nat.sub_le _ _).trans_lt hr),←Nat.add_sub_assoc hd,he]
  rwa [page_read _ _ hr,he,sub _ hi,sub _ ((Nat.le_add_right _ _).trans hi),
    sub _ ((Nat.le_add_left _ _).trans hi)] at hs

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local notation "V" => Blocks.Label (ZMod 13)
local notation "C" => Packing.code (bits 13)

theorem lower_pair (ps : List ℕ) (a b : V) (h₀ : pos a = 0)
    (hj : 0 < pos b) (hl : pos b < 26)
    (hc : ∀ q < 4, check (ps.map (page 26 q)) 26 0 (pos b) = 0) :
    pairCheck (readHeight ps) a b := by
  intro X ha hb hne
  have h₁ := erase_code X a ha
  have h₂ := erase_code X b hb
  have hb' : minus X (mask {a}) b := by simp [minus,mask,hb,hne.symm]
  have h₃ := erase_code _ b hb'
  have hp := lower_check ps (pos b) hj hl hc (C X) (code_lt X)
    (by rwa [←h₀,code_bit]) (by rwa [code_bit])
  rw [←h₀,show C X - (2^pos a + 2^pos b) = C (minus (minus X (mask {a})) (mask {b})) by omega,
    show C X - 2^pos a = C (minus X (mask {a})) by omega,
    show C X - 2^pos b = C (minus X (mask {b})) by omega] at hp
  unfold readHeight
  exact_mod_cast hp

theorem from_lower (hF : ringChar (ZMod 13) ≠ 2) {h : Mask V → ℤ}
    (hf : ∀ σ : Perm V, Word Gen σ → ∀ X, h (move σ X) = h X)
    (ps : List ℕ) (hh : ∀ X, h X = readHeight ps X)
    (c₁ : ∀ q < 4, check (ps.map (page 26 q)) 26 0 1 = 0)
    (c₂ : ∀ q < 4, check (ps.map (page 26 q)) 26 0 2 = 0) :
    ∀ X, Loop.Global.Squares h X := by
  have eq : h = readHeight ps := funext hh
  have a : pairCheck h (some 0,true) (some 0,false) := by
    rw [eq]
    exact lower_pair ps _ _ rfl (by decide) (by decide) c₁
  have b : pairCheck h (some 0,true) (some 1,true) := by
    rw [eq]
    exact lower_pair ps _ _ rfl (by decide) (by decide) c₂
  apply suffices_two hF hf
  · obtain ⟨σ,hw,hx,hσ⟩ := one_label hF (some 0,true)
    have hy : σ (none,false) = (some 0,false) := by
      have ht : (σ (none,false)).2 ≠ true := by
        intro he
        have h' := σ.injective ((Prod.ext hσ he).trans hx.symm)
        simp at h'
      apply Prod.ext
      · exact hσ
      · exact Bool.eq_false_iff.mpr ht
    have hs := transport (hf _ (Data.inverse_word hw)) a
    rwa [←hx,←hy,Equiv.symm_apply_apply,Equiv.symm_apply_apply] at hs
  · obtain ⟨σ,hw,hx,hy⟩ := two_labels hF (some 0,true) (some 1,true) (by simp)
    have hs := transport (hf _ (Data.inverse_word hw)) b
    rwa [←hx,←hy,Equiv.symm_apply_apply,Equiv.symm_apply_apply] at hs

end FP.Table.Sq
