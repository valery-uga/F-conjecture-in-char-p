import TableFinal
import TableBinary
import Mathlib.Data.ZMod.Basic

/-! Actual label numbering and the single block representative for
the prime fields of §8.4. -/
namespace FP.Table.Prime
open Uniform Uniform.Odd Blocks Finset Ties Lookup Final Moves

variable {p : ℕ}
def direction : Option (ZMod p) → ℕ
  | none => p
  | some i => i.val

def pos (x : Label (ZMod p)) := 2 * direction x.1 + (!x.2).toNat

theorem inj [NeZero p] : Function.Injective (direction (p := p)) := by
  rintro (_|x) (_|y) h
  · rfl
  · exact (y.val_lt.ne h.symm).elim
  · exact (x.val_lt.ne h).elim
  · exact congrArg some (ZMod.val_injective p h)

theorem pos_inj [NeZero p] : Function.Injective (pos (p := p)) := by
  rintro ⟨x,b⟩ ⟨y,c⟩ h
  change 2 * direction x + (!b).toNat = 2 * direction y + (!c).toNat at h
  have he : direction x = direction y := by
    cases b <;> cases c <;> simp at h <;> omega
  obtain rfl := inj he
  cases b <;> cases c <;> simp_all

noncomputable def bits (p : ℕ) [NeZero p] : Packing (Label (ZMod p)) :=
  Binary.packing (none,true) pos pos_inj

theorem initial [Fact p.Prime] : FirstBits (bits p) := by
  have hn : p ≠ 1 := (Fact.out : p.Prime).ne_one
  constructor
  · change Binary.code pos (mask {((some 0,true) : Label (ZMod p))}) = _
    rw [Binary.singleton]
    simp [pos,direction]
  · change Binary.code pos (mask {((some 0,false) : Label (ZMod p))}) = _
    rw [Binary.singleton]
    simp [pos,direction]
  · change Binary.code pos (mask {((some 1,true) : Label (ZMod p))}) = _
    rw [Binary.singleton]
    simp [pos,direction,ZMod.val_one'' hn]

theorem enumeration [NeZero p] :
    (∑ i : ZMod p, 2 ^ (2*i.val)) = ∑ j ∈ range p, 2^(2*j) := by
  apply sum_bij (fun i _ => i.val)
  · exact fun i _ => mem_range.mpr i.val_lt
  · exact fun _ _ _ _ h => ZMod.val_injective p h
  · intro j hj
    refine ⟨j,mem_univ _,?_⟩
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hj)]
  · exact fun _ _ => rfl

theorem series (n : ℕ) : 3*(∑ j ∈ range n, 2^(2*j)) + 1 = 2^(2*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,show 2*(n+1) = 2*n+2 from by omega,pow_add]
    omega

def positive (p : ℕ) [Fact p.Prime] : Mask (Label (ZMod p)) :=
  mask (signedBlock (none,true))

theorem blockCode [Fact p.Prime] : 3*(bits p).code (positive p) + 1 = 2^(2*p) := by
  have h : ∀ x : Label (ZMod p), Binary.value pos (positive p) x =
      if x.1 = none then 0 else if x.2 then 2^(2*direction x.1) else 0 := by
    rintro ⟨(_|i),b⟩ <;> cases b <;>
      simp [Binary.value,pos,positive,mask,signedBlock,Blocks.mem,Blocks.val,ev,
        Four.atPoint,pt,coeff,eps]
  change 3*(∑ x, Binary.value pos (positive p) x) + 1 = _
  simp_rw [h]
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  simp only [Fintype.sum_bool,↓reduceIte,reduceCtorEq,zero_add,add_zero,
    direction,Bool.false_eq_true]
  rw [enumeration,series]


def weight (i : Option (ZMod p)) : ℕ := 2^(2*direction i)

theorem column [Fact p.Prime] (z i : Option (ZMod p)) (b l : Bool) :
    weight i ≤ (∑ c, Binary.value pos (sideAt (z,b) l) (i,c)) +
      if z = i then weight i else 0 := by
  by_cases he : z = i
  · rw [if_pos he];omega
  rw [if_neg he,add_zero]
  have hs : ∃ c, sideAt (z,b) l (i,c) := by
    cases l with
    | false =>
      obtain ⟨c,hc,_⟩ := unique_in_pair he (eps_sign b)
      exact ⟨c,decide_eq_true hc⟩
    | true =>
      obtain ⟨c,hc,_⟩ := unique_in_pair he (eps_sign (!b))
      refine ⟨c,decide_eq_true (mem_compl.mpr ?_)⟩
      intro hd
      have hn := ((Blocks.mem _ _ _).mp hc).symm.trans ((Blocks.mem _ _ _).mp hd)
      cases b <;> contradiction
  obtain ⟨c,hc⟩ := hs
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ c))
  rw [Binary.value,if_pos hc]
  exact Nat.pow_le_pow_right (by decide) (show 2 * direction i ≤ pos (i,c) from Nat.le_add_right _ _)

theorem block_min [Fact p.Prime] (z : Option (ZMod p)) (b l : Bool) :
    (bits p).code (positive p) ≤ (bits p).code (sideAt (z,b) l) := by
  have hh := sum_le_sum (s := univ) (fun i _ => column z i b l)
  rw [sum_add_distrib,Fintype.sum_ite_eq z weight,← Fintype.sum_prod_type,
    Fintype.sum_option weight] at hh
  have hz : weight z ≤ weight (none : Option (ZMod p)) := by
    apply Nat.pow_le_pow_right (by decide)
    cases z with
    | none => exact le_rfl
    | some x => exact Nat.mul_le_mul_left _ x.val_lt.le
  have hv : (∑ i : ZMod p, weight (some i)) = (bits p).code (positive p) := by
    change (∑ i : ZMod p, 2^(2*i.val)) = _
    rw [enumeration]
    have hs := series p
    have he : 3*(bits p).code (positive p) + 1 = 2^(2*p) := blockCode
    omega
  rw [hv] at hh
  change weight (none : Option (ZMod p)) + (bits p).code (positive p) ≤
    (bits p).code (sideAt (z,b) l) + weight z at hh
  rw [Nat.add_comm _ (weight z)] at hh
  exact Nat.le_of_add_le_add_left ((Nat.add_le_add_right hz _).trans hh)

theorem moved_center [Fact p.Prime] {σ : Perm (Label (ZMod p))} (hw : Word Gen σ) :
    move σ (positive p) ∈ allCenters (ZMod p) := by
  induction hw with
  | empty => exact (mem_center _).mpr ⟨(none,true),false,rfl⟩
  | next _ hg ih => rw [move_trans,preserves hg]; exact ih

theorem leader [Fact p.Prime] : Leader (bits p) Gen (positive p) := by
  intro σ hw
  obtain ⟨⟨z,b⟩,l,hz⟩ := (mem_center _).mp (moved_center hw)
  rw [hz,side_complement]
  exact ⟨block_min _ _ _,block_min _ _ _⟩

theorem blockRank [Fact p.Prime] {m r : ℕ} (hm : 3*m+1 = 2^(2*p))
    (hr : (before (bits p) Gen m).card = r) : rank (bits p) Gen (positive p) = r := by
  have he : (bits p).code (positive p) = m := by
    have hd := blockCode (p := p)
    omega
  rw [rank_leader _ _ _ leader,he,hr]


section
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem odd11 : ringChar (ZMod 11) ≠ 2 := by rw [ZMod.ringChar_zmod_n];decide
theorem order11 : Fintype.card (ZMod 11) = 11 := ZMod.card _

theorem result11
    (count : (before (bits 11) Gen 1398101).card = 3365)
    (loops : System.Tests (bits 11) (system (ZMod 11))
      (Odd.metric odd11 (by rw [order11];decide)) (table11 (bits 11))) :
    Odd.Result ((Odd.metric odd11 (by rw [order11];decide)).divisor (table11 (bits 11))) :=
  q11 odd11 order11 (bits 11) initial (blockRank (m := 1398101) (by decide) count) loops
end

section
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem odd13 : ringChar (ZMod 13) ≠ 2 := by rw [ZMod.ringChar_zmod_n];decide
theorem order13 : Fintype.card (ZMod 13) = 13 := ZMod.card _

theorem result13
    (count : (before (bits 13) Gen 22369621).card = 31726)
    (loops : System.Tests (bits 13) (system (ZMod 13))
      (Odd.metric odd13 (by rw [order13];decide)) (table13 (bits 13))) :
    Odd.Result ((Odd.metric odd13 (by rw [order13];decide)).divisor (table13 (bits 13))) :=
  q13 odd13 order13 (bits 13) initial (blockRank (m := 22369621) (by decide) count) loops
end

end FP.Table.Prime
