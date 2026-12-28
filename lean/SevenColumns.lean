import SevenTiles
namespace FP.Seven.Packed
open Finset

theorem cut_eq (k x : ℕ) : cut k x = x % 1024^k := by
  rw [cut,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.pow_mul]

theorem digit_cut (k x : ℕ) {i} (hi : i < k) : digit (cut k x) i = digit x i := by
  rw [cut_eq,digit_eq,digit_eq,←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self,
    ←pow_succ,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ hi)]

theorem digit_glue (k x y : ℕ) {i} (hi : i < k) : digit (glue k x y) i = digit x i := by
  rw [glue,digit_or,digit_cut _ _ hi,Nat.shiftLeft_eq,Nat.pow_mul,
    show (2:ℕ)^10 = 1024 by decide,digit_eq (y*1024^k),
    Nat.mul_div_assoc _ (Nat.pow_dvd_pow _ (show i ≤ k by omega))]
  have hd : 1024 ∣ 1024^k / 1024^i := by
    obtain ⟨d,hd⟩ := Nat.pow_dvd_pow 1024 hi
    rw [pow_succ,mul_assoc] at hd
    rw [hd,Nat.mul_div_right _ (Nat.pow_pos (by decide))]
    exact dvd_mul_right _ _
  rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd y),Nat.or_zero]

theorem digit_glue_hi (k x y i : ℕ) : digit (glue k x y) (k+i) = digit y i := by
  have e : cut k x >>> (10*k) = 0 := by
    rw [Nat.shiftRight_eq_div_pow,cut_eq,Nat.pow_mul]
    exact Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  rw [glue,digit, Nat.mul_add,Nat.shiftRight_add,shift_or,e,Nat.zero_or,Nat.shiftLeft_shiftRight]
  rfl

theorem col_correct (k j i : ℕ) (hi : i < 2^k) :
    digit (col j k) i = (i.testBit j).toNat := by
  induction k generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    simp [digit,col]
  | succ k ih =>
    rw [pow_succ] at hi
    by_cases hij : i < 2^k
    · rw [col]
      split
      · rename_i e
        subst j
        rw [digit_glue _ _ _ hij, Nat.testBit_lt_two_pow hij]
        simp [digit]
      · rw [digit_glue _ _ _ hij, ih i hij]
    · have hk : 2^k ≤ i := by omega
      have hir : i-2^k < 2^k := by omega
      have he : i = 2^k + (i - 2^k) := by omega
      rw [col]
      split
      · rename_i e
        subst j
        have ht : i.testBit k = true := by
          have hd : i / 2^k = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
          rw [Nat.testBit_eq_decide_div_mod_eq,hd]
          decide
        rw [ht,he,digit_glue_hi]
        simpa [fill] using digit_fill hir (by decide : 1 < 1024)
      · rename_i ne
        have ht : (i-2^k).testBit j = i.testBit j := by
          by_cases h : j < k
          · have hd : i / 2^k = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
            have hm := Nat.mod_add_div i (2^k)
            rw [hd,mul_one] at hm
            rw [show i - 2^k = i % 2^k by omega, Nat.testBit_mod_two_pow]
            simp [h]
          · have ha : i < 2^j := by
              exact lt_of_lt_of_le (show i < 2^(k+1) by rw [pow_succ]; omega)
                (Nat.pow_le_pow_right (by decide) (by omega))
            rw [Nat.testBit_lt_two_pow ha,Nat.testBit_lt_two_pow (by omega : i-2^k < 2^j)]
        calc
          _ = digit (col j k) (i-2^k) := by
            conv_lhs => arg 2; rw [he]
            rw [digit_glue_hi]
          _ = _ := by rw [ih _ hir,ht]

def maskSet (n : ℕ) : Sub := univ.filter (fun j => n.testBit j.val)

theorem maskSet_mask (I : Sub) : maskSet (mask I) = I := by
  ext i
  simp only [maskSet,mem_filter,mem_univ,true_and,←Nat.mem_bitIndices,←List.mem_toFinset,
    decode,mem_image]
  constructor
  · rintro ⟨j,hj,e⟩
    exact (Fin.ext e : j=i) ▸ hj
  · intro hi
    exact ⟨i,hi,rfl⟩

theorem card_bound (S : Sub) : S.card ≤ 16 := by
  exact (card_le_univ S).trans_eq (Fintype.card_fin _)

theorem count_correct (S : Sub) : Has width (count S) (fun i => (maskSet i ∩ S).card) := by
  induction S using Finset.induction_on with
  | empty => simp [Has,count,digit]
  | @insert j S hj ih =>
    have hcol : Has width (col j.val 16) (fun i => (i.testBit j.val).toNat) :=
      fun i hi => col_correct 16 j.val i hi
    have hsum := hcol.add ih (by
      intro k _
      have h := card_bound (maskSet k ∩ S)
      cases k.testBit j.val <;> simp <;> omega)
    have hc : count (insert j S) = col j.val 16 + count S := by
      unfold count
      rw [sum_insert hj]
    rw [hc]
    refine hsum.congr fun i _ => ?_
    have hmem : j ∉ maskSet i ∩ S := fun h => hj (mem_inter.mp h).2
    by_cases hb : i.testBit j.val = true
    · have eq : maskSet i ∩ insert j S = insert j (maskSet i ∩ S) := by
        ext x
        by_cases he : x=j
        · subst x; simp [maskSet,hb]
        · simp [he]
      rw [eq,card_insert_of_notMem hmem,hb]
      simp [Nat.add_comm]
    · have eq : maskSet i ∩ insert j S = maskSet i ∩ S := by
        ext x
        by_cases he : x=j
        · subst x; simp [maskSet,hb]
        · simp [he]
      rw [eq]
      simp [hb]
end FP.Seven.Packed
