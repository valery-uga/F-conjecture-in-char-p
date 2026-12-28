import compiled.FiveSweep

namespace FP.Five.Sweep
open FP.Five.Order FP.Five.Verify Finset

theorem at_array {α : Type} {n : ℕ} (f : Fin n → α) (d : α) (i : ℕ) (hi : i<n) :
    (Array.ofFn f).getD i d = f ⟨i,hi⟩ := by
  simp [Array.getD,hi]

theorem centre_eq (i : I) : centre i.val = rep i + (radius i).toNat * 2^40 := by
  have t := i.isLt
  rw [centre,cells,at_array _ _ _ i.isLt]
  dsimp only
  rw [slices,at_array _ _ _ (by omega)]
  dsimp only
  rw [slab_at _ _ _ (by omega),show i.val%2048 + 2048*(i.val/2048) = i.val by omega,seed_at]

theorem base_eq (i : I) : base i.val = rep i := by
  have b : rep i < 2^40 := Nat.mod_lt _ (by decide)
  rw [base,mask40,centre_eq,show 1099511627776 = (2:ℕ)^40 by decide,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt b]

theorem rad_eq (i : I) : (rad i.val : ℤ) = radius i := by
  have b : rep i < 2^40 := Nat.mod_lt _ (by decide)
  rw [rad,centre_eq,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_right _ _ (by decide),
    Nat.div_eq_of_lt b,zero_add,Int.toNat_of_nonneg (by have := lower i; omega)]

theorem group_eq (i : I) : group i.val = (band i).val := by
  have := rad_eq i
  have := band_eq i
  have := lower i
  unfold group
  omega

theorem read_byte (j : ℕ) (g : G) (x : ℕ) : byte (byteTable j) g x = bytePerm g j (x%256) := by
  rw [byte,byteTable,at_array _ _ _ g.isLt]
  rw [at_array _ _ _ (Nat.mod_lt _ (by decide))]

private theorem byte_bit (j x : ℕ) (g : G) (v : ℕ) (hv : v < 40) :
    (byte (byteTable j) g (x >>> j)).testBit v =
      (decide (j ≤ (act g (Fin.ofNat 40 v)).val) &&
       decide ((act g (Fin.ofNat 40 v)).val < j+8) &&
       x.testBit (act g (Fin.ofNat 40 v)).val) := by
  rw [read_byte,bytePerm,pack_bit,decide_eq_true hv,Bool.true_and,Nat.testBit_shiftLeft,
    show 256 = (2:ℕ)^8 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  generalize (act g (Fin.ofNat 40 v)).val = k
  by_cases h : j ≤ k
  · simp [h,show j+(k-j)=k by omega,show k-j<8 ↔ k<j+8 by omega]
  · simp [h]

theorem image_eq (i : I) (g : G) : image (base i.val) g = word i g := by
  rw [base_eq]
  apply Nat.eq_of_testBit_eq
  intro v
  by_cases h : v<40
  · unfold image p0 p1 p2 p3 p4 word
    simp only [Nat.testBit_or,pack_bit,decide_eq_true h,Bool.true_and]
    rw [show byte (byteTable 0) g (rep i) = byte (byteTable 0) g (rep i >>> 0) by simp]
    simp only [byte_bit _ _ _ _ h]
    have e : Fin.ofNat 40 v = (⟨v%40,Nat.mod_lt _ (by decide)⟩ : V) := rfl
    rw [← e]
    have l := (act g (Fin.ofNat 40 v)).isLt
    generalize (act g (Fin.ofNat 40 v)).val = k at *
    cases t : (rep i).testBit k <;> simp; omega
  · simp [image,p0,p1,p2,p3,p4,read_byte,bytePerm,word,pack_bit,h]

theorem price_eq (x : ℕ) : price x = rawWeight x := by
  unfold price low mid top w0 w1 w2
  rw [at_array _ _ _ (Nat.mod_lt _ (by decide)),at_array _ _ _ (Nat.mod_lt _ (by decide)),
    at_array _ _ _ (Nat.mod_lt _ (by decide))]
  dsimp only
  simp only [rawWeight,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have := i.isLt
  rw [show 16384 = (2:ℕ)^14 by decide,show 8192 = (2:ℕ)^13 by decide]
  simp only [Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  rcases lt_or_ge i.val 14 with h|h
  · simp [h,show ¬ 27 ≤ i.val by omega]
  rcases lt_or_ge i.val 27 with g|g
  · simp [h,g,not_lt.mpr h,show i.val-14<13 by omega,show 14+(i.val-14)=i.val by omega]
  · simp [h,g,not_lt.mpr h,show ¬i.val-14<13 by omega,show i.val-27<13 by omega,
      show 27+(i.val-27)=i.val by omega]


theorem word_lt (k : I) (r : G) : word k r < 2^40 := by
  have h (f : ℕ → Bool) (m : ℕ) : pack f m < 2^m := by
    induction m with
    | zero => simp [pack]
    | succ m ih =>
      rw [pack]
      apply Nat.or_lt_two_pow
      · rw [pow_succ]; omega
      · rw [pow_succ]; split <;> omega
  exact h _ _

theorem unpack_cell (k : I) (r : G) :
    (packCell k.val (word k r) >>> 40) = k.val ∧
      mask40 (packCell k.val (word k r)) = word k r := by
  have h := word_lt k r
  rw [packCell,mask40,Nat.shiftRight_or_distrib,Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq,Nat.mul_div_cancel _ (by decide),Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt h,Nat.or_zero,show 1099511627776 = (2:ℕ)^40 by decide,
    Nat.or_mod_two_pow,Nat.mul_mod_left,Nat.zero_or,Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

theorem keys_mem (d m : ℕ) (hd : d < 14) (hm : m < 4096)
    (h : bits12 m ≤ (d : ℤ)/2) : m ∈ keys.getD d #[] := by
  rw [keys,at_array _ _ _ hd]
  simp [hm,h]

end FP.Five.Sweep
