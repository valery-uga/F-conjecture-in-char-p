import compiled.FivePopFast
import FivePruning

namespace FP.Five.Compiled
open Finset

private def stage (x m k : ℕ) : ℕ := (x &&& m) + ((x >>> k) &&& m)

private theorem stage_bound (x m k : ℕ) : stage x m k ≤ 2*m := by
  unfold stage
  have a : x &&& m ≤ m := Nat.and_le_right
  have b : (x >>> k) &&& m ≤ m := Nat.and_le_right
  omega

private theorem merge_nat (x m k : UInt64) (hm : m.toNat < 2^40) (hk : k.toNat < 64) :
    (merge x m k).toNat = stage x.toNat m.toNat k.toNat := by
  rw [merge,UInt64.toNat_add,UInt64.toNat_and,UInt64.toNat_and,UInt64.toNat_shiftRight,
    Nat.mod_eq_of_lt hk]
  exact Nat.mod_eq_of_lt ((stage_bound _ _ _).trans_lt (by omega))

private def spread (b : ℕ) : ℕ → ℕ
| 0 => 0
| n+1 => b + 256*spread b n

private def lanes (n x : ℕ) :=
  stage (stage (stage x (spread 85 n) 1) (spread 51 n) 2) (spread 15 n) 4

private theorem bytes_nat (x : UInt64) : (bytes x).toNat = lanes 5 x.toNat := by
  unfold bytes
  rw [merge_nat _ _ _ (by decide) (by decide),merge_nat _ _ _ (by decide) (by decide),
    merge_nat _ _ _ (by decide) (by decide)]
  rfl

private theorem lane_bound (x : ℕ) : lanes 5 x < 2^40 :=
  (stage_bound _ _ _).trans_lt (by decide)

private theorem masked (x b n : ℕ) (hb : b < 2^8) :
    x &&& spread b (n+1) = (x % 2^8 &&& b) + 256*((x >>> 8) &&& spread b n) := by
  have h₀ : spread b (n+1) % 2^8 = b := by
    rw [spread,show 256 = 2^8 by decide,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
  have h₁ : spread b (n+1) >>> 8 = spread b n := by
    rw [spread,show 256 = 2^8 by decide,Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hb,zero_add]
  have he := Nat.mod_add_div (x &&& spread b (n+1)) (2^8)
  rw [Nat.and_mod_two_pow,h₀,←Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,h₁] at he
  exact he.symm

private theorem drop (x b k : ℕ) (hb : b < 2^(8-k)) (hk : k ≤ 8) :
    ((x >>> k) % 2^8 &&& b) = (((x % 2^8) >>> k) &&& b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
    Nat.testBit_shiftRight,Nat.testBit_mod_two_pow]
  by_cases h : i < 8-k
  · simp [show k+i < 8 by omega,show i < 8 by omega]
  · have ht := Nat.testBit_lt_two_pow
      (hb.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt h)))
    simp [ht]

private theorem stage_step (x b k n : ℕ) (hb : b < 2^(8-k)) (hk : k ≤ 8) :
    stage x (spread b (n+1)) k =
      stage (x % 2^8) b k + 256 * stage (x >>> 8) (spread b n) k := by
  have hl : b < 2^8 := hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [stage,masked x _ _ hl,masked _ _ _ hl,drop x _ _ hb hk,stage,stage,
    ←Nat.shiftRight_add,←Nat.shiftRight_add,add_comm k 8]
  omega

private def many (n x : ℕ) := ∑ i ∈ range n, if x.testBit i then 1 else 0

private theorem many_le (n x : ℕ) : many n x ≤ n :=
  (sum_le_sum (g := fun _ => 1) (fun _ _ => by split <;> decide)).trans (by simp)

private theorem many_step (n x : ℕ) :
    many (8*(n+1)) x = many 8 (x % 2^8) + many (8*n) (x >>> 8) := by
  rw [show 8*(n+1) = 8 + 8*n by omega,many,sum_range_add,many,many]
  congr 1
  · apply sum_congr rfl
    intro i hi
    rw [Nat.testBit_mod_two_pow,decide_eq_true (mem_range.mp hi),Bool.true_and]
  · simp only [Nat.testBit_shiftRight]

private def byteCount (x : ℕ) := stage (stage (stage x 85 1) 51 2) 15 4

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem byte_test : ∀ x : Fin 256, byteCount x = many 8 x := by decide +kernel

private theorem parts {a b c : ℕ} (h : a = b + 256*c) (hl : b < 2^8) :
    a % 2^8 = b ∧ a >>> 8 = c := by
  rw [Nat.shiftRight_eq_div_pow]
  omega

private theorem lanes_step (n x : ℕ) :
    lanes (n+1) x = many 8 (x % 2^8) + 256 * lanes n (x >>> 8) := by
  have h := byte_test ⟨x % 2^8,Nat.mod_lt _ (by decide)⟩
  change byteCount (x%2^8) = many 8 (x%2^8) at h
  have h₀ := stage_step x 85 1 n (by decide) (by decide)
  have hp := parts h₀ ((stage_bound _ _ _).trans_lt (by decide))
  have h₁ := stage_step (stage x (spread 85 (n+1)) 1) 51 2 n (by decide) (by decide)
  rw [hp.1,hp.2] at h₁
  have hq := parts h₁ ((stage_bound _ _ _).trans_lt (by decide))
  rw [lanes,stage_step _ 15 4 n (by decide) (by decide),hq.1,hq.2,←h]
  rfl

private theorem lanes_mod (n x : ℕ) (hn : n ≤ 5) :
    lanes n x % 255 = many (8*n) x := by
  induction n generalizing x with
  | zero => simp [lanes,stage,spread,many]
  | succ n ih =>
    rw [lanes_step,many_step,←ih _ (by omega)]
    have bound : many 8 (x % 2^8) + lanes n (x >>> 8) % 255 < 255 := by
      rw [ih _ (by omega)]
      have hh := many_le 8 (x % 2^8)
      have hu := many_le (8*n) (x >>> 8)
      omega
    omega


private theorem many_eq (x : ℕ) : (many 40 x : ℤ) = FP.Five.pop x := by
  unfold many FP.Five.pop
  rw [←Fin.sum_univ_eq_sum_range (fun i => if x.testBit i then (1 : ℕ) else 0)]
  simp

private theorem pop_nat (x : ℕ) (h : x < 2^40) :
    (pop (UInt64.ofNat x)).toNat = many 40 x + many 40 (x &&& singlesWord) := by
  have h₀ := lane_bound x
  have h₁ := lane_bound (x &&& singlesWord)
  rw [pop,UInt64.toNat_mod,UInt64.toNat_add,bytes_nat,bytes_nat,UInt64.toNat_and,
    UInt64.toNat_ofNat_of_lt' (show x < UInt64.size by change x < 2^64; omega),
    show (0x819008007f : UInt64).toNat = singlesWord by decide,
    show (255 : UInt64).toNat = 255 by decide,Nat.mod_eq_of_lt (by omega :
      lanes 5 x + lanes 5 (x &&& singlesWord) < 2^64),Nat.add_mod,
    lanes_mod 5 x (by decide),lanes_mod 5 _ (by decide)]
  exact Nat.mod_eq_of_lt (show many 40 x + many 40 (x &&& singlesWord) < 255 by
    have := many_le 40 x
    have := many_le 40 (x &&& singlesWord)
    omega)

theorem pop_eq (x : ℕ) (h : x < 2^40) :
    ((pop (UInt64.ofNat x)).toNat : ℤ) = FP.Five.units x := by
  rw [pop_nat x h,Nat.cast_add,many_eq,many_eq,units]

theorem pop_le (x : ℕ) (h : x < 2^40) :
    (pop (UInt64.ofNat x)).toNat ≤ 52 := by
  have he : units x ≤ units (2^40-1) := by
    unfold units FP.Five.pop
    apply add_le_add
    · apply sum_le_sum
      intro i _
      rw [Nat.testBit_two_pow_sub_one,decide_eq_true i.isLt]
      cases x.testBit i.val <;> decide
    · apply sum_le_sum
      intro i _
      rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true i.isLt]
      cases x.testBit i.val <;> cases singlesWord.testBit i.val <;> decide
  rw [←pop_eq x h,←pop_eq _ (by omega : 2^40-1 < 2^40)] at he
  have hb : (pop (UInt64.ofNat (2^40-1))).toNat = 52 := by decide +kernel
  omega

end FP.Five.Compiled

