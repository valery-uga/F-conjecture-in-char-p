import FiveVerifyImage
namespace FP.Five.Verify
open FP.Five.Order Test

theorem invert {x : ℕ} (h : x < 2^18) : x ^^^ 262143 = 262143 - x := by
  have e : 262143 - x = 2^18 - (x+1) := by omega
  rw [e,show (262143:ℕ) = 2^18 - 1 by decide]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_succ h]
  by_cases a : i<18
  · simp [a]
  · have p := h.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (not_lt.mp a))
    simp [a,Nat.testBit_lt_two_pow p]

def offer (n t m v : ℕ) := field v n + packedW (t ^^^ m) n

theorem offer_eq (n t m v : ℕ) {i : ℕ} (hi : i<n) :
    (digit (offer n t m v) i : ℤ) =
      (offset v i : ℤ) + dist (set (digit t i)) (set (digit m i)) := by
  rw [offer,Order.add (n:=n) _ hi,at_field v hi,Nat.cast_add,packed _ _ hi,bxor,raw_dist]
  intro j hj
  rw [at_field v hj]
  have := packed (t ^^^ m) n hj
  have := raw_bound (digit (t ^^^ m) j)
  have := offset_lt v j
  omega

theorem offer_price (n t m v : ℕ) {i : ℕ} (hi : i<n)
    (p : h (set (digit m i)) ≤ (offset v i : ℤ)) :
    h (set (digit t i)) ≤ digit (offer n t m v) i := by
  rw [offer_eq _ _ _ _ hi]
  exact (lip _ _).trans (add_le_add p le_rfl)

def Fits (n v : ℕ) := ∀ i < n, digit v i ≤ 121747

theorem fits_offer (n t m v : ℕ) : Fits n (offer n t m v) := by
  intro i hi
  have a := offer_eq n t m v hi
  rw [← raw_dist] at a
  have := raw_bound (digit t i ^^^ digit m i)
  have := offset_lt v i
  omega

def test (n a b r y : ℕ) :=
  let z := ((a+b) ^^^ stripe n 262143) + (field y n + stripe n (r+1))
  z &&& stripe n 262144 = stripe n 262144

instance (n a b r y : ℕ) : Decidable (test n a b r y) := by unfold test; infer_instance

theorem compare {n a b r y i : ℕ} (ha : Fits n a) (hb : Fits n b) (hr : r≤65535)
    (ok : test n a b r y) (hi : i<n) :
    digit a i + digit b i ≤ r + offset y i := by
  let x := (a+b) ^^^ stripe n 262143
  let w := field y n + stripe n (r+1)
  have e (j) (hj : j<n) : digit x j = 262143 - (digit a j + digit b j) := by
    unfold x
    have := ha j hj
    have := hb j hj
    rw [bxor,at_stripe hj (by decide),Order.add (n:=n) _ hj,invert (by omega)]
    intro k hk
    have := ha k hk
    have := hb k hk
    omega
  have f (j) (hj : j<n) : digit w j = offset y j + (r+1) := by
    unfold w
    rw [Order.add (n:=n) _ hj,at_field y hj,at_stripe hj (by omega)]
    intro k hk
    rw [at_field y hk,at_stripe hk (by omega)]
    have := offset_lt y k
    omega
  have t := congrArg (fun v => digit v i) ok
  change digit ((x+w) &&& stripe n 262144) i = digit (stripe n 262144) i at t
  have lower : 262144 ≤ digit (x+w) i := by
    rw [Order.band,at_stripe hi (by decide)] at t
    exact t.ge.trans Nat.and_le_left
  rw [Order.add (n:=n) _ hi,e _ hi,f _ hi] at lower
  · have := ha i hi
    have := hb i hi
    omega
  intro k hk
  rw [e _ hk,f _ hk]
  have := offset_lt y k
  omega

end FP.Five.Verify
