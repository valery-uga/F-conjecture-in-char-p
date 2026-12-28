import FiveVerifyCompare
namespace FP.Five.Verify
open FP.Five.Order Test

def slab (x i n : ℕ) := (x >>> (56*i)) &&& stripe n (2^56-1)

theorem slab_at (x i n : ℕ) {j : ℕ} (hj : j<n) :
    digit (slab x i n) j = digit x (j+i) := by
  rw [slab,Order.band,dright,at_stripe hj (by decide),
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (digit_lt _ _)]

def certified (a b n ix x r y : ℕ) :=
  let m := stripe n x
  test n (offer n (m &&& y) (slab b ix n) (slab a ix n))
    (offer n (m ||| y) (slab b (ix+n) n) (slab a (ix+n) n)) r y

instance (a b n ix x r y : ℕ) : Decidable (certified a b n ix x r y) := by
  unfold certified; infer_instance

theorem checked {a b n ix x r y : ℕ} (hx : x < 2^56) (hr : r ≤ 65535)
    (hw : ∀ l, l < ix + 2*n → h (set (digit b l)) ≤ (offset a l : ℤ))
    (t : certified a b n ix x r y) (j : ℕ) (hj : j<n) :
    h (set x ∩ set (digit y j)) + h (set x ∪ set (digit y j)) ≤ (r:ℤ) + offset y j := by
  have lo (z : ℕ) (hz : z ≤ ix+n) : h (set (digit (slab b z n) j)) ≤ (offset (slab a z n) j : ℤ) := by
    rw [offset,slab_at _ _ _ hj,slab_at _ _ _ hj]
    exact hw (j+z) (by omega)
  have c := compare (fits_offer _ _ _ _) (fits_offer _ _ _ _) hr t hj
  have p := offer_price n (stripe n x &&& y) _ _ hj (lo ix (by omega))
  have q := offer_price n (stripe n x ||| y) _ _ hj (lo (ix+n) le_rfl)
  rw [Order.band,at_stripe hj hx,and_set] at p
  rw [dor,at_stripe hj hx,or_set] at q
  omega

def index (j : I) (g : G) (b : Bool) := (j.val*24 + g.val)*2 + b.toNat

def Grid (a b y : ℕ) (m n : ℕ) (i : Fin m) :=
  certified a b (48*n) (i.val*(96*n)) (rep (Fin.ofNat 480070 i.val))
    (radius (Fin.ofNat 480070 i.val)).toNat y

instance (a b y : ℕ) (m n : ℕ) (i : Fin m) : Decidable (Grid a b y m n i) := by
  unfold Grid; infer_instance

theorem grid {a b y m n : ℕ}
    (price : ∀ l, l < m*(96*n) → h (set (digit b l)) ≤ (offset a l : ℤ))
    (template : ∀ j : I, j.val < n → ∀ q e, set (digit y (index j q e)) = set (flip e (word j q)) ∧
      (offset y (index j q e) : ℤ) = radius j)
    (ok : ∀ i : Fin m, Grid a b y m n i)
    (i j : I) (hi : i.val<m) (hj : j.val<n) (q : G) (e : Bool) :
    let x := rep i
    let z := flip e (word j q)
    ∃ k l, rawPrice (x &&& z) k + rawPrice (x ||| z) l ≤ radius i + radius j := by
  have hx : rep i < 2^56 := (Nat.mod_lt _ (by decide : (0:ℕ) < 2^40)).trans (by decide)
  have hr : (radius i).toNat ≤ 65535 := by have := radius_range i; omega
  have bound : i.val*(96*n) + 2*(48*n) ≤ m*(96*n) := by
    have h := Nat.mul_le_mul_right (96*n) hi
    rw [Nat.succ_mul] at h
    omega
  have h := ok ⟨i.val,hi⟩
  dsimp only [Grid] at h
  rw [show Fin.ofNat 480070 i.val = i by apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt] at h
  have lt : index j q e < 48*n := by
    have := q.isLt
    cases e <;> simp [index] <;> omega
  have t := checked hx hr (fun l hl => price _ (lt_of_lt_of_le hl bound)) h (index j q e) lt
  rw [(template j hj q e).1,(template j hj q e).2,Int.toNat_of_nonneg
    ((show (0:ℤ) ≤ 14029 by decide).trans (lower i))] at t
  simp only [raw_price,and_set,or_set]
  exact bound_pair t

end FP.Five.Verify
