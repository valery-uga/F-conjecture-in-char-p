import FiveVerifyLong

/-! Sparse kernel verification for further rows. Both the row price and
the signed image table are checked against the original file. -/
namespace FP.Five.Verify.All
open FP.Five.Order Batch Test

def alternative (x t r : ℕ) :=
  let a := slab t 0 480070
  let b := slab t 480070 480070
  let u := stripe 480070 x
  test 480070 (offer 480070 (u &&& seed) a a)
    (offer 480070 ((u ||| seed) ^^^ stripe 480070 full) b b) r seed

instance (x t r : ℕ) : Decidable (alternative x t r) := by unfold alternative; infer_instance

def Bound (x : ℕ) (r : ℤ) := ∀ j : I,
  h (set x ∩ set (rep j)) + h (set x ∪ set (rep j)) ≤ r + radius j

theorem bound {x r : ℕ} (p : Data) (hx : x < 2^56) (hr : r ≤ 65535) (s : stamp p.1 = p.2)
    (cert : alternative x (complete p) r) : Bound x r := by
  have u : Valid (complete p) := scatter_valid _ _ (s ▸ stamp_valid p.1)
  intro j
  have wa (k : ℕ) : h (set (digit (slab (complete p) k 480070) j.val)) ≤
      (offset (slab (complete p) k 480070) j.val : ℤ) := by
    rw [offset,slab_at _ _ _ j.isLt]; exact u _
  have c := compare (fits_offer _ _ _ _) (fits_offer _ _ _ _) hr
    cert j.isLt
  have y := offer_price 480070 (stripe 480070 x &&& seed) _ _ j.isLt (wa 0)
  have z := offer_price 480070 ((stripe 480070 x ||| seed) ^^^ stripe 480070 full)
    _ _ j.isLt (wa 480070)
  rw [Order.band,at_stripe j.isLt hx,and_set,(lookup j).1] at y
  rw [bxor,dor,at_stripe j.isLt hx,at_stripe j.isLt (by decide : full < 2^56),
      show (x ||| digit seed j.val) ^^^ full = reverse (x ||| digit seed j.val) from rfl,
      reverse_set,or_set,(lookup j).1,Test.symm] at z
  have := (lookup j).2
  omega

theorem family {i : I} (f : ∀ g e, Bound (flip e (word i g)) (radius i))
    (j : I) (q : G) (b : Bool) : Pair i j q b := by
  have t := f (inv q) b j
  rw [flip_set,word_set] at t
  simp only [Pair,raw_price,and_set,or_set]
  apply bound_pair
  rw [flip_set,word_set,← pull_pair (inv q),pull_orient,
    show pull (inv q) (orbit j q) = set (rep j) from pull_inv q _]
  cases b
  · exact t
  · have a (x y : Set V) :
        h (x ∩ yᶜ) + h (x ∪ yᶜ) = h (xᶜ ∩ y) + h (xᶜ ∪ y) := by
      rw [show x ∩ yᶜ = (xᶜ ∪ y)ᶜ by ext; simp,
          show x ∪ yᶜ = (xᶜ ∩ y)ᶜ by ext; simp; tauto,Test.symm,Test.symm,add_comm]
    exact (a _ _).trans_le t

end FP.Five.Verify.All
