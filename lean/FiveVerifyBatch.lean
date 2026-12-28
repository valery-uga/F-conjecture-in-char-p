import FiveVerifyTemplate
import FiveVerifyReadBatch

/-! Verification of one rectangle of ordered representative pairs.
The data propose signed orbit representatives for the two flags, and
a list of all oriented variants of the second family. Both assertions
are verified against the actual family data. -/
namespace FP.Five.Verify.Batch
open FP.Five.Order Test

abbrev Packet := ℕ × ℕ × ℕ

def routed (p : Packet) := gather 131072 17 p.1 p.2.1
/-- Five optional permutations suffice to offer every group element.
Each stage preserves the same price bound, for any switch settings. -/
def generator (i : ℕ) : G := [1,2,1,4,10].getD i 0

def arrange (n input path k : ℕ) :=
  step (fun j x => pick n (path >>> (50+j)) (slide n x (generator j) 40) x) input k

def result (p : Packet) :=
  let y := arrange 131072 (routed p) p.2.1 5
  pick 131072 (p.2.1 >>> 55) (y ^^^ stripe 131072 full) y

theorem arrange_price (n input path : ℕ) (i : ℕ) (hi : i < n) (k : ℕ)
    (v : Valid input) :
    h (set (digit (arrange n input path k) i)) ≤ (offset input i : ℤ) := by
  induction k with
  | zero => exact v i
  | succ k ih =>
    let y := arrange n input path k
    change h (set (digit (pick n (path >>> (50+k)) (slide n y (generator k) 40) y) i)) ≤ _
    rcases choice n (path >>> (50+k)) (slide n y (generator k) 40) y i with e|e
    · rw [e,slide_set _ _ _ hi,invariant]; exact ih
    · rw [e]; exact ih

theorem result_price (p : Packet) (i : ℕ) (hi : i < 131072) :
    h (set (digit (result p) i)) ≤ (offset (routed p) i : ℤ) := by
  have t := arrange_price 131072 (routed p) p.2.1 i hi 5 (gather_ok 131072 17 p.1 p.2.1)
  unfold result
  dsimp only
  rcases choice 131072 (p.2.1 >>> 55)
      (arrange 131072 (routed p) p.2.1 5 ^^^ stripe 131072 full) (arrange 131072 (routed p) p.2.1 5) i with e|e
  · rw [e,bxor,at_stripe hi (by decide : full < 2^56)]
    change h (set (reverse (digit (arrange 131072 (routed p) p.2.1 5) i))) ≤ _
    rw [reverse_set,Test.symm]
    exact t
  · rw [e]; exact t

def row (p : Packet) (u n k : ℕ) :=
  let i := Fin.ofNat 480070 (k+u)
  certified (routed p) (result p) (48*n) (k*(96*n)) (rep i) (radius i).toNat p.2.2

instance (p : Packet) (u n k : ℕ) : Decidable (row p u n k) := by
  unfold row; infer_instance

def passes (p : Packet) (u v m n : ℕ) :=
  m*(96*n) ≤ 131072 ∧ (∀ q e, template p.2.2 v n q e) ∧
  (∀ k : Fin m, row p u n k.val)

instance (p : Packet) (u v m n : ℕ) : Decidable (passes p u v m n) := by
  unfold passes; infer_instance

def Pair (i j : I) (q : G) (e : Bool) :=
  let x := rep i
  let z := flip e (word j q)
  ∃ k l, rawPrice (x &&& z) k + rawPrice (x ||| z) l ≤ radius i + radius j

def Rectangle (u v m n : ℕ) :=
  ∀ i j : I, u ≤ i.val → i.val < u+m → v ≤ j.val → j.val < v+n → ∀ q e, Pair i j q e

theorem rectangle {p : Packet} {u v m n : ℕ} (t : passes p u v m n) : Rectangle u v m n := by
  intro i j il ih jl jh q e
  have hx : rep i < 2^56 := (Nat.mod_lt _ (by decide : (0:ℕ) < 2^40)).trans (by decide)
  have hr : (radius i).toNat ≤ 65535 := by have := radius_range i; omega
  have hi : i.val-u < m := by omega
  have bound : (i.val-u)*(96*n) + 2*(48*n) ≤ 131072 := by
    have h := Nat.mul_le_mul_right (96*n) hi
    rw [Nat.succ_mul] at h
    have := t.1
    omega
  have hr₀ := t.2.2 ⟨i.val-u,hi⟩
  dsimp only [row] at hr₀
  rw [show Fin.ofNat 480070 (i.val-u+u) = i by
      rw [Nat.sub_add_cancel il]; apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt] at hr₀
  have ql : q.val*2+e.toNat+1 ≤ 48 := by have := q.isLt; cases e <;> simp <;> omega
  have lt : j.val-v + shift n q e < 48*n := by
    have h := Nat.mul_le_mul_left n ql
    rw [Nat.mul_succ,Nat.mul_comm n 48] at h
    unfold shift
    omega
  have a (l : ℕ) (hl : l < (i.val-u)*(96*n)+2*(48*n)) :
      h (set (digit (result p) l)) ≤ (offset (routed p) l : ℤ) :=
    result_price p l (lt_of_lt_of_le hl bound)
  have f := checked hx hr a hr₀ _ lt
  obtain ⟨s,r⟩ := correct j jl jh q e (t.2.1 q e)
  rw [s,r,Int.toNat_of_nonneg ((show (0:ℤ) ≤ 14029 by decide).trans (lower i))] at f
  simp only [Pair,raw_price,and_set,or_set]
  exact bound_pair f

end FP.Five.Verify.Batch
