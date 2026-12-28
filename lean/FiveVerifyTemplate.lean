import FiveVerifyGrid

/-! The template contains all 48 oriented images of a contiguous interval
of rows. It is checked against the original masks and prices in parallel. -/
namespace FP.Five.Verify.Batch
open FP.Five.Order Test

def shift (n : ℕ) (q : G) (e : Bool) := n*(q.val*2+e.toNat)

def expected (z n : ℕ) (q : G) (e : Bool) :=
  let x := slide n z q 40
  if e then x ^^^ stripe n full else x

def template (y start n : ℕ) (q : G) (e : Bool) :=
  let z := slab seed start n
  let m := slab y (shift n q e) n
  m &&& stripe n full = expected z n q e &&& stripe n full ∧ field m n = field z n

instance (y start n : ℕ) (q : G) (e : Bool) : Decidable (template y start n q e) := by
  unfold template; infer_instance

theorem mask_low (x : ℕ) : set (x &&& full) = set x := by
  rw [and_set,set_full,Set.inter_univ]

theorem correct {y start n : ℕ} (j : I) (a : start ≤ j.val) (b : j.val < start+n)
    (q : G) (e : Bool) (t : template y start n q e) :
    set (digit y (j.val-start+shift n q e)) = set (flip e (word j q)) ∧
    (offset y (j.val-start+shift n q e) : ℤ) = radius j := by
  let k := j.val-start
  have hk : k<n := by unfold k; omega
  have ek : k+start = j.val := by unfold k; omega
  obtain ⟨u,v⟩ := t
  have p := congrArg (fun x => set (digit x k)) u
  have f := congrArg (fun x => digit x k) v
  let z := slab seed start n
  let m := slab y (shift n q e) n
  change set (digit (m &&& stripe n full) k) =
    set (digit (expected z n q e &&& stripe n full) k) at p
  change digit (field m n) k = digit (field z n) k at f
  rw [Order.band,Order.band,at_stripe hk (by decide : full < 2^56),mask_low,mask_low] at p
  rw [at_field m hk,at_field z hk,offset,offset] at f
  have d : digit z k = rep j + (radius j).toNat * 2^40 := by
    rw [show z = slab seed start n from rfl,slab_at _ _ _ hk,ek,seed_at]
  have r : rep j < 2^40 := Nat.mod_lt _ (by decide)
  have h : set (digit z k) = set (rep j) := by
    rw [← mask_low (digit z k),show full = 2^40-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,
      d,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt r]
  have eq : set (digit (expected z n q e) k) = set (flip e (word j q)) := by
    rw [flip_set,word_set]
    cases e
    · exact (slide_set n z q hk).trans (congrArg (pull q) h)
    · change set (digit (slide n z q 40 ^^^ stripe n full) k) = (orbit j q)ᶜ
      rw [bxor,at_stripe hk (by decide : full < 2^56)]
      change set (reverse (digit (slide n z q 40) k)) = _
      rw [reverse_set,slide_set _ _ _ hk,h]
      rfl
  have em : digit m k = digit y (k+shift n q e) := slab_at _ _ _ hk
  rw [em] at p f
  refine ⟨p.trans eq,?_⟩
  change ((digit y (k+shift n q e) >>> 40 : ℕ) : ℤ) = radius j
  rw [f,d,Nat.shiftRight_eq_div_pow]
  have := radius_range j
  omega

end FP.Five.Verify.Batch
