import FiveVerifySeed
namespace FP.Five.Verify
open FP.Five.Order Test

def step (f : ℕ → ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 => f k (step f x k)

theorem step_ok {f : ℕ → ℕ → ℕ} {x : ℕ} (h : ∀ k y, Valid y → Valid (f k y))
    (e : Valid x) (n : ℕ) : Valid (step f x n) := by
  induction n with
  | zero => exact e
  | succ k ih => exact h k _ ih

/-- First extract selected representatives by shifting left in index order.
Fill duplicate positions, then reorder the resulting list by a butterfly
network. Soundness does not depend on how the controls were computed. -/
def gather (n d controls path : ℕ) :=
  let a := step (fun k x => pick 480071 (controls >>> k) (x >>> (56*2^k)) x) seed 19
  let b := pick n (stripe n 1) a 0
  let c := step (fun k x =>
    let j := d-1-k
    pick n (path >>> j) (x <<< (56*2^j)) x) b d
  step (fun k x =>
    let j := min k (2*d-2-k)
    let m := path >>> (k+d)
    pick n m (x >>> (56*2^j))
      (pick n (m <<< (56*2^j)) (x <<< (56*2^j)) x)) c (2*d-1)

theorem gather_ok (n d controls path : ℕ) : Valid (gather n d controls path) := by
  have z : Valid 0 := by intro i; simp [offset,digit,zero]
  apply step_ok
  · intro k y h
    exact copy (shift_r h _) (copy (shift_l h _) h _ _) _ _
  apply step_ok
  · intro k y h
    exact copy (shift_l h _) h _ _
  apply copy _ z
  apply step_ok _ seed_valid
  exact fun _ _ h => copy (shift_r h _) h _ _

end FP.Five.Verify
