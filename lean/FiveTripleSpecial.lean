import FiveTripleMatrix
import FiveTripleRaw

/-! The three exceptional first-pair families for 33 ≤ k < 35.
An eleven-bit field selects a row of the book. The kernel checks both the
selected masks and the lower bound over all signed third centres. -/
namespace FP.Five.Test.Triple.Matrix
open FP.Five.Order FP.Five.Verify Centers

def selector (i : ℕ) : ℕ :=
  if i = 4 then 0x18a30c6608a18a30c2e0c10fc2002b0b81043206608a1043206085c1001f85c056 else
  if i = 23 then 0x8230460540a81502a0540a82304608c1182304608c1181502a08c1181502a0540a else
  0x4788ed1f2154788ecf923a416830f723241a8f51f21541a8f51d1f241882d191ee

def pick (i : I) (q : G) : Book.Row :=
  Fin.ofNat 1055 ((selector i.val >>> (11*q.val)) % 2048)

def Correct (i j : I) (q : G) :=
  let l := pick i q
  let u := Book.limit l - radius i - radius j
  Book.fst l = rep i ∧ Book.snd l = word j q ∧ u ≤ 131072 ∧
  allFar (table 33 2) 96 (rep i ^^^ word j q) u.toNat

instance (i j : I) (q : G) : Decidable (Correct i j q) := by
  unfold Correct
  infer_instance

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem selections : (∀ q, Correct 4 33 q) ∧ (∀ q, Correct 23 25 q) ∧ (∀ q, Correct 25 33 q) :=
  by decide +kernel

theorem selected (i j k : I) (q r : G) (b : Bool) (lk : 33 ≤ k.val) (hk : k.val < 35)
    (s : special 33 i.val j.val) :
    ∃ l : Book.Row, Book.fst l = rep i ∧ Book.snd l = word j q ∧
      Book.limit l ≤ radius i + radius j + radius k +
        rawWeight (rep i ^^^ word j q ^^^ flip b (word k r)) := by
  have c : Correct i j q := by
    rcases s.2 with ⟨a,d⟩|⟨a,d⟩|⟨a,d⟩
    · rw [show i = 4 from Fin.ext a,show j = 33 from Fin.ext d]
      exact selections.1 q
    · rw [show i = 23 from Fin.ext a,show j = 25 from Fin.ext d]
      exact selections.2.1 q
    · rw [show i = 25 from Fin.ext a,show j = 33 from Fin.ext d]
      exact selections.2.2 q
  obtain ⟨a,d,u,w⟩ := c
  refine ⟨_,a,d,?_⟩
  have hv : k.val-33+Batch.shift 2 r b < 96 := by
    unfold Batch.shift
    have := r.isLt
    cases b <;> simp <;> omega
  have bound : rep i ^^^ word j q < 2^56 := by
    have p : rep i < 2^40 := Nat.mod_lt _ (by decide)
    have t : word j q < 2^40 := by
      have h (f : ℕ → Bool) (m : ℕ) : pack f m < 2^m := by
        induction m with
        | zero => simp [pack]
        | succ m ih =>
          rw [pack]
          apply Nat.or_lt_two_pow
          · rw [pow_succ]; omega
          · rw [pow_succ]; split <;> omega
      exact h _ _
    exact (Nat.xor_lt_two_pow p t).trans (by decide)
  have p := far w hv bound (by omega)
  obtain ⟨e,f⟩ := Batch.correct k lk hk r b (template2 r b)
  rw [raw_dist,e,f] at p
  rw [raw_dist,dist,d_comm]
  unfold dist at p
  omega

end FP.Five.Test.Triple.Matrix
