import FiveTestPacked

/-! A pair of kernel checks on the packed data verifies a lower bound
against all 480,070 representatives, without listing any of them. -/
namespace FP.Five.Test
open FP.Five.Order Centers

def lowerCheck (y r : ℕ) :=
  allFar rows.1 24 y (r-14029) ∧ allFar rows.2 (480070-24) y (r-15086)
instance (y r : ℕ) : Decidable (lowerCheck y r) := by unfold lowerCheck; infer_instance

theorem lane_eq (i : I) : set (lane i) = set (rep i) := by
  ext v
  change (lane i).testBit v.val = true ↔ (lane i % 2^40).testBit v.val = true
  rw [Nat.testBit_mod_two_pow,decide_eq_true v.isLt,Bool.true_and]

theorem lower_sound {y r : ℕ} (hy : y < 2^56) (ht : r ≤ 131072)
    (l : lowerCheck y r) (i : I) :
    (r : ℤ) ≤ radius i + dist (set y) (set (rep i)) := by
  rw [← lane_eq,show dist (set y) (set (lane i)) = dist (set (lane i)) (set y) from d_comm _ _ _]
  by_cases t : i.val < 24
  · have k := far l.1 t hy (by omega)
    rw [raw_dist] at k
    have e : lane i = digit rows.1 i.val := by simp [lane,digit,t]
    rw [early_radius i t,e]
    omega
  · have q : i.val - 24 < 480070 - 24 := by have := i.isLt; omega
    have k := far l.2 q hy (by omega)
    rw [raw_dist] at k
    have e : lane i = digit rows.2 (i.val-24) := by simp [lane,digit,t]
    rw [late_radius i (by omega),e]
    omega

def LowerBound (s : Set V) (r : ℤ) :=
  ∀ i : I, r ≤ radius i + dist s (set (rep i))

theorem lowered {y r : ℕ} (hy : y < 2^56) (ht : r ≤ 131072) (l : lowerCheck y r) :
    LowerBound (set y) r := lower_sound hy ht l

theorem orbit_lower {x : Set V} {t : ℤ}
    (f : ∀ g, LowerBound (pull g x) t ∧ LowerBound (pull g x)ᶜ t)
    (k : I) (g : G) (b : Bool) :
    t ≤ radius k + dist x (orient b (orbit k g)) := by
  rw [← pull_d (inv g),pull_orient,
    show pull (inv g) (orbit k g) = set (rep k) from pull_inv g _]
  cases b
  · exact (f _).1 k
  · change t ≤ radius k + d weightAt _ (set (rep k))ᶜ
    rw [← d_compl,compl_compl]
    exact (f _).2 k

theorem orbit_test {x u v : ℕ} (f : ∀ g : G,
    (∀ j : V, x.testBit (act g j).val = u.testBit j.val) ∨
    (∀ j : V, x.testBit (act g j).val = v.testBit j.val)) (g : G) :
    pull g (set x) = set u ∨ pull g (set x) = set v := by
  rcases f g with t|t
  · left; ext j
    change x.testBit (act g j).val = true ↔ u.testBit j.val = true
    rw [t]
  · right; ext j
    change x.testBit (act g j).val = true ↔ v.testBit j.val = true
    rw [t]

end FP.Five.Test
