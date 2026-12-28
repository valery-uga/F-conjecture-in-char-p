import FiveBuckets

/-! Stronger necessary conditions for a failing pair or triple test.
In particular two ordered centers can be compared only if both are
strictly cheaper than their weight and complementary weight. -/
namespace FP.Five.Test
open Centers
variable {x y : Set V} {a b r : ℤ}

theorem cap (x : Set V) : h x ≤ wt x := cost.cap _
theorem symm (x : Set V) : h xᶜ = h x := cost.symm _
theorem lip (x y : Set V) : h x ≤ h y + dist x y := cost.lip _ _

theorem rep_le (i : I) : h (set (rep i)) ≤ radius i := by
  have t := cost.bound (orbit i 0) (some (i,0),false)
  change h (orbit i 0) ≤ radius i + d weightAt (orbit i 0) (orbit i 0) at t
  rw [d_refl,add_zero,orbit,invariant] at t
  exact t

theorem word_le (i : I) (g : G) (b : Bool) :
    h (set (flip b (word i g))) ≤ radius i := by
  rw [flip_set,word_set,orbit]
  cases b <;> simp only [orient,Bool.false_eq_true,if_false,if_true,symm,invariant]
  all_goals exact rep_le i

theorem diff_size (x y : Set V) :
    wt (x \ y) + wt (y \ x) = dist x y ∧
    wt (x \ y) + wt (x ∩ y) = wt x ∧
    wt (y \ x) + wt (x ∩ y) = wt y ∧
    wt (x ∩ y) + wt (x ∪ y)ᶜ + dist x y = 56212 := by
  classical
  rw [← total]
  unfold wt dist d weight
  simp only [← Finset.sum_add_distrib]
  refine ⟨?_,?_,?_,?_⟩ <;> apply Finset.sum_congr rfl <;> intro i _
  all_goals by_cases u : i ∈ x <;> by_cases v : i ∈ y <;> simp [u,v,diff]

theorem estimates (x y : Set V) :
    h (x ∩ y) ≤ h x + wt (x \ y) ∧
    h (x ∪ y) ≤ h x + wt (y \ x) := by
  have a : diff (x ∩ y) x = x \ y := by ext; simp [diff]; tauto
  have b : diff (x ∪ y) x = y \ x := by ext; simp [diff]; tauto
  have p := lip (x ∩ y) x
  have q := lip (x ∪ y) x
  unfold dist d at p q
  rw [a] at p
  rw [b] at q
  exact ⟨p,q⟩

theorem cap_improves (hx : h x ≤ a) (bad : a+b < h (x ∩ y) + h (x ∪ y)) :
    b < wt y ∧ b < wt yᶜ ∧ b < a + dist x y := by
  obtain ⟨s,_,t,u⟩ := diff_size x y
  obtain ⟨e,f⟩ := estimates x y
  have m := cap (x ∩ y)
  have n := cap (x ∪ y)ᶜ
  rw [symm] at n
  have := wt_compl y
  omega

theorem not_nested (hx : h x ≤ a) (hy : h y ≤ b)
    (bad : a+b < h (x ∩ y) + h (x ∪ y)) : 1081 ≤ wt (x \ y) := by
  by_cases e : x ⊆ y
  · rw [Set.inter_eq_self_of_subset_left e,Set.union_eq_self_of_subset_left e] at bad
    omega
  have ne : x \ y ≠ ∅ := fun h => e (Set.sdiff_eq_empty.mp h)
  have lt := dist_strict ne
  simpa [dist,d,diff] using lt

def HardPair (x y : Set V) (a b : ℤ) : Prop :=
  a < wt x ∧ a < wt xᶜ ∧ b < wt y ∧ b < wt yᶜ ∧ b < a + dist x y ∧
  1081 ≤ wt (x \ y) ∧ 1081 ≤ wt (y \ x) ∧
  a+b+2162+(wt x-wt y) < 56212 ∧ a+b+2162+(wt y-wt x) < 56212

theorem hard_pair (hx : h x ≤ a) (hy : h y ≤ b)
    (bad : a+b < h (x ∩ y) + h (x ∪ y)) : HardPair x y a b := by
  have bad' : b+a < h (y ∩ x) + h (y ∪ x) := by
    rwa [add_comm b,Set.inter_comm,Set.union_comm]
  obtain ⟨a1,a2,_⟩ := cap_improves hy bad'
  obtain ⟨b1,b2,b3⟩ := cap_improves hx bad
  have n := not_nested hx hy bad
  have m := not_nested hy hx bad'
  have := pair_budget x y
  obtain ⟨s,t,u,_⟩ := diff_size x y
  exact ⟨a1,a2,b1,b2,b3,n,m,by omega,by omega⟩

theorem high_rows {i j : I} (p : HardPair x y (radius i) (radius j)) :
    i.val < 191196 ∨ j.val < 395589 := by
  have h : radius 191196 + radius 395589 + 2162 ≥ 56212 := by decide +kernel
  by_contra! t
  have := radius_order 191196 i (show 191196 ≤ i.val from t.1)
  have := radius_order 395589 j (show 395589 ≤ j.val from t.2)
  unfold HardPair at p
  omega

theorem bound_pair (p : h (x ∩ y) + h (x ∪ y) ≤ r) : pairOK x y r := by
  obtain ⟨i,hi⟩ := cost.attain (x ∩ y)
  obtain ⟨j,hj⟩ := cost.attain (x ∪ y)
  refine ⟨i,j,?_⟩
  change h (x ∩ y) = price (x ∩ y) i at hi
  change h (x ∪ y) = price (x ∪ y) j at hj
  rwa [← hi,← hj]

theorem bound_triple (p : flags h x y ≤ r) : tripleOK x y r := by
  obtain ⟨i,hi⟩ := cost.attain (x ∩ y)
  obtain ⟨j,hj⟩ := cost.attain (x \ y)
  obtain ⟨k,hk⟩ := cost.attain (y \ x)
  obtain ⟨l,hl⟩ := cost.attain (x ∪ y)
  refine ⟨i,j,k,l,?_⟩
  change h (x ∩ y) = price (x ∩ y) i at hi
  change h (x \ y) = price (x \ y) j at hj
  change h (y \ x) = price (y \ x) k at hk
  change h (x ∪ y) = price (x ∪ y) l at hl
  rwa [← hi,← hj,← hk,← hl]

end FP.Five.Test
