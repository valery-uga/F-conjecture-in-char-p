import FiveValues
/-!
The reduction used by the characteristic-five verifier. Only two families
of finite witness checks remain. In both tests a witness means one concrete
center and orientation per flag. No hypothesis invokes the unknown minimum.
-/
namespace FP.Five
open Centers

noncomputable def price (X : Set V) (i : Index) := rad i + dist X (sub i)

def pairOK (X Y : Set V) (r : ℤ) : Prop :=
  ∃ a b, price (X ∩ Y) a + price (X ∪ Y) b ≤ r

def tripleOK (X Y : Set V) (r : ℤ) : Prop :=
  ∃ a b c d, price (X ∩ Y) a + price (X \ Y) b + price (Y \ X) c + price (X ∪ Y) d ≤ r

/-- Exactly the tests after fixing the first orbit representative, sorting
indices, reducing complements, and discarding cases at or beyond the budget. -/
structure Tests : Prop where
  pairs : ∀ (i j : I), i ≤ j → ∀ (q : G) (b : Bool),
    let X := set (rep i)
    let Y := orient b (orbit j q)
    radius i + radius j + dist X Y < 56212 →
    pairOK X Y (radius i + radius j)
  triples : ∀ (i j k : I), i ≤ j → j ≤ k → ∀ (q r : G) (b : Bool),
    let X := set (rep i)
    let Y := orbit j q
    let Z := orient b (orbit k r)
    let t := radius i + radius j + radius k + dist (diff X Y) Z
    t < 56212 → tripleOK X Y t

theorem pair_budget (X Y : Set V) : h (X ∩ Y) + h (X ∪ Y) + dist X Y ≤ 56212 := by
  classical
  have t : wt (X ∩ Y) + wt (X ∪ Y)ᶜ + dist X Y = 56212 := by
    rw [← total]
    unfold wt dist d weight
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases a : i ∈ X <;> by_cases b : i ∈ Y <;> simp [diff,a,b]
  have a : h (X ∩ Y) ≤ wt (X ∩ Y) := cost.cap _
  have b : h (X ∪ Y)ᶜ ≤ wt (X ∪ Y)ᶜ := cost.cap _
  have c : h (X ∪ Y)ᶜ = h (X ∪ Y) := cost.symm _
  omega

theorem triple_budget (X Y : Set V) : flags h X Y ≤ 56212 :=
  (cost.flags_bound X Y).trans_eq total

theorem upper (X : Set V) (i : Index) : h X ≤ price X i := cost.bound X i

theorem pair_small (t : Tests) (i j : I) (ij : i ≤ j) (q : G) (b : Bool) :
    h (set (rep i) ∩ orient b (orbit j q)) + h (set (rep i) ∪ orient b (orbit j q)) ≤
      radius i + radius j := by
  let X := set (rep i)
  let Y := orient b (orbit j q)
  by_cases f : radius i + radius j + dist X Y < 56212
  · obtain ⟨a,c,l⟩ := t.pairs i j ij q b f
    exact le_trans (add_le_add (upper _ a) (upper _ c)) l
  · change h (X ∩ Y) + h (X ∪ Y) ≤ _
    have := pair_budget X Y
    omega

theorem triple_small (t : Tests) (i j k : I) (ij : i ≤ j) (jk : j ≤ k)
    (q r : G) (b : Bool) :
    flags h (set (rep i)) (orbit j q) ≤ radius i + radius j + radius k +
      dist (diff (set (rep i)) (orbit j q)) (orient b (orbit k r)) := by
  let X := set (rep i)
  let Y := orbit j q
  let Z := orient b (orbit k r)
  by_cases f : radius i + radius j + radius k + dist (diff X Y) Z < 56212
  · obtain ⟨a,c,d,e,l⟩ := t.triples i j k ij jk q r b f
    exact le_trans (add_le_add (add_le_add (add_le_add
      (upper _ a) (upper _ c)) (upper _ d)) (upper _ e)) l
  · exact (triple_budget _ _).trans (le_of_not_gt f)

theorem pull_pair (g : G) (X Y : Set V) :
    h (pull g X ∩ pull g Y) + h (pull g X ∪ pull g Y) = h (X ∩ Y) + h (X ∪ Y) :=
  congrArg₂ (· + ·) (invariant g (X ∩ Y)) (invariant g (X ∪ Y))

theorem pull_flags (g : G) (X Y : Set V) :
    flags h (pull g X) (pull g Y) = flags h X Y := by
  unfold flags
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (invariant g (X ∩ Y)) (invariant g (X \ Y)))
      (invariant g (Y \ X))) (invariant g (X ∪ Y))

theorem swap_flags (X Y : Set V) : flags h X Y = flags h Y X := by
  unfold flags
  rw [Set.inter_comm X Y,Set.union_comm X Y]
  omega

theorem flip_flags (X Y : Set V) : flags h Xᶜ Y = flags h X Y := by
  have a : Xᶜ ∩ Y = Y \ X := by ext; simp; tauto
  have b : Xᶜ \ Y = (X ∪ Y)ᶜ := by ext; simp
  have c : Y \ Xᶜ = X ∩ Y := by ext; simp; tauto
  have d : Xᶜ ∪ Y = (X \ Y)ᶜ := by ext; simp; tauto
  have s (x : Set V) : h xᶜ = h x := cost.symm _
  unfold flags
  rw [a,b,c,d,s,s]
  omega

theorem orient_flags (X Y : Set V) (a b : Bool) :
    flags h (orient a X) (orient b Y) = flags h X Y := by
  cases a <;> cases b <;> simp only [orient,Bool.false_eq_true,if_false,if_true,flip_flags]
  all_goals rw [swap_flags,flip_flags,swap_flags]

theorem orient_dist (X Y Z : Set V) (a b c : Bool) :
    dist (diff (orient a X) (orient b Y)) (orient c Z) =
    dist (diff X Y) (orient (a ^^ b ^^ c) Z) := by
  unfold dist d
  congr 1
  ext v
  cases a <;> cases b <;> cases c <;> simp [diff,orient] <;> tauto

theorem pair_normalize (t : Tests) (i j : I) (ij : i ≤ j)
    (p q : G) (a b : Bool) :
    h (orient a (orbit i p) ∩ orient b (orbit j q)) +
      h (orient a (orbit i p) ∪ orient b (orbit j q)) ≤ radius i + radius j := by
  have test (e : Bool) :
      h (orbit i p ∩ orient e (orbit j q)) + h (orbit i p ∪ orient e (orbit j q)) ≤
      radius i + radius j := by
    rw [← pull_pair (inv p),pull_orient,translate (inv p) q]
    change h (pull (inv p) (pull p (set (rep i))) ∩ _) +
      h (pull (inv p) (pull p (set (rep i))) ∪ _) ≤ _
    rw [pull_inv]
    exact pair_small t i j ij _ e
  cases a
  · exact test b
  · have o : orient b (orbit j q) = (orient (!b) (orbit j q))ᶜ := by
      cases b <;> simp [orient]
    rw [o]
    change h ((orbit i p)ᶜ ∩ _) + h ((orbit i p)ᶜ ∪ _) ≤ _
    have s (x : Set V) : h xᶜ = h x := cost.symm _
    rw [← Set.compl_union,← Set.compl_inter,s,s,add_comm]
    exact test _

theorem triple_normalize (t : Tests) (i j k : I) (ij : i ≤ j) (jk : j ≤ k)
    (p q r : G) (a b c : Bool) :
    flags h (orient a (orbit i p)) (orient b (orbit j q)) ≤ radius i + radius j + radius k +
      dist (diff (orient a (orbit i p)) (orient b (orbit j q))) (orient c (orbit k r)) := by
  rw [orient_flags,orient_dist,← pull_flags (inv p),← pull_d (inv p)]
  have e : pull (inv p) (orbit i p) = set (rep i) := pull_inv p _
  have f : pull (inv p) (diff (orbit i p) (orbit j q)) =
      diff (pull (inv p) (orbit i p)) (pull (inv p) (orbit j q)) := rfl
  rw [f,e,pull_orient,translate (inv p) q,translate (inv p) r]
  exact triple_small t i j k ij jk _ _ _

theorem conclusion (t : Tests) : cost.PairTest ∧ cost.TripleTest idx := by
  have trivial (b : Bool) : ¬Proper (cost.S (none,b)) := by
    change ¬Proper (orient b ∅)
    cases b <;> simp [orient,Proper]
  constructor
  · apply cost.pair_of_proper
    rintro ⟨_|⟨i,p⟩,a⟩ ⟨_|⟨j,q⟩,b⟩ hi hj
    · exact (trivial _ hi).elim
    · exact (trivial _ hi).elim
    · exact (trivial _ hj).elim
    rcases le_total i j with f|f
    · exact pair_normalize t i j f p q a b
    · rw [Set.inter_comm,Set.union_comm,add_comm (cost.r _)]
      exact pair_normalize t j i f q p b a
  · rintro ⟨_|⟨i,p⟩,a⟩ ⟨_|⟨j,q⟩,b⟩ ⟨_|⟨k,r⟩,c⟩ hi hj hk ij jk
    all_goals first
      | exact (trivial _ hi).elim
      | exact (trivial _ hj).elim
      | exact (trivial _ hk).elim
      | exact triple_normalize t i j k ij jk p q r a b c

/-- Characteristic-five numerical conclusion, conditional solely on the
two explicitly bounded finite checks. -/
theorem f_nef (t : Tests) (A B C D : Set V)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (hd : D = (A ∪ B ∪ C)ᶜ) :
    h A + h B + h C + h D ≤ h (A ∪ B) + h (A ∪ C) + h (B ∪ C) :=
  cost.four_flags (cost.weighted (conclusion t).1 idx (conclusion t).2) A B C D ab ac bc hd

end FP.Five
