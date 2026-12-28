import FiveTripleFilter

/-! The pair input below agrees verbatim with the pair field of
Five.Test.Reduced. The smaller triple scan recovers the entire old
witness test, including for triples with no minimum violation. -/
namespace FP.Five.Test.Triple
open Centers

def PairScan : Prop :=
  ∀ (i j : I), i ≤ j → i.val < 191196 ∨ j.val < 395589 →
    ∀ (q : G), First j q → ∀ (b : Bool),
    let x := rep i
    let y := flip b (word j q)
    Hit i (flip b x) j q (56211-radius i) →
    HardPair (set x) (set y) (radius i) (radius j) →
    radius i + radius j < twoBound (set x) (set y) (radius i) (radius j) →
    ∃ k l, rawPrice (x &&& y) k + rawPrice (x ||| y) l ≤ radius i + radius j

private theorem pair_first (s : PairScan) (i j : I) (ij : i ≤ j) (q : G) (fq : First j q)
    (b : Bool) :
    let x := set (rep i)
    let y := set (flip b (word j q))
    h (x ∩ y) + h (x ∪ y) ≤ radius i + radius j := by
  intro x y
  by_contra! bad
  have hx : h x ≤ radius i := rep_le i
  have hy : h y ≤ radius j := word_le j q b
  have p := hard_pair hx hy bad
  have t := pair_budget x y
  have a : radius i + radius j + rawWeight (rep i ^^^ flip b (word j q)) < 56212 := by
    rw [raw_dist]; change radius i + radius j + dist x y < 56212; omega
  obtain ⟨k,l,hkl⟩ := s i j ij (high_rows p) q fq b
    (hit i j ij q b _ _ a) p (bad.trans_le (to_two hx hy))
  rw [raw_price,raw_price,and_set,or_set] at hkl
  exact (not_le.mpr bad) ((add_le_add (upper _ k) (upper _ l)).trans hkl)

private theorem pair_arbitrary (s : PairScan) (i j : I) (ij : i ≤ j)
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
    obtain ⟨u,fu,eu⟩ := first_exists j (mul q (inv p))
    have w := pair_first s i j ij u fu e
    dsimp only at w
    rw [eu,flip_set,word_set] at w
    exact w
  cases a
  · exact test b
  · have o : orient b (orbit j q) = (orient (!b) (orbit j q))ᶜ := by
      cases b <;> simp [orient]
    rw [o]
    change h ((orbit i p)ᶜ ∩ _) + h ((orbit i p)ᶜ ∪ _) ≤ _
    have s (x : Set V) : h xᶜ = h x := cost.symm _
    rw [← Set.compl_union,← Set.compl_inter,s,s,add_comm]
    exact test _

theorem pair_test (s : PairScan) : cost.PairTest := by
  have trivial (b : Bool) : ¬Proper (cost.S (none,b)) := by
    change ¬Proper (orient b ∅)
    cases b <;> simp [orient,Proper]
  apply cost.pair_of_proper
  rintro ⟨_|⟨i,p⟩,a⟩ ⟨_|⟨j,q⟩,b⟩ hi hj
  · exact (trivial _ hi).elim
  · exact (trivial _ hi).elim
  · exact (trivial _ hj).elim
  rcases le_total i j with f|f
  · exact pair_arbitrary s i j f p q a b
  · rw [Set.inter_comm,Set.union_comm,add_comm (cost.r _)]
    exact pair_arbitrary s j i f q p b a

theorem reduced (p : PairScan) (s : Scan) : Reduced := by
  refine ⟨p,?_⟩
  intro i j k _ _ _ q r _ _ b x y z u _ _
  simp only [raw_price,and_set,or_set,reverse_set]
  apply bound_triple
  have hx : h (set x) ≤ radius i := rep_le i
  have hy : h (set y) ≤ radius j := word_le j q false
  have hd : h (diff (set x) (set y)) ≤ u := by
    unfold u
    rw [raw_dist,xor_set]
    exact (lip _ (set z)).trans (add_le_add (word_le k r b) le_rfl)
  exact (sides (pair_test p) s _ _).trans (add_le_add (add_le_add hx hy) hd)

theorem scan_of_reduced (v : Reduced) : Scan := by
  intro i j k ij jk t q r fq fr b x y z u a d e hit g _ _
  exact Or.inl (Or.inr (v.triples i j k ij jk t q r fq fr b hit g.1))

theorem criterion : Reduced ↔ PairScan ∧ Scan :=
  ⟨fun v => ⟨v.pairs,scan_of_reduced v⟩,fun v => reduced v.1 v.2⟩

end FP.Five.Test.Triple
