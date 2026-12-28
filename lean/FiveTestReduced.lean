import FiveTestFlags

/-! It suffices to supply witnesses on the reduced domains below.
The proof returns the original full Buckets proposition. -/
namespace FP.Five.Test
open Centers

structure Reduced : Prop where
  pairs : ∀ (i j : I), i ≤ j → i.val < 191196 ∨ j.val < 395589 →
    ∀ (q : G), First j q → ∀ (b : Bool),
    let x := rep i
    let y := flip b (word j q)
    Hit i (flip b x) j q (56211-radius i) →
    HardPair (set x) (set y) (radius i) (radius j) →
    radius i + radius j < twoBound (set x) (set y) (radius i) (radius j) →
    ∃ k l, rawPrice (x &&& y) k + rawPrice (x ||| y) l ≤ radius i + radius j
  triples : ∀ (i j k : I), i ≤ j → j ≤ k → radius i + 2*radius j < 56212 →
    ∀ (q r : G), First j q → First k r → ∀ (b : Bool),
    let x := rep i
    let y := word j q
    let z := flip b (word k r)
    let u := radius k + rawWeight (x ^^^ y ^^^ z)
    Hit j (flip b (x ^^^ y)) k r (56211-(radius i + radius j)) →
    HardTriple (set x) (set y) (radius i) (radius j) u →
    ∃ a d e f, rawPrice (x &&& y) a + rawPrice (x &&& reverse y) d +
      rawPrice (y &&& reverse x) e + rawPrice (x ||| y) f ≤ radius i + radius j + u

theorem pairs (s : Reduced) (i j : I) (ij : i ≤ j) (q : G) (fq : First j q)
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
  obtain ⟨k,l,hkl⟩ := s.pairs i j ij (high_rows p) q fq b
    (hit i j ij q b _ _ a) p (bad.trans_le (to_two hx hy))
  rw [raw_price,raw_price,and_set,or_set] at hkl
  exact (not_le.mpr bad) ((add_le_add (upper _ k) (upper _ l)).trans hkl)

theorem buckets (s : Reduced) : Buckets := by
  constructor
  · intro i j ij q fq b x y _
    simp only [raw_price,and_set,or_set]
    exact bound_pair (pairs s i j ij q fq b)
  · intro i j k ij jk hr q r fq fr b x y z t hit₀
    let u := radius k + rawWeight (x ^^^ y ^^^ z)
    have te : t = radius i + radius j + u := by unfold t u; omega
    rw [te]
    by_cases small : flags h (set x) (set y) ≤ radius i + radius j + u
    · simp only [raw_price,and_set,or_set,reverse_set]
      exact bound_triple small
    have hx : h (set x) ≤ radius i := rep_le i
    have hy : h (set y) ≤ radius j := word_le j q false
    have hd : h (diff (set x) (set y)) ≤ u := by
      unfold u
      rw [raw_dist,xor_set]
      exact (lip _ (set z)).trans (add_le_add (word_le k r b) le_rfl)
    have e : set (flip true (word j q)) = (set y)ᶜ := reverse_set _
    have p := pairs s i j ij q fq false
    have t₁ := pairs s i j ij q fq true
    dsimp only at t₁
    rw [e] at t₁
    have ht := hard_triple hx hy hd p t₁ (lt_of_not_ge small)
    exact s.triples i j k ij jk hr q r fq fr b hit₀ ht

end FP.Five.Test
