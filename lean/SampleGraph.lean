import SampleClique

/-!
Complete the graph lemma by a counting argument. A disjoint pair
forces every other active edge to meet one of its two members in a
defining vertex. This gives at most six active edges directly.
-/
namespace FP.Sample
open Finset FP.Matching
noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {T R : Finset (Point F)} {a b c : Edge T R}
    {Y : Face T} {S : Finset (Edge T R)}

abbrev amount (Y : Face T) (a : Edge T R) := correction (weight T) a.val Y
abbrev activeSet (R : Finset (Point F)) (Y : Face T) :=
  active (weight T) (Subtype.val : Edge T R → Face T) Y

theorem mem_active (ha : a ∈ activeSet R Y) : Lit Y a := by
  have h : 0 < max 0 (0.0405 - μ (a.val \ Y)) := (mem_filter.mp ha).2
  exact sub_pos.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl _))

theorem amount_eq (ha : Lit Y a) : amount Y a = 0.0405 - μ (a.val \ Y) :=
  max_eq_right (sub_nonneg.mpr (le_of_lt ha))

theorem amount_le (Y : Face T) (a : Edge T R) : amount Y a ≤ 0.0405 := by
  apply max_le (by norm_num)
  exact sub_le_self _ (mass_nonneg (weight_nn T) _)

theorem sum_amount_le (Y : Face T) (S : Finset (Edge T R)) :
    ∑ i ∈ S, amount Y i ≤ S.card * 0.0405 := by
  have h := sum_le_sum (s:=S) fun a _ => amount_le Y a
  rwa [sum_const,nsmul_eq_mul] at h

theorem active_restrict (R : Finset (Point F)) (Y : Face T) :
    ∑ i ∈ activeSet R Y, amount Y i = ∑ i : Edge T R, amount Y i := by
  apply sum_filter_of_ne
  exact fun a _ ha => lt_of_le_of_ne (c_nonneg _ _ _) (Ne.symm ha)

theorem four_incidence (g : Good T R) (hp : 0 < T.card) (hy : Kept R Y)
    (x : Marks T) : ((activeSet R Y).filter fun i => x ∈ i.val).card ≤ 4 := by
  apply clique_bound g hp hy
  refine ⟨fun a ha => mem_active (mem_filter.mp ha).1,?_⟩
  intro a ha b hb
  exact ⟨x,mem_inter.mpr ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩⟩

theorem distinct_disjoint (g : Good T R) (hp : 0 < T.card) (hy : Kept R Y)
    (hs : ∀ a ∈ S, Lit Y a) (hn : 5 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ Disjoint a.val b.val := by
  by_contra! h
  have hc : Clique Y S := by
    refine ⟨hs,?_⟩
    intro a ha b hb
    by_cases he : a = b
    · subst b
      rw [inter_self]
      by_contra hn'
      have hh := base_size g a
      rw [not_nonempty_iff_eq_empty.mp hn'] at hh
      norm_num [μ,Matching.mass] at hh
    · exact not_disjoint_iff_nonempty_inter.mp (h a ha b hb he)
  have := clique_bound g hp hy hc
  omega

theorem triple_budget (g : Good T R) (hy : Kept R Y)
    (hab : Disjoint a.val b.val) (c : Edge T R) :
    3*0.9895 ≤ 2.098 + μ (a.val ∩ c.val) + μ (b.val ∩ c.val) +
      μ (a.val \ Y) + μ (b.val \ Y) + μ (c.val \ Y) := by
  let X := a.val ∪ b.val ∪ c.val
  have hcov : μ X ≤ μ Y + μ (X \ Y) := cover (weight_nn T) (by
    intro x hx
    by_cases he : x ∈ Y
    · exact mem_union_left _ he
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,he⟩))
  have hdisj : μ (a.val ∪ b.val) = μ a.val + μ b.val := mass_union _ hab
  unfold X at hcov
  linarith only [hcov,hy.1,hdisj,base_size g a,base_size g b,base_size g c,
    valuation (a.val ∪ b.val) c.val,overlap_cover a.val b.val c.val,
    minus_cover a.val b.val Y,minus_cover (a.val ∪ b.val) c.val Y]

theorem forced_neighbor (g : Good T R) (hy : Kept R Y)
    (la : Lit Y a) (lb : Lit Y b) (lc : Lit Y c)
    (hab : Disjoint a.val b.val) : Near a c ∨ Near b c := by
  by_contra! h
  unfold Lit at la lb lc
  linarith only [triple_budget g hy hab c,away_small g h.1,away_small g h.2,la,lb,lc]

theorem triple_amount (g : Good T R) (hy : Kept R Y)
    (la : Lit Y a) (lb : Lit Y b) (lc : Lit Y c)
    (hab : Disjoint a.val b.val) (hc : ¬Near a c) (hbc : b ≠ c) :
    amount Y a + amount Y b + amount Y c ≤ 0.0405 := by
  rw [amount_eq la,amount_eq lb,amount_eq lc]
  linarith only [triple_budget g hy hab c,away_small g hc,pair_cap g hbc]

open scoped Classical

theorem two_neighbors (g : Good T R) (hp : 0 < T.card) (hy : Kept R Y)
    (la : Lit Y a) (hs : ∀ i ∈ S, Lit Y i) (ha : a ∉ S) :
    (S.filter (Near a)).card ≤ 2 := by
  by_contra! h
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp h
  obtain ⟨hi,h1⟩ := mem_filter.mp hi
  obtain ⟨hj,h2⟩ := mem_filter.mp hj
  obtain ⟨hk,h3⟩ := mem_filter.mp hk
  exact no_three_near g hp hy la (hs i hi) (hs j hj) (hs k hk)
    (fun e => ha (e.symm ▸ hi)) (fun e => ha (e.symm ▸ hj)) (fun e => ha (e.symm ▸ hk))
    hij hik hjk h1 h2 h3

/-- A disjoint pair a,b gives at most two other active neighbours of
each. Among at least three other edges, choose c not adjacent to a. -/
theorem six_active (g : Good T R) (hp : 0 < T.card) (hy : Kept R Y)
    (hs : ∀ i ∈ S, Lit Y i) (hn : 5 ≤ S.card)
    (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b) (hab : Disjoint a.val b.val) :
    S.card ≤ 6 ∧ ∃ c ∈ S, a ≠ c ∧ b ≠ c ∧ ¬Near a c := by
  let U := S \ {a,b}
  have hu : ∀ i ∈ U, Lit Y i := fun i hi => hs i (mem_sdiff.mp hi).1
  have huc : U.card + 2 = S.card := by
    have h := card_sdiff_add_card_eq_card (insert_subset ha (singleton_subset_iff.mpr hb))
    rwa [card_eq_two.mpr ⟨a,b,hne,rfl⟩] at h
  have h₁ := two_neighbors g hp hy (hs a ha) hu (by simp [U])
  have h₂ := two_neighbors g hp hy (hs b hb) hu (by simp [U])
  constructor
  · have hsub : U ⊆ U.filter (Near a) ∪ U.filter (Near b) := by
      intro i hi
      rcases forced_neighbor g hy (hs a ha) (hs b hb) (hu i hi) hab with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    omega
  · have hnot : ¬ U ⊆ U.filter (Near a) := by intro h; have := card_le_card h; omega
    obtain ⟨c,hc,hc'⟩ := not_subset.mp hnot
    obtain ⟨hcs,hne'⟩ := mem_sdiff.mp hc
    simp only [mem_insert,mem_singleton,not_or] at hne'
    exact ⟨c,hcs,Ne.symm hne'.1,Ne.symm hne'.2,fun h => hc' (mem_filter.mpr ⟨hc,h⟩)⟩

theorem total_amount (g : Good T R) (hp : 0 < T.card) (hy : Kept R Y) :
    ∑ i : Edge T R, amount Y i ≤ 4 * 0.0405 := by
  rw [← active_restrict]
  let S := activeSet R Y
  have lit : ∀ i ∈ S, Lit Y i := fun _ hi => mem_active hi
  by_cases h5 : 5 ≤ S.card
  · obtain ⟨a,ha,b,hb,hab,hdis⟩ := distinct_disjoint g hp hy lit h5
    obtain ⟨h6,c,hc,hac,hbc,hfar⟩ := six_active g hp hy lit h5 ha hb hab hdis
    have hsub : ({a,b,c} : Finset _) ⊆ S :=
      insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
    have hcard : (S \ {a,b,c}).card ≤ 3 := by
      rw [card_sdiff_of_subset hsub,card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩]
      omega
    have hcard' : ((S \ {a,b,c}).card:ℚ) ≤ 3 := by exact_mod_cast hcard
    have ht := triple_amount g hy (lit _ ha) (lit _ hb) (lit _ hc) hdis hfar hbc
    have hu : (∑ i ∈ ({a,b,c} : Finset _), amount Y i) ≤ 0.0405 := by
      rw [sum_insert (by simp [hab,hac]), sum_insert (by simp [hbc]), sum_singleton]
      linarith only [ht]
    rw [← sum_sdiff hsub]
    linarith only [hu,hcard',sum_amount_le Y (S \ {a,b,c})]
  · have h4 : (S.card:ℚ) ≤ 4 := by exact_mod_cast (show S.card ≤ 4 by omega)
    exact (sum_amount_le Y S).trans (mul_le_mul_of_nonneg_right h4 (by norm_num))

set_option maxHeartbeats 1000000 in
/-- The graph lemma for the explicit data, with no restrictions on Y
beyond retention of its ordinary entry. -/
theorem graph (g : Good T R) (hp : 0 < T.card) : (data g hp).Graph where
  incidence _Y h x := four_incidence g hp (kept g hp h) x
  total _Y h := total_amount g hp (kept g hp h)

end
end FP.Sample
