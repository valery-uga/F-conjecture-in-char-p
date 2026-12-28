import SampleEdges

/-!
§A.3. A direct proof of the five-edge exclusion, using only the
two- through five-fold bounds. In particular the pair of adjacent
edges has a union of mass at least 2 − 0.514, by the missing triple.
-/
namespace FP.Sample
open Finset FP.Matching
noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {T R : Finset (Point F)} {a b c d : Edge T R} {Y : Face T}

omit [Field F] [Fintype F] in
theorem overlap_add (A B C : Face T) :
    μ ((A ∪ B) ∩ C) + μ (A ∩ B ∩ C) = μ (A ∩ C) + μ (B ∩ C) := by
  rw [union_inter_distrib_right]
  have he : A ∩ B ∩ C = A ∩ C ∩ (B ∩ C) := by ext; simp
  rw [he]
  exact valuation _ _

omit [Field F] [Fintype F] in
theorem overlap_cover (A B C : Face T) :
    μ ((A ∪ B) ∩ C) ≤ μ (A ∩ C) + μ (B ∩ C) := by
  rw [union_inter_distrib_right]
  exact add_cover _ _

theorem four_upper (hy : Kept R Y) (ha : Lit Y a) (hb : Lit Y b)
    (hc : Lit Y c) (hd : Lit Y d) : μ (a.val ∪ b.val ∪ c.val ∪ d.val) < 2.26 := by
  let X := a.val ∪ b.val ∪ c.val ∪ d.val
  have hcov : μ X ≤ μ Y + μ (X \ Y) := cover (weight_nn T) (by
    intro x hx
    by_cases he : x ∈ Y
    · exact mem_union_left _ he
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,he⟩))
  unfold Lit at ha hb hc hd
  unfold X at hcov
  linarith only [hcov,hy.1,ha,hb,hc,hd,minus_cover a.val b.val Y,
    minus_cover (a.val ∪ b.val) c.val Y,minus_cover (a.val ∪ b.val ∪ c.val) d.val Y]

theorem nonadjacent_increment (g : Good T R) (hab : Near a b)
    (hac : ¬Near a c) (hbc : ¬Near b c)
    (ab : (a.val ∩ b.val).Nonempty) (ac : (a.val ∩ c.val).Nonempty)
    (bc : (b.val ∩ c.val).Nonempty) :
    μ ((a.val ∪ b.val) ∩ c.val) ≤ 0.427 := by
  linarith only [overlap_add a.val b.val c.val,
    triple_size g hab ab ac bc,away_small g hac,away_small g hbc]

/-- In the case of maximum degree at most one, choose two isolated
vertices c,d on this four-vertex restriction of the adjacency graph. -/
theorem isolated (g : Good T R) (hp : 0 < T.card) (hy : Kept R Y)
    (la : Lit Y a) (lb : Lit Y b) (lc : Lit Y c) (ld : Lit Y d)
    (ne : a ≠ b) (hac : ¬Near a c) (hbc : ¬Near b c)
    (had : ¬Near a d) (hbd : ¬Near b d) (hcd : ¬Near c d)
    (ab : (a.val ∩ b.val).Nonempty) (ac : (a.val ∩ c.val).Nonempty)
    (bc : (b.val ∩ c.val).Nonempty) (ad : (a.val ∩ d.val).Nonempty)
    (bd : (b.val ∩ d.val).Nonempty) : False := by
  have h1 := four_upper hy la lb lc ld
  have h2 := valuation (a.val ∪ b.val) c.val
  have h3 := valuation (a.val ∪ b.val ∪ c.val) d.val
  have h4 := overlap_cover (a.val ∪ b.val) c.val d.val
  by_cases hab : Near a b
  · linarith only [h1,h2,h3,h4,base_size g c,base_size g d,near_cover g hp ne hab,
      nonadjacent_increment g hab hac hbc ab ac bc,
      nonadjacent_increment g hab had hbd ab ad bd,away_small g hcd]
  · linarith only [h1,h2,h3,h4,base_size g a,base_size g b,base_size g c,base_size g d,
      valuation a.val b.val,overlap_cover a.val b.val c.val,overlap_cover a.val b.val d.val,
      away_small g hab, away_small g hac,away_small g had,away_small g hbc,away_small g hbd,
      away_small g hcd]

/-- Three edges forming a chain in the adjacency graph have union at least
1.486 + 0.9895 − 0.514. If d is not adjacent to either of the first two,
it adds at least 0.9895 − 0.675. -/
theorem chain (g : Good T R) (hp : 0 < T.card) (hy : Kept R Y)
    (la : Lit Y a) (lb : Lit Y b) (lc : Lit Y c) (ld : Lit Y d)
    (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) (nbd : b ≠ d) (ncd : c ≠ d)
    (hab : Near a b) (hbc : Near b c) (had : ¬Near a d) (hbd : ¬Near b d)
    (ab : (a.val ∩ b.val).Nonempty) (ad : (a.val ∩ d.val).Nonempty)
    (bd : (b.val ∩ d.val).Nonempty) (bc : (b.val ∩ c.val).Nonempty)
    (cd : (c.val ∩ d.val).Nonempty) (ca : (c.val ∩ a.val).Nonempty) : False := by
  have hm := middle g hp hy la lb lc nab nac nbc hab.symm hbc
  have hs : (a.val ∪ b.val) ∩ c.val ⊆ b.val ∩ c.val := by
    intro x hx
    obtain ⟨hh,hc⟩ := mem_inter.mp hx
    refine mem_inter.mpr ⟨?_,hc⟩
    exact (mem_union.mp hh).elim (fun ha => hm (mem_inter.mpr ⟨ha,hc⟩)) id
  have h3 : 1.9615 ≤ μ (a.val ∪ b.val ∪ c.val) := by
    linarith only [near_cover g hp nab hab,base_size g c,pair_cap g nbc,mono_μ hs,
      valuation (a.val ∪ b.val) c.val]
  have h4 : μ ((a.val ∪ b.val ∪ c.val) ∩ d.val) ≤ 0.675 := by
    by_cases hcd : Near c d
    · have he := middle g hp hy lb lc ld nbc nbd ncd hbc.symm hcd
      have ht : (a.val ∪ b.val ∪ c.val) ∩ d.val ⊆ (a.val ∪ c.val) ∩ d.val := by
        intro x hx
        obtain ⟨hu,hd⟩ := mem_inter.mp hx
        refine mem_inter.mpr ⟨?_,hd⟩
        rcases mem_union.mp hu with hu|hc
        · rcases mem_union.mp hu with ha|hb
          · exact mem_union_left _ ha
          · exact mem_union_right _ (he (mem_inter.mpr ⟨hb,hd⟩))
        · exact mem_union_right _ hc
      have da : (d.val ∩ a.val).Nonempty := by rwa [inter_comm]
      have ht3 := triple_size g hcd cd ca da
      rw [inter_comm _ a.val,← inter_assoc] at ht3
      linarith only [mono_μ ht,overlap_add a.val c.val d.val,ht3,away_small g had,pair_cap g ncd]
    · have hh := nonadjacent_increment g hab had hbd ab ad bd
      have ht : b.val ∩ c.val ∩ d.val ⊆ (a.val ∪ b.val) ∩ c.val ∩ d.val :=
        inter_subset_inter (inter_subset_inter subset_union_right (Subset.refl _)) (Subset.refl _)
      linarith only [hh,away_small g hcd,overlap_add (a.val ∪ b.val) c.val d.val,
        mono_μ ht,triple_size g hbc bc bd cd]
  linarith only [h3,h4,base_size g d,four_upper hy la lb lc ld,
    valuation (a.val ∪ b.val ∪ c.val) d.val]

variable {S : Finset (Edge T R)}

/-- A clique in the intersection graph of the active edges. -/
structure Clique (Y : Face T) (S : Finset (Edge T R)) : Prop where
  lit : ∀ a ∈ S, Lit Y a
  common : ∀ a ∈ S, ∀ b ∈ S, (a.val ∩ b.val).Nonempty

theorem no_chain (g : Good T R) (hp : 0 < T.card) (hy : Kept R Y)
    (hs : Clique Y S) (h5 : 5 ≤ S.card)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) (hab : Near a b) (hbc : Near b c) :
    False := by
  have hrest : 1 < (S \ {a,b,c}).card := by
    have h := card_le_card_sdiff_add_card (s:=S) (t:={a,b,c})
    rw [card_eq_three.mpr ⟨a,b,c,nab,nac,nbc,rfl⟩] at h
    omega
  have must (d) (hd : d ∈ S \ {a,b,c}) : Near a d := by
    obtain ⟨hd,hnot⟩ := mem_sdiff.mp hd
    simp only [mem_insert,mem_singleton,not_or] at hnot
    have nad := Ne.symm hnot.1
    have nbd := Ne.symm hnot.2.1
    have ncd := Ne.symm hnot.2.2
    have hbd : ¬ Near b d := no_three_near g hp hy
      (hs.lit b hb) (hs.lit a ha) (hs.lit c hc) (hs.lit d hd)
      nab.symm nbc nbd nac nad ncd hab.symm hbc
    by_contra had
    exact chain g hp hy (hs.lit a ha) (hs.lit b hb) (hs.lit c hc) (hs.lit d hd)
      nab nac nbc nbd ncd hab hbc had hbd (hs.common _ ha _ hb)
      (hs.common _ ha _ hd) (hs.common _ hb _ hd) (hs.common _ hb _ hc)
      (hs.common _ hc _ hd) (hs.common _ hc _ ha)
  obtain ⟨d,hd,e,he,nde⟩ := one_lt_card.mp hrest
  have had := must d hd
  have hae := must e he
  obtain ⟨hd,nd⟩ := mem_sdiff.mp hd
  obtain ⟨he,ne⟩ := mem_sdiff.mp he
  simp only [mem_insert,mem_singleton,not_or] at nd ne
  exact no_three_near g hp hy (hs.lit _ ha) (hs.lit _ hb) (hs.lit _ hd) (hs.lit _ he)
    nab (Ne.symm nd.1) (Ne.symm ne.1) (Ne.symm nd.2.1) (Ne.symm ne.2.1) nde hab had hae

/-- Five pairwise-intersecting active edges are impossible. After excluding
a chain, the adjacency graph has maximum degree one. Choose an adjacent
pair if one exists, and two nonadjacent vertices among the remaining three. -/
theorem clique_bound (g : Good T R) (hp : 0 < T.card) (hy : Kept R Y)
    (hs : Clique Y S) : S.card ≤ 4 := by
  by_contra! h5
  have pick : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
      ∀ c ∈ S \ {a,b}, ¬ Near a c ∧ ¬ Near b c := by
    by_cases hn : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ Near a b
    · obtain ⟨a,ha,b,hb,nab,hab⟩ := hn
      refine ⟨a,ha,b,hb,nab,?_⟩
      intro c hc
      obtain ⟨hc,nc⟩ := mem_sdiff.mp hc
      simp only [mem_insert,mem_singleton,not_or] at nc
      exact ⟨no_chain g hp hy hs h5 hb ha hc nab.symm (Ne.symm nc.2) (Ne.symm nc.1) hab.symm,
        no_chain g hp hy hs h5 ha hb hc nab (Ne.symm nc.1) (Ne.symm nc.2) hab⟩
    · obtain ⟨a,ha,b,hb,nab⟩ := one_lt_card.mp (show 1 < S.card by omega)
      refine ⟨a,ha,b,hb,nab,?_⟩
      intro c hc
      obtain ⟨hc,nc⟩ := mem_sdiff.mp hc
      simp only [mem_insert,mem_singleton,not_or] at nc
      exact ⟨fun h => hn ⟨a,ha,c,hc,Ne.symm nc.1,h⟩,fun h => hn ⟨b,hb,c,hc,Ne.symm nc.2,h⟩⟩
  obtain ⟨a,ha,b,hb,nab,hother⟩ := pick
  have hrest : 2 < (S \ {a,b}).card := by
    have h := card_le_card_sdiff_add_card (s:=S) (t:={a,b})
    rw [card_eq_two.mpr ⟨a,b,nab,rfl⟩] at h
    omega
  obtain ⟨c,hc,d,hd,e,he,ncd,nce,nde⟩ := two_lt_card.mp hrest
  have sub : S \ {a,b} ⊆ S := sdiff_subset
  have forced (t) (ht : t ∈ S \ {a,b}) : Near c t := by
    by_contra h
    exact isolated g hp hy (hs.lit _ ha) (hs.lit _ hb) (hs.lit _ (sub hc))
      (hs.lit _ (sub ht)) nab (hother _ hc).1 (hother _ hc).2 (hother _ ht).1
      (hother _ ht).2 h (hs.common _ ha _ hb) (hs.common _ ha _ (sub hc))
      (hs.common _ hb _ (sub hc)) (hs.common _ ha _ (sub ht)) (hs.common _ hb _ (sub ht))
  exact no_chain g hp hy hs h5 (sub hd) (sub hc) (sub he) ncd.symm nde nce
    (forced _ hd).symm (forced _ he)

end
end FP.Sample
