import Sample
import BinaryBounds

/-! §A.3, incidence estimates on the actual sampled family.
We use the two defining blocks of each edge, chosen from its construction. -/

namespace FP.Sample
open Finset FP.Matching FP.BinF
noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {T R : Finset (Point F)}

abbrev Edge (T R : Finset (Point F)) := ↥(edges T R)
abbrev μ (X : Face T) : ℚ := Matching.mass (weight T) X

def ends (i : Edge T R) : Family T := (edge_spec i).choose

variable {i j k : Edge T R} {Z Y : Face T}

theorem ends_sub (i : Edge T R) : ends i ⊆ faces T R := (edge_spec i).choose_spec.1
theorem ends_card (i : Edge T R) : (ends i).card = 2 := (edge_spec i).choose_spec.2.1
theorem ends_comp (i : Edge T R) : compatible (ends i) := (edge_spec i).choose_spec.2.2.1
theorem ends_meet (i : Edge T R) : meet (ends i) = i.val := (edge_spec i).choose_spec.2.2.2.symm

theorem ends_inc (h : Z ∈ ends i) : i.val ⊆ Z := by
  rw [← ends_meet]
  exact fun x hx => (mem_meet _).mp hx _ h

theorem ends_other (h : Z ∈ ends i) :
    ∃ W ∈ ends i, Z ≠ W ∧ Z ≠ Wᶜ ∧ i.val = Z ∩ W := by
  obtain ⟨X,W,hxw,he⟩ := card_eq_two.mp (ends_card i)
  have ha : X ∈ ends i := he.symm ▸ mem_insert_self _ _
  have hb : W ∈ ends i := by rw [he]; simp
  rw [he,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · exact ⟨W,hb,hxw,fun h => ends_comp i W hb (h ▸ ha), by rw [← ends_meet,he,meet_pair]⟩
  · exact ⟨X,ha,hxw.symm,fun h => ends_comp i X ha (h ▸ hb),
      by rw [← ends_meet,he,meet_pair,inter_comm]⟩

def Near (i j : Edge T R) : Prop := ∃ Z ∈ ends i, Z ∈ ends j

theorem Near.symm (h : Near i j) : Near j i := by
  obtain ⟨Z,h1,h2⟩ := h
  exact ⟨Z,h2,h1⟩

def Kept (R : Finset (Point F)) (Y : Face T) : Prop :=
  μ Y ≤ 2.098 ∧ ∀ Z ∈ faces T R, μ (Z ∩ Y) ≤ 1.598

theorem kept_aux {α δ : Type} [DecidableEq α] [Fintype α] [Fintype δ]
    (D : BinF.Data α δ) (V : Finset α) (h : D.Keep V (D.ord V)) :
    D.μ V ≤ 2.098 ∧ ∀ Z ∈ D.blocks, D.μ (Z ∩ V) ≤ 1.598 := by
  have hc : D.μ V ≤ D.μ Vᶜ + 0.196 := h _ (D.mem_other V)
  rw [D.compl] at hc
  refine ⟨by linarith only [hc],?_⟩
  intro Z hZ
  have hh : D.μ V ≤ 1+D.μ (delta V Z)+0.196 := h _ (D.mem_cen hZ V)
  have he : D.μ Z = 2 := D.half Z hZ
  unfold Data.μ at hc hh he ⊢
  rw [delta_size,inter_comm V Z] at hh
  linarith only [hh,he,hc]

set_option maxHeartbeats 1000000 in
theorem kept (g : Good T R) (hp : 0 < T.card)
    (hy : (data g hp).Keep Y ((data g hp).ord Y)) : Kept R Y :=
  kept_aux (data g hp) Y hy

omit [Field F] [Fintype F] [DecidableEq F] in
theorem weight_nn (T : Finset (Point F)) : 0 ≤ weight T := by unfold weight; positivity

/-- The edge is active precisely when its deficit is less than τ. -/
def Lit (Y : Face T) (i : Edge T R) : Prop := μ (i.val \ Y) < 0.0405

theorem away_small (g : Good T R) (h : ¬ Near i j) :
    μ (i.val ∩ j.val) ≤ 0.266 := by
  by_cases hn : (i.val ∩ j.val).Nonempty
  · have hd : Disjoint (ends i) (ends j) :=
      disjoint_left.mpr fun Z hi hj => h ⟨Z,hi,hj⟩
    have hc : (ends i ∪ ends j).card = 4 := by
      rw [card_union_of_disjoint hd,ends_card,ends_card]
    have he : meet (ends i ∪ ends j) = i.val ∩ j.val := by
      rw [meet_union,ends_meet,ends_meet]
    have hh := meet_bounds g (union_subset (ends_sub i) (ends_sub j))
      (meet_compatible (he.symm ▸ hn)) (by omega) (by omega)
    rw [hc,he] at hh
    rw [μ,weighted]
    exact hh.2
  · rw [not_nonempty_iff_eq_empty.mp hn]
    norm_num [μ,Matching.mass]

section Mass

omit [Field F] [Fintype F] [DecidableEq F] in
theorem mono_μ {A B : Face T} (h : A ⊆ B) : μ A ≤ μ B :=
  monotone_mass (weight_nn T) h

omit [Field F] [Fintype F] in
theorem valuation (A B : Face T) :
    μ (A ∪ B) + μ (A ∩ B) = μ A + μ B := sum_union_inter

omit [Field F] [Fintype F] in
theorem add_cover (A B : Face T) : μ (A ∪ B) ≤ μ A + μ B :=
  cover (weight_nn T) (Subset.refl _)

omit [Field F] [Fintype F] in
theorem minus_cover (A B Y : Face T) :
    μ ((A ∪ B) \ Y) ≤ μ (A \ Y) + μ (B \ Y) := by
  apply cover (weight_nn T)
  intro x
  simp only [mem_union, mem_sdiff]
  tauto

theorem base_size (g : Good T R) (i : Edge T R) : 0.9895 ≤ μ i.val := by
  rw [μ,weighted]
  exact (edge_bounds g i).1

theorem pair_cap (g : Good T R) (h : i ≠ j) :
    μ (i.val ∩ j.val) ≤ 0.514 := by
  rw [μ,weighted]
  exact edge_sep g i j h

theorem half_size (g : Good T R) (hp : 0 < T.card) (hZ : Z ∈ faces T R) : μ Z = 2 :=
  (data g hp).half Z hZ

theorem meet_upper (g : Good T R) {A : Family T}
    (ha : A ⊆ faces T R) (h : A.card = 3 ∨ A.card = 4) : μ (meet A) ≤ hi A.card := by
  by_cases hn : (meet A).Nonempty
  · rw [μ,weighted]
    exact (meet_bounds g ha (meet_compatible hn) (by omega) (by omega)).2
  rw [not_nonempty_iff_eq_empty.mp hn]
  rcases h with h|h <;> norm_num [hi,h,μ,Matching.mass]

/-- Two edges sharing a block cover that block except for one triple
intersection. This estimate also covers complementary neighbours. -/
theorem near_cover (g : Good T R) (hp : 0 < T.card) (hne : i ≠ j) (h : Near i j) :
    1.486 ≤ μ (i.val ∪ j.val) := by
  obtain ⟨Z,hi,hj⟩ := h
  obtain ⟨X,hx,_,hX,he⟩ := ends_other hi
  obtain ⟨W,hw,_,hW,hf⟩ := ends_other hj
  have hdiff : X ≠ W := fun h => hne (Subtype.ext (by rw [he,hf,h]))
  have hzw : Xᶜ ≠ Wᶜ := fun h => hdiff (by rw [← compl_compl X,h,compl_compl])
  have hz := ends_sub i hi
  have hh := meet_upper g (insert_subset hz (insert_subset (face_comp g (ends_sub i hx))
    (singleton_subset_iff.mpr (face_comp g (ends_sub j hw)))))
    (Or.inl (card_eq_three.mpr ⟨Z, Xᶜ, Wᶜ, hX,hW,hzw,rfl⟩))
  have hc : ({Z,Xᶜ,Wᶜ} : Family T).card = 3 := card_eq_three.mpr ⟨Z,Xᶜ,Wᶜ,hX,hW,hzw,rfl⟩
  rw [hc] at hh
  change μ (meet {Z,Xᶜ,Wᶜ}) ≤ 0.514 at hh
  have hcov : μ Z ≤ μ (i.val ∪ j.val) + μ (meet {Z,Xᶜ,Wᶜ}) := by
    apply cover (weight_nn T)
    rw [he,hf,meet_insert,meet_pair]
    intro x hx
    by_cases h1 : x ∈ X
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx,h1⟩))
    by_cases h2 : x ∈ W
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx,h2⟩))
    exact mem_union_right _ (mem_inter.mpr ⟨mem_inter.mpr ⟨mem_compl.mpr h1,mem_compl.mpr h2⟩,hx⟩)
  linarith [half_size g hp hz]

/-- Three active edges cannot share a block. -/
theorem no_star (g : Good T R) (hp : 0 < T.card) (hy : Kept R Y)
    (li : Lit Y i) (lj : Lit Y j) (lk : Lit Y k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : Z ∈ ends i) (hj : Z ∈ ends j) (hk : Z ∈ ends k) : False := by
  obtain ⟨A,ha,_,hA,ea⟩ := ends_other hi
  obtain ⟨B,hb,_,hB,eb⟩ := ends_other hj
  obtain ⟨C,hc,_,hC,ec⟩ := ends_other hk
  have hab : Aᶜ ≠ Bᶜ := by
    intro h
    have he : A = B := by rw [← compl_compl A,h,compl_compl]
    exact hij (Subtype.ext (by rw [ea,eb,he]))
  have hac : Aᶜ ≠ Cᶜ := by
    intro h
    have he : A = C := by rw [← compl_compl A,h,compl_compl]
    exact hik (Subtype.ext (by rw [ea,ec,he]))
  have hbc : Bᶜ ≠ Cᶜ := by
    intro h
    have he : B = C := by rw [← compl_compl B,h,compl_compl]
    exact hjk (Subtype.ext (by rw [eb,ec,he]))
  have hz := ends_sub i hi
  have hcard : ({Z,Aᶜ,Bᶜ,Cᶜ} : Family T).card = 4 :=
    card_eq_four.mpr ⟨Z,Aᶜ,Bᶜ,Cᶜ,hA,hB,hC,hab,hac,hbc,rfl⟩
  have hh := meet_upper g (insert_subset hz (insert_subset (face_comp g (ends_sub i ha))
    (insert_subset (face_comp g (ends_sub j hb))
      (singleton_subset_iff.mpr (face_comp g (ends_sub k hc)))))) (Or.inr hcard)
  rw [hcard] at hh
  change μ (meet {Z,Aᶜ,Bᶜ,Cᶜ}) ≤ 0.266 at hh
  have hcov : μ (Z \ Y) ≤ μ (meet {Z,Aᶜ,Bᶜ,Cᶜ}) + μ (((i.val ∪ j.val) ∪ k.val) \ Y) := by
    apply cover (weight_nn T)
    rw [ea,eb,ec,meet_insert,meet_insert,meet_pair]
    intro x hx
    obtain ⟨hx,hyx⟩ := mem_sdiff.mp hx
    by_cases h1 : x ∈ A
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_left _
        (mem_union_left _ (mem_inter.mpr ⟨hx,h1⟩)),hyx⟩)
    by_cases h2 : x ∈ B
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_left _
        (mem_union_right _ (mem_inter.mpr ⟨hx,h2⟩)),hyx⟩)
    by_cases h3 : x ∈ C
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_union_right _ (mem_inter.mpr ⟨hx,h3⟩),hyx⟩)
    exact mem_union_left _ (mem_inter.mpr ⟨mem_inter.mpr ⟨mem_inter.mpr
      ⟨mem_compl.mpr h2,mem_compl.mpr h3⟩,mem_compl.mpr h1⟩,hx⟩)
  have hsplit : μ (Z \ Y) + μ (Z ∩ Y) = μ Z := BinF.split _ _ _
  unfold Lit at *
  linarith only [hh,hcov,hsplit,hy.2 Z hz,half_size g hp hz,li,lj,lk,
    minus_cover i.val j.val Y, minus_cover (i.val ∪ j.val) k.val Y]

end Mass

theorem no_three_near (g : Good T R) (hp : 0 < T.card) (hy : Kept R Y)
    {a : Edge T R} (la : Lit Y a) (li : Lit Y i) (lj : Lit Y j) (lk : Lit Y k)
    (hai : a ≠ i) (haj : a ≠ j) (hak : a ≠ k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : Near a i) (hj : Near a j) (hk : Near a k) : False := by
  obtain ⟨X,hx,hxi⟩ := hi
  obtain ⟨Z,hz,hzj⟩ := hj
  obtain ⟨W,hw,hwk⟩ := hk
  have hxz : X ≠ Z := fun h =>
    no_star g hp hy la li lj hai haj hij hz (h ▸ hxi) hzj
  have hxw : X ≠ W := fun h =>
    no_star g hp hy la li lk hai hak hik hw (h ▸ hxi) hwk
  have hzw : Z ≠ W := fun h =>
    no_star g hp hy la lj lk haj hak hjk hw (h ▸ hzj) hwk
  have := two_lt_card.mpr ⟨X,hx,Z,hz,W,hw,hxz,hxw,hzw⟩
  rw [ends_card] at this
  omega

/-- An edge adjacent to two other active edges contains their intersection. -/
theorem middle (g : Good T R) (hp : 0 < T.card) (hy : Kept R Y)
    (li : Lit Y i) (lj : Lit Y j) (lk : Lit Y k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : Near j i) (hk : Near j k) : i.val ∩ k.val ⊆ j.val := by
  obtain ⟨X,hx,hxi⟩ := hi
  obtain ⟨Z,hz,hzk⟩ := hk
  have hxz : X ≠ Z := fun h =>
    no_star g hp hy li lj lk hij hik hjk (h ▸ hxi) hz hzk
  have he : ({X,Z} : Family T) = ends j :=
    eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hz))
      (by rw [ends_card,card_eq_two.mpr ⟨X,Z,hxz,rfl⟩])
  rw [← ends_meet j,← he,meet_pair]
  exact inter_subset_inter (ends_inc hxi) (ends_inc hzk)

theorem merged_compatible (h : (i.val ∩ j.val).Nonempty) :
    compatible (ends i ∪ ends j) := by
  apply meet_compatible
  rwa [meet_union,ends_meet,ends_meet]

theorem three_compatible (hij : (i.val ∩ j.val).Nonempty)
    (hik : (i.val ∩ k.val).Nonempty) (hjk : (j.val ∩ k.val).Nonempty) :
    compatible (ends i ∪ ends j ∪ ends k) := by
  intro Z hz hc
  have h1 := merged_compatible hij Z
  have h2 := merged_compatible hik Z
  have h3 := merged_compatible hjk Z
  simp only [mem_union] at *
  tauto

/-- An adjacent pair and a third edge involve at most five vertices. -/
theorem triple_size (g : Good T R) (h : Near i j)
    (hij : (i.val ∩ j.val).Nonempty) (hik : (i.val ∩ k.val).Nonempty)
    (hjk : (j.val ∩ k.val).Nonempty) : 0.105 ≤ μ (i.val ∩ j.val ∩ k.val) := by
  obtain ⟨Z,hi,hj⟩ := h
  have hcard : (ends i ∪ ends j).card ≤ 3 := by
    have h1 := card_pos.mpr (show (ends i ∩ ends j).Nonempty from ⟨Z,mem_inter.mpr ⟨hi,hj⟩⟩)
    have h2 := card_union_add_card_inter (ends i) (ends j)
    rw [ends_card,ends_card] at h2
    omega
  have hu := card_union_le (ends i ∪ ends j) (ends k)
  have hl := card_le_card (show ends k ⊆ ends i ∪ ends j ∪ ends k from subset_union_right)
  rw [ends_card] at hu hl
  have hh := (meet_bounds g (union_subset (union_subset (ends_sub i) (ends_sub j)) (ends_sub k))
    (three_compatible hij hik hjk) (by omega) (by omega)).1
  rw [meet_union,meet_union,ends_meet,ends_meet,ends_meet] at hh
  rw [μ,weighted]
  apply le_trans _ hh
  unfold lo
  split_ifs <;> norm_num

end
end FP.Sample
