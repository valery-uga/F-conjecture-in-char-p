import Uniform

/-! §8.4. The cost calculation for arbitrary tabulated corrections.
The metric assumptions use k ≥ 4, independently of the k ≥ 9 threshold
for the nested correction estimate in §8.2. -/
namespace FP.Table
open Ties Ties.Flag Uniform Finset

variable {α : Type} [Fintype α]

structure Metric (α : Type) [Fintype α] where
  C : Finset (Mask α)
  k : ℕ
  hk : 4 ≤ k
  sizes : CenterSizes (fun Z => Z ∈ C) k
  flip : α ≃ α
  exc : ∀ Z ∈ C, Costs.exceptions flip Z ≤ 2
  cases : ∀ X ∈ C, ∀ Y ∈ C, sub X Y ∨ sub Y X ∨ 4*k-2 ≤ dist X Y ∨ dist X Y = 2*k

namespace Metric
variable (e : Metric α)

def choices (I : Mask α) : Finset ℕ :=
  insert (countLabels I) (insert (countLabels (opposite I)) (e.C.image fun Z => e.k + dist I Z))

theorem nonempty (I : Mask α) : (e.choices I).Nonempty := ⟨_,mem_insert_self _ _⟩
def r (I : Mask α) : ℕ := (e.choices I).min' (e.nonempty I)
def base (I : Mask α) : ℤ := e.r I

def Ordinary (I : Mask α) := e.r I = countLabels I
def Both (I : Mask α) := e.Ordinary I ∨ e.Ordinary (opposite I)
def At (I Z : Mask α) := e.r I = e.k + dist I Z
def Mid (I : Mask α) := ∃ Z ∈ e.C, e.At I Z

theorem bound (I : Mask α) : e.r I ≤ countLabels I := min'_le _ _ (mem_insert_self _ _)
theorem other_bound (I : Mask α) : e.r I ≤ countLabels (opposite I) :=
  min'_le _ _ (mem_insert_of_mem (mem_insert_self _ _))
theorem near (I Z : Mask α) (hz : Z ∈ e.C) : e.r I ≤ e.k + dist I Z :=
  min'_le _ _ (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hz)))

theorem attains (I : Mask α) : e.r I = countLabels I ∨
    e.r I = countLabels (opposite I) ∨ e.Mid I := by
  have h : e.r I ∈ e.choices I := min'_mem _ _
  rcases mem_insert.mp h with h|h
  · exact Or.inl h
  rcases mem_insert.mp h with h|h
  · exact Or.inr (Or.inl h)
  obtain ⟨Z,hz,he⟩ := mem_image.mp h
  exact Or.inr (Or.inr ⟨Z,hz,he.symm⟩)

omit [Fintype α] in
theorem double (I : Mask α) : opposite (opposite I) = I := by funext; simp [opposite]

theorem symmetric (I : Mask α) : e.r (opposite I) = e.r I := by
  have step (J : Mask α) : e.r (opposite J) ≤ e.r J := by
    rcases e.attains J with h|h|⟨Z,hz,h⟩
    · rw [h];simpa only [double] using e.other_bound (opposite J)
    · rw [h]; exact e.bound _
    · have he := e.near (opposite J) (opposite Z) (e.sizes.closed _ hz)
      rw [opposite_dist] at he
      exact he.trans_eq h.symm
  exact le_antisymm (step I) (by simpa only [double] using step (opposite I))

theorem base_symm (I : Mask α) : e.base (opposite I) = e.base I := by
  unfold base; rw [symmetric]

theorem selection (I : Mask α) : e.Both I ∨ e.Mid I := by
  rcases e.attains I with h|h|h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr ((e.symmetric I).trans h))
  · exact Or.inr h

theorem both_opp (I : Mask α) (h : e.Both I) : e.Both (opposite I) := by
  rcases h with h|h
  · exact Or.inr (by rwa [double])
  · exact Or.inl h

theorem mid_opp (I : Mask α) (h : e.Mid I) : e.Mid (opposite I) := by
  obtain ⟨Z,hz,he⟩ := h
  exact ⟨opposite Z,e.sizes.closed _ hz,by unfold At; rw [symmetric,opposite_dist]; exact he⟩

def pairTotal (v : α → State) := e.r (AB ∘ v) + e.r (AC ∘ v) + e.r (BC ∘ v)
def flagTotal (v : α → State) :=
  e.r (flagSet v a) + e.r (flagSet v b) + e.r (flagSet v c) + e.r (flagSet v d)

def mark (v : α → State) (Z W : Mask α) : α → State :=
  fun x => ⟨(v x).f,Z x,W x⟩

/-- Exactly the four classes used in q11.cpp and q13.cpp. -/
inductive Branch (e : Metric α) (v : α → State) : Prop where
  | zero : e.Ordinary (opposite (flagSet v d)) → e.Branch v
  | one (Z : Mask α) : Z ∈ e.C → e.At (flagSet v a) Z → sub (flagSet v b) Z → e.Branch v
  | nested (Z W : Mask α) : Z ∈ e.C → W ∈ e.C → sub Z W → e.At (flagSet v a) Z →
      e.At (opposite (flagSet v d)) W → e.Branch v
  | cross (Z W : Mask α) : Z ∈ e.C → W ∈ e.C → dist Z W = 2*e.k →
      Tie (mark v Z W) → e.Branch v

structure Correction (α : Type) where
  M : ℤ
  g : Mask α → ℤ
  positive : 0 < M
  symm : ∀ I, g (opposite I) = g I
  lo : ∀ I, 0 ≤ g I
  hi : ∀ I, 3*g I ≤ M

variable (t : Correction α)
def h (I : Mask α) := t.M * (e.r I : ℤ) - t.g I
def Checks : Prop := ∀ v, Uniform.Part v → e.Branch v → e.flagTotal v = e.pairTotal v → Fineq v (e.h t)
def Result (v : α → State) := Fineq v e.base ∧ Fineq v (e.h t)

theorem h_symm (I : Mask α) : e.h t (opposite I) = e.h t I := by
  unfold h; rw [e.symmetric,t.symm]

theorem comparison (hc : e.Checks t) (v : α → State) (hv : Uniform.Part v)
    (hle : e.flagTotal v ≤ e.pairTotal v)
    (classify : e.flagTotal v = e.pairTotal v → e.Branch v) : e.Result t v := by
  constructor
  · simp only [Fineq,total,base]
    unfold flagTotal pairTotal at hle
    omega
  rcases hle.eq_or_lt with he|he
  · exact hc v hv (classify he) he
  have h1 : (e.flagTotal v : ℤ)+1 ≤ (e.pairTotal v : ℤ) := by omega
  have h2 := mul_le_mul_of_nonneg_left h1 t.positive.le
  simp only [flagTotal,pairTotal,Nat.cast_add] at h2
  simp only [Fineq,total,h]
  linarith only [h2,t.hi (AB ∘ v),t.hi (AC ∘ v),t.hi (BC ∘ v),
    t.lo (flagSet v a), t.lo (flagSet v b),t.lo (flagSet v c),t.lo (flagSet v d)]


variable (hc : e.Checks t) (v : α → State)

theorem four_flags : e.flagTotal v ≤ Fintype.card α := by
  have tot : countLabels (flagSet v a) + countLabels (flagSet v b) +
      countLabels (flagSet v c) + countLabels (flagSet v d) = Fintype.card α := by
    let u := label v (fun _ => .z)
    have h := Costs.flags_cost u
    change countLabels (Costs.A ∘ u) + countLabels (Costs.B ∘ u) +
      countLabels (Costs.C ∘ u) + countLabels (Costs.D ∘ u) = _ at h
    obtain ⟨h₁,h₂,h₃,h₄⟩ := flags v (fun _ => .z)
    rwa [h₁,h₂,h₃,h₄] at h
  rw [← tot]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (e.bound _) (e.bound _))
    (e.bound _)) (e.bound _)

include hc

theorem strict (hv : Uniform.Part v) (hl : Fintype.card α < e.pairTotal v) :
    e.Result t v :=
  e.comparison t hc v hv ((e.four_flags v).trans hl.le)
    (fun he => False.elim ((lt_of_le_of_lt (e.four_flags v) hl).ne he))

theorem ordinaryAB (hv : Uniform.Part v) (hp : e.Ordinary (AB ∘ v))
    (hq : e.Ordinary (AC ∘ v)) (hr : e.Both (BC ∘ v)) : e.Result t v := by
  unfold Ordinary at hp hq
  rcases hr with hr|hr
  · unfold Ordinary at hr
    have h : countLabels (AB ∘ v) + countLabels (AC ∘ v) + countLabels (BC ∘ v) =
        countLabels (flagSet v a) + countLabels (flagSet v b) +
        countLabels (flagSet v c) + countLabels (opposite (flagSet v d)) := by
      unfold countLabels
      simp only [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      simp only [Function.comp_apply,flagSet,opposite,AB,AC,BC]
      cases (v x).f <;> rfl
    have h₁ := e.bound (flagSet v a)
    have h₂ := e.bound (flagSet v b)
    have h₃ := e.bound (flagSet v c)
    have h₄ := e.other_bound (flagSet v d)
    apply e.comparison t hc v hv
    · unfold flagTotal pairTotal;omega
    · intro he
      apply Branch.zero
      unfold Ordinary
      rw [e.symmetric]
      unfold flagTotal pairTotal at he
      omega
  · unfold Ordinary at hr
    rw [e.symmetric] at hr
    have h : countLabels (AB ∘ v) + countLabels (AC ∘ v) + countLabels (opposite (BC ∘ v)) =
        Fintype.card α + 2*countLabels (flagSet v a) := by
      have hn : Fintype.card α = ∑ _ : α, (1 : ℕ) := by simp
      unfold countLabels
      rw [hn]
      simp only [two_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      simp only [Function.comp_apply,flagSet,opposite,AB,AC,BC]
      cases (v x).f <;> rfl
    have hA : 0 < countLabels (flagSet v a) := by
      obtain ⟨x,hx⟩ := hv a
      rw [count_filter,card_pos]
      exact ⟨x,by simp [flagSet,hx]⟩
    apply e.strict t hc v hv
    unfold pairTotal
    omega

theorem one (hv : Uniform.Part v) (hp : e.Mid (AB ∘ v))
    (hq : e.Ordinary (opposite (AC ∘ v))) (hr : e.Ordinary (BC ∘ v)) : e.Result t v := by
  obtain ⟨Z,hz,hp⟩ := hp
  unfold At at hp
  unfold Ordinary at hq hr
  rw [e.symmetric] at hq
  let missing := fun x => flagSet v b x && !Z x
  have h : dist (AB ∘ v) Z + countLabels (opposite (AC ∘ v)) + countLabels (BC ∘ v) =
      dist (flagSet v a) Z + countLabels (flagSet v b) + countLabels (flagSet v c) +
      countLabels (flagSet v d) + 2*countLabels missing := by
    unfold dist countLabels
    simp only [two_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    simp only [Function.comp_apply,missing,flagSet,opposite,AB,AC,BC]
    cases (v x).f <;> cases Z x <;> rfl
  have ha := e.near (flagSet v a) Z hz
  have hb := e.bound (flagSet v b)
  have hc' := e.bound (flagSet v c)
  have hd := e.bound (flagSet v d)
  apply e.comparison t hc v hv
  · unfold flagTotal pairTotal;omega
  intro he
  unfold flagTotal pairTotal at he
  apply Branch.one Z hz (by unfold At; omega)
  intro x hx
  have hzero : countLabels missing = 0 := by omega
  rw [count_filter,card_eq_zero] at hzero
  by_contra hne
  have hx' : x ∈ univ.filter (fun y => missing y) := by
    have hZ : Z x = false := by cases h : Z x <;> first | rfl | exact (hne h).elim
    simp [missing,hx,hZ]
  rw [hzero] at hx'
  exact notMem_empty x hx'

theorem nested (hv : Uniform.Part v) (Z W : Mask α) (hz : Z ∈ e.C) (hw : W ∈ e.C)
    (hs : sub Z W)
    (hp : e.At (AB ∘ v) Z) (hq : e.At (AC ∘ v) W) (hr : e.Ordinary (BC ∘ v)) :
    e.Result t v := by
  unfold At at hp hq
  unfold Ordinary at hr
  have h : dist (flagSet v a) Z + dist (opposite (flagSet v d)) W +
      countLabels (flagSet v b) + countLabels (flagSet v c) ≤
      dist (AB ∘ v) Z + dist (AC ∘ v) W + countLabels (BC ∘ v) := by
    unfold dist countLabels
    simp only [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    have hh := hs x
    simp only [Function.comp_apply,flagSet,opposite,AB,AC,BC]
    cases (v x).f <;> cases h₁ : Z x <;> cases h₂ : W x <;>
      first | decide | exact (Bool.false_ne_true (h₂.symm.trans (hh h₁))).elim
  have ha := e.near (flagSet v a) Z hz
  have hb := e.bound (flagSet v b)
  have hc' := e.bound (flagSet v c)
  have hd := e.near (opposite (flagSet v d)) W hw
  rw [e.symmetric] at hd
  apply e.comparison t hc v hv
  · unfold flagTotal pairTotal;omega
  intro he
  unfold flagTotal pairTotal at he
  apply Branch.nested Z W hz hw hs
  · unfold At;omega
  · unfold At; rw [e.symmetric];omega

theorem far (hv : Uniform.Part v) (Z W : Mask α) (hfar : 4*e.k-2 ≤ dist Z W)
    (hp : e.At (AB ∘ v) Z) (hq : e.At (AC ∘ v) W) (hr : e.Ordinary (BC ∘ v)) :
    e.Result t v := by
  have h := Costs.distance_lower (label v (fun _ => .z)) Z W
  change dist Z W ≤ dist (Costs.AB ∘ label v _) Z + dist (Costs.AC ∘ label v _) W +
    countLabels (Costs.BC ∘ label v _) at h
  rw [ab,ac,bc] at h
  apply e.strict t hc v hv
  unfold At at hp hq
  unfold Ordinary at hr
  unfold pairTotal
  have := e.sizes.labels
  have := e.hk
  omega

theorem cross (hv : Uniform.Part v) (Z W : Mask α) (hz : Z ∈ e.C) (hw : W ∈ e.C)
    (hd : dist Z W = 2*e.k)
    (hp : e.At (AB ∘ v) Z) (hq : e.At (AC ∘ v) W) (hr : e.Ordinary (BC ∘ v)) :
    e.Result t v := by
  have hh := Ties.ties (mark v Z W) e.k e.sizes.labels hd
  have he : pairCost (mark v Z W) e.k = e.pairTotal v := by
    unfold At at hp hq
    unfold Ordinary at hr
    rw [pairTotal,hp,hq,hr]
    rfl
  rw [he] at hh
  apply e.comparison t hc v hv ((e.four_flags v).trans hh.1)
  intro h
  exact Branch.cross Z W hz hw hd (hh.2.mp (le_antisymm (h ▸ e.four_flags v) hh.1))

theorem three (hv : Uniform.Part v) (hp : e.Mid (AB ∘ v))
    (hq : e.Mid (AC ∘ v)) (hr : e.Mid (BC ∘ v)) : e.Result t v := by
  obtain ⟨X,hx,hp⟩ := hp
  obtain ⟨Y,hy,hq⟩ := hq
  obtain ⟨Z,hz,hr⟩ := hr
  have h := Costs.parity_lower (label v (fun _ => .z)) e.flip X Y Z
    (e.exc X hx) (e.exc Y hy) (e.exc Z hz)
  change Fintype.card α ≤ 2*(dist (Costs.AB ∘ label v _) X +
    dist (Costs.AC ∘ label v _) Y + dist (Costs.BC ∘ label v _) Z)+6 at h
  rw [ab,ac,bc] at h
  apply e.strict t hc v hv
  unfold At at hp hq hr
  unfold pairTotal
  have := e.sizes.labels
  have := e.hk
  omega


omit hc in
theorem switched_result : e.Result t (switched v) ↔ e.Result t v :=
  and_congr (switched_f v _) (switched_f v _)
omit hc in
theorem swap_result : e.Result t (relabel v swapAC) ↔ e.Result t v :=
  and_congr (swap_F v _) (swap_F v _)

omit hc [Fintype α] in
theorem switched_part (h : Uniform.Part v) : Uniform.Part (switched v) := by
  intro i
  obtain ⟨x,hx⟩ := h (switchFlag i)
  exact ⟨x, by simp only [switched,Function.comp_apply,exchange,hx];cases i <;> rfl⟩

omit hc [Fintype α] in
theorem swap_part (h : Uniform.Part v) : Uniform.Part (relabel v swapAC) :=
  part_relabel v _ (by intro i;cases i <;> rfl) h

omit hc [Fintype α] in
theorem orient_part (h : Uniform.Part v) : Uniform.Part (relabel v orient) :=
  part_relabel v _ (by intro i;cases i <;> rfl) h

omit hc [Fintype α] in
theorem orient'_part (h : Uniform.Part v) : Uniform.Part (relabel v orient') :=
  part_relabel v _ (by intro i;cases i <;> rfl) h

omit hc [Fintype α] in
theorem orient_preserves (H : Mask α → ℤ) (h : ∀ I, H (opposite I) = H I) :
    Fineq (relabel v orient) H ↔ Fineq v H := by
  obtain ⟨h₁,h₂,h₃⟩ := orient_sides v
  have hi : ∀ i, orient (orient i) = i := by intro i; cases i <;> rfl
  simp only [Fineq,total,relabel_flag v orient hi,h₁,h₂,h₃,orient,h]
  omega

omit hc [Fintype α] in
theorem orient'_preserves (H : Mask α → ℤ) (h : ∀ I, H (opposite I) = H I) :
    Fineq (relabel v orient') H ↔ Fineq v H := by
  obtain ⟨h₁,h₂,h₃⟩ := orient'_sides v
  have hi : ∀ i, orient' (orient' i) = i := by intro i; cases i <;> rfl
  simp only [Fineq,total,relabel_flag v orient' hi,h₁,h₂,h₃,orient',h]
  omega

omit hc in
theorem orient_result : e.Result t (relabel v orient) ↔ e.Result t v :=
  and_congr (orient_preserves v _ e.base_symm) (orient_preserves v _ (e.h_symm t))

omit hc in
theorem orient'_result : e.Result t (relabel v orient') ↔ e.Result t v :=
  and_congr (orient'_preserves v _ e.base_symm) (orient'_preserves v _ (e.h_symm t))

theorem two (hv : Uniform.Part v) (hp : e.Mid (AB ∘ v))
    (hq : e.Mid (AC ∘ v)) (hr : e.Ordinary (BC ∘ v)) : e.Result t v := by
  obtain ⟨X,hx,hp⟩ := hp
  obtain ⟨Y,hy,hq⟩ := hq
  rcases e.cases X hx Y hy with hs|hs|hd|hd
  · exact e.nested t hc v hv X Y hx hy hs hp hq hr
  · apply (e.switched_result t v).mp
    obtain ⟨h₁,h₂,h₃⟩ := switched_sides v
    exact e.nested t hc _ (switched_part v hv) Y X hy hx hs (by rwa [h₁]) (by rwa [h₂]) (by rwa [h₃])
  · exact e.far t hc v hv X Y hd hp hq hr
  · exact e.cross t hc v hv X Y hx hy hd hp hq hr

theorem zero (hv : Uniform.Part v) (hp : e.Both (AB ∘ v)) (hq : e.Both (AC ∘ v))
    (hr : e.Both (BC ∘ v)) : e.Result t v := by
  have step : ∀ u : α → State, Uniform.Part u → e.Ordinary (AB ∘ u) → e.Both (AC ∘ u) →
      e.Both (BC ∘ u) → e.Result t u := by
    intro u hu p q r
    rcases q with q|q
    · exact e.ordinaryAB t hc u hu p q r
    · obtain ⟨h₁,h₂,h₃⟩ := orient'_sides u
      apply (e.orient'_result t u).mp
      exact e.ordinaryAB t hc _ (orient'_part u hu) (by rwa [h₁]) (by rwa [h₂])
        (by rw [h₃]; exact e.both_opp _ r)
  rcases hp with hp|hp
  · exact step v hv hp hq hr
  · obtain ⟨h₁,h₂,h₃⟩ := orient_sides v
    apply (e.orient_result t v).mp
    exact step _ (orient_part v hv) (by rwa [h₁]) (by rwa [h₂]) (by rw [h₃]; exact e.both_opp _ hr)

theorem one_any (hv : Uniform.Part v) (hp : e.Mid (AB ∘ v)) (hq : e.Both (AC ∘ v))
    (hr : e.Both (BC ∘ v)) : e.Result t v := by
  have step : ∀ u : α → State, Uniform.Part u → e.Mid (AB ∘ u) → e.Ordinary (opposite (AC ∘ u)) →
      e.Both (BC ∘ u) → e.Result t u := by
    intro u hu p q r
    rcases r with r|r
    · exact e.one t hc u hu p q r
    · obtain ⟨h₁,h₂,h₃⟩ := orient_sides u
      apply (e.orient_result t u).mp
      exact e.one t hc _ (orient_part u hu) (by rw [h₁];exact e.mid_opp _ p) (by rwa [h₂]) (by rwa [h₃])
  rcases hq with hq|hq
  · obtain ⟨h₁,h₂,h₃⟩ := orient'_sides v
    apply (e.orient'_result t v).mp
    exact step _ (orient'_part v hv) (by rwa [h₁]) (by rwa [h₂,double]) (by rw [h₃]; exact e.both_opp _ hr)
  · exact step v hv hp hq hr

theorem two_any (hv : Uniform.Part v) (hp : e.Mid (AB ∘ v))
    (hq : e.Mid (AC ∘ v)) (hr : e.Both (BC ∘ v)) : e.Result t v := by
  rcases hr with hr|hr
  · exact e.two t hc v hv hp hq hr
  · obtain ⟨h₁,h₂,h₃⟩ := orient_sides v
    apply (e.orient_result t v).mp
    exact e.two t hc _ (orient_part v hv) (by rw [h₁];exact e.mid_opp _ hp) (by rwa [h₂]) (by rwa [h₃])

/-- Normalize all eight patterns of minimal ordinary and center entries.
Both orientations of each ordinary split are included. -/
theorem all_patterns (hv : Uniform.Part v) : e.Result t v := by
  obtain ⟨s₁,s₂,s₃⟩ := switched_sides v
  obtain ⟨t₁,t₂,t₃⟩ := swap_sides v
  rcases e.selection (AB ∘ v) with p|p <;>
    rcases e.selection (AC ∘ v) with q|q <;>
      rcases e.selection (BC ∘ v) with r|r
  · exact e.zero t hc v hv p q r
  · apply (e.swap_result t v).mp
    exact e.one_any t hc _ (swap_part v hv) (by rwa [t₁]) (by rwa [t₂]) (by rwa [t₃])
  · apply (e.switched_result t v).mp
    exact e.one_any t hc _ (switched_part v hv) (by rwa [s₁]) (by rwa [s₂]) (by rwa [s₃])
  · apply (e.swap_result t v).mp
    exact e.two_any t hc _ (swap_part v hv) (by rwa [t₁]) (by rwa [t₂]) (by rwa [t₃])
  · exact e.one_any t hc v hv p q r
  · apply (e.switched_result t v).mp
    apply (e.swap_result t (switched v)).mp
    obtain ⟨h₁,h₂,h₃⟩ := swap_sides (switched v)
    exact e.two_any t hc _ (swap_part _ (switched_part v hv))
      (by rwa [h₁,s₃]) (by rwa [h₂,s₂]) (by rwa [h₃,s₁])
  · exact e.two_any t hc v hv p q r
  · exact e.three t hc v hv p q r

omit hc

/-- F-nefness of the uncorrected distance function follows without any
finite table tests. -/
theorem uncorrected (hv : Uniform.Part v) : Fineq v e.base := by
  let z : Correction α := ⟨1,fun _ => 0,by decide,fun _ => rfl,fun _ => le_rfl,fun _ => by decide⟩
  have tests : e.Checks z := by
    intro w _ _ he
    simp only [Fineq,total,h,z,one_mul,sub_zero]
    unfold flagTotal pairTotal at he
    omega
  exact (e.all_patterns z tests v hv).1

variable [DecidableEq α]
def divisor (S : Finset α) : ℚ := e.h t (mask S)

theorem all_f (tests : e.Checks t) : AllF (e.divisor t) := by
  intro A B C D hp
  obtain ⟨u,hu,h₁,h₂,h₃,h₄,hcmp⟩ := represent hp
  have hs (S : Finset α) : e.divisor t S = e.divisor t (univ \ S) := by
    have he : univ \ S = Sᶜ := by ext; simp
    simp only [divisor,he,mask_compl,e.h_symm]
  apply (Intersection.fTest _ hs A B C D hcmp).mpr
  simp only [divisor,mask_union,h₁,h₂,h₃,h₄]
  have h' := (e.all_patterns t tests u hu).2
  unfold Fineq total at h'
  exact_mod_cast h'

end Metric
end FP.Table
