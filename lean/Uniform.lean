import Blocks
import Numerical
import Costs
import Ties
import Intersection

/-! Global assembly of the two entry calculations in §8.2. All predicates on
labels are characteristic functions. The conversion to the finite subset
notation of Intersection.lean appears below. -/
namespace FP.Uniform
open Ties Ties.Flag Finset

variable {α : Type} [Fintype α]
abbrev Mask (α : Type) := α → Bool

structure Data (α : Type) [Fintype α] where
  C : Finset (Mask α)
  k : ℕ
  hk : 9 ≤ k
  sets : Finset (Finset α)
  wt : Finset α → ℤ
  hw : ∀ T ∈ sets, 0 ≤ wt T
  big : ∀ T ∈ sets, k-1 ≤ T.card
  sizes : CenterSizes (fun Z => Z ∈ C) k
  flip : α ≃ α
  exc : ∀ Z ∈ C, Costs.exceptions flip Z ≤ 2

namespace Data
variable (e : Data α)
def h := height e.sets e.wt e.k e.C
def ord := ordinaryValue e.sets e.wt
def ctr := centerValue e.sets e.wt e.k
theorem bounds : HeightBounds e.sets e.wt (fun Z => Z ∈ e.C) e.k e.h :=
  height_bounds e.sets e.wt e.k e.C e.sizes
theorem minimum : IsMinimum e.sets e.wt (fun Z => Z ∈ e.C) e.k e.h :=
  height_minimum e.sets e.wt e.k e.C

def fam (u : α → Costs.Cell) : Costs.Family α e.sets :=
  ⟨u,e.k,by have := e.hk; omega,Subtype.val,fun T => e.big _ T.property,
    fun T => e.wt T,fun T => e.hw _ T.property⟩

variable (u : α → Costs.Cell)
theorem scale_eq : (e.fam u).M = scale e.sets e.wt := by
  change 3 * (1 + ∑ T : e.sets, e.wt T) = _
  rw [Finset.sum_coe_sort]
  rfl

theorem ord_eq (I : Costs.Side) :
    (e.fam u).value ((e.fam u).ordinary I) = e.ord (I ∘ u) := by
  unfold Costs.Family.value
  rw [e.scale_eq]
  change scale e.sets e.wt * countLabels (I ∘ u) -
    ∑ T : e.sets, e.wt T * (contained T (I ∘ u)).toInt = _
  rw [Finset.sum_coe_sort e.sets (fun T => e.wt T * (contained T (I ∘ u)).toInt)]
  rfl

theorem ctr_eq (I Z : Costs.Side) :
    (e.fam u).value ((e.fam u).center I Z) = e.ctr (I ∘ u) (Z ∘ u) := by
  unfold Costs.Family.value
  rw [e.scale_eq]
  change scale e.sets e.wt * (↑(e.k + dist (I ∘ u) (Z ∘ u)) : ℤ) -
    (1 + ∑ T : e.sets, e.wt T * (test T (Z ∘ u) (I ∘ u)).toInt) = _
  rw [Finset.sum_coe_sort e.sets (fun T => e.wt T * (test T (Z ∘ u) (I ∘ u)).toInt)]
  rfl

def H : (e.fam u).Height where
  h I := e.h (I ∘ u)
  symm I := (e.bounds.symmetric (I ∘ u)).symm
  bound I := (e.bounds.ordinary (I ∘ u)).trans_eq (e.ord_eq u I).symm

theorem isCenter (Z : Costs.Side) (hz : Z ∘ u ∈ e.C) : (e.H u).IsCenter Z := by
  constructor
  · change countLabels (Z ∘ u) ≤ 2*e.k+1
    have := e.sizes.sizes _ hz
    omega
  · change countLabels (opposite (Z ∘ u)) ≤ 2*e.k+1
    have := e.sizes.sizes _ (e.sizes.closed _ hz)
    omega
  · intro I
    exact (e.bounds.center (I ∘ u) _ hz).trans_eq (e.ctr_eq u I Z).symm

def looseEntry (I Z : Mask α) : (e.fam u).Entry where
  cost := e.k + dist I Z
  gain := 1 + ∑ T ∈ e.sets, e.wt T * (test T Z I).toInt
  lo := by
    apply add_nonneg (by decide)
    exact sum_nonneg fun T hT => Int.mul_nonneg (e.hw _ hT) ((by decide : ∀ b : Bool, 0 ≤ b.toInt) _)
  hi := by
    change _ ≤ 1 + ∑ T : e.sets, e.wt T
    rw [sum_coe_sort]
    apply add_le_add_right
    apply sum_le_sum
    intro T hT
    have hw := e.hw _ hT
    cases test T Z I <;> simp [hw]

theorem loose_eq (I Z : Mask α) : (e.fam u).value (e.looseEntry u I Z) = e.ctr I Z := by
  unfold Costs.Family.value
  rw [e.scale_eq]
  rfl

end Data

def rename : Flag → Costs.Flag
  | a => .a | b => .b | c => .c | d => .d

def label (v : α → State) (y : α → Costs.Column) (x : α) : Costs.Cell :=
  (rename (v x).f, y x)
def sides (Z W : Mask α) (x : α) : Costs.Column :=
  if Z x then .z else if W x then .mid else .out

def Part (v : α → State) : Prop := ∀ i, ∃ x, (v x).f = i
def sub (Z W : Mask α) : Prop := ∀ x, Z x → W x

section Bridge
omit [Fintype α]
variable (v : α → State) (y : α → Costs.Column)

theorem ab : Costs.AB ∘ label v y = AB ∘ v := by
  funext x
  simp only [Function.comp_apply,Costs.AB,Costs.A,Costs.B,AB,label]
  cases (v x).f <;> rfl
theorem ac : Costs.AC ∘ label v y = AC ∘ v := by
  funext x
  simp only [Function.comp_apply,Costs.AC,Costs.A,Costs.C,AC,label]
  cases (v x).f <;> rfl
theorem bc : Costs.BC ∘ label v y = BC ∘ v := by
  funext x
  simp only [Function.comp_apply,Costs.BC,Costs.B,Costs.C,BC,label]
  cases (v x).f <;> rfl
theorem ad : Costs.AD ∘ label v y = opposite (BC ∘ v) := by
  funext x
  simp only [Function.comp_apply,Costs.AD,Costs.A,Costs.D,BC,label,opposite]
  cases (v x).f <;> rfl
theorem bd : Costs.BD ∘ label v y = opposite (AC ∘ v) := by
  funext x
  simp only [Function.comp_apply,Costs.BD,Costs.B,Costs.D,AC,label,opposite]
  cases (v x).f <;> rfl

theorem first (Z W : Mask α) : Costs.Z ∘ label v (sides Z W) = Z := by
  funext x
  simp only [Function.comp_apply,Costs.Z,label,sides]
  cases Z x <;> cases W x <;> rfl

theorem second (Z W : Mask α) (hs : sub Z W) : Costs.W ∘ label v (sides Z W) = W := by
  funext x
  have hh := hs x
  simp only [Function.comp_apply,Costs.W,label,sides]
  cases h₁ : Z x <;> cases h₂ : W x <;> first | rfl | exact (Bool.false_ne_true (h₂.symm.trans (hh h₁))).elim

theorem flags :
    Costs.A ∘ label v y = flagSet v a ∧ Costs.B ∘ label v y = flagSet v b ∧
    Costs.C ∘ label v y = flagSet v c ∧ Costs.D ∘ label v y = flagSet v d := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext x <;>
    simp only [Function.comp_apply,Costs.A,Costs.B,Costs.C,Costs.D,flagSet,label] <;>
    cases (v x).f <;> rfl

end Bridge

namespace Data
variable (e : Data α) (v : α → State) (y : α → Costs.Column)
def O (I : Mask α) : Prop := e.h I = e.ord I
def Both (I : Mask α) : Prop := e.O I ∨ e.O (opposite I)
def At (I Z : Mask α) : Prop := e.h I = e.ctr I Z
def Mid (I : Mask α) : Prop := ∃ Z ∈ e.C, e.At I Z

theorem criterion (h : (e.H (label v y)).F) : Fineq v e.h := by
  obtain ⟨ha,hb,hc,hd⟩ := flags v y
  simp only [Costs.Family.Height.F,H,ha,hb,hc,hd,ab,ac,bc] at h
  exact h

theorem ordinary_entry (I : Costs.Side) (ho : e.O (I ∘ label v y)) :
    (e.H (label v y)).h I = (e.fam (label v y)).value ((e.fam (label v y)).ordinary I) :=
  Eq.trans ho (e.ord_eq _ I).symm

theorem center_entry (I Z : Costs.Side) (hp : e.At (I ∘ label v y) (Z ∘ label v y)) :
    (e.H (label v y)).h I = (e.fam (label v y)).value ((e.fam (label v y)).center I Z) :=
  Eq.trans hp (e.ctr_eq _ I Z).symm

theorem loose_entry (I : Costs.Side) (Z : Mask α) (hp : e.At (I ∘ label v y) Z) :
    (e.H (label v y)).h I = (e.fam (label v y)).value (e.looseEntry (label v y) (I ∘ label v y) Z) :=
  Eq.trans hp (e.loose_eq _ _ _).symm

theorem ordinaryAB (hp : e.O (AB ∘ v)) (hq : e.O (AC ∘ v)) (hr : e.Both (BC ∘ v))
    (hv : Part v) : Fineq v e.h := by
  let y : α → Costs.Column := fun _ => .z
  have hP := e.ordinary_entry v y Costs.AB (by rwa [ab])
  have hQ := e.ordinary_entry v y Costs.AC (by rwa [ac])
  apply e.criterion v y
  rcases hr with hr|hr
  · exact (e.H _).ordinary_triangle hP hQ (e.ordinary_entry v y Costs.BC (by rwa [bc]))
  · apply (e.H _).ordinary_star _ hP hQ (e.ordinary_entry v y Costs.AD (by rwa [ad]))
    change 0 < countLabels (Costs.A ∘ label v y)
    rw [(flags v y).1,count_filter,card_pos]
    obtain ⟨x,hx⟩ := hv a
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,by simp [flagSet,hx]⟩⟩

theorem one (hp : e.Mid (AB ∘ v)) (hq : e.O (opposite (AC ∘ v))) (hr : e.O (BC ∘ v)) :
    Fineq v e.h := by
  obtain ⟨Z,hz,hp⟩ := hp
  let y := sides Z Z
  apply e.criterion v y
  apply (e.H _).one (e.isCenter _ Costs.Z (by unfold y; rwa [first]))
  · apply e.center_entry v y
    unfold y
    rwa [ab,first]
  · exact e.ordinary_entry v y Costs.BC (by rwa [bc])
  · exact e.ordinary_entry v y Costs.BD (by rwa [bd])

theorem three (hp : e.Mid (AB ∘ v)) (hq : e.Mid (AC ∘ v)) (hr : e.Mid (BC ∘ v)) :
    Fineq v e.h := by
  obtain ⟨X,hx,hp⟩ := hp
  obtain ⟨Y,hy,hq⟩ := hq
  obtain ⟨Z,hz,hr⟩ := hr
  let y : α → Costs.Column := fun _ => .z
  apply e.criterion v y
  exact (e.H _).three e.sizes.labels e.flip X Y Z (e.exc _ hx) (e.exc _ hy) (e.exc _ hz)
    _ _ _ rfl rfl rfl
    (e.loose_entry v y Costs.AB X (by rwa [ab]))
    (e.loose_entry v y Costs.AC Y (by rwa [ac]))
    (e.loose_entry v y Costs.BC Z (by rwa [bc]))

theorem far (X Y : Mask α) (hd : 4*e.k-2 ≤ dist X Y)
    (hp : e.At (AB ∘ v) X) (hq : e.At (AC ∘ v) Y) (hr : e.O (BC ∘ v)) :
    Fineq v e.h := by
  let y : α → Costs.Column := fun _ => .z
  apply e.criterion v y
  exact (e.H _).two_opposite e.sizes.labels X Y hd _ _ rfl rfl
    (e.loose_entry v y Costs.AB X (by rwa [ab]))
    (e.loose_entry v y Costs.AC Y (by rwa [ac]))
    (e.ordinary_entry v y Costs.BC (by rwa [bc]))


theorem nested (X Y : Mask α) (hx : X ∈ e.C) (hy : Y ∈ e.C) (hs : sub X Y)
    (hp : e.At (AB ∘ v) X) (hq : e.At (AC ∘ v) Y) (hr : e.O (BC ∘ v)) :
    Fineq v e.h := by
  let y := sides X Y
  have hy₁ : Costs.Z ∘ label v y = X := first v X Y
  have hy₂ : Costs.W ∘ label v y = Y := second v X Y hs
  apply e.criterion v y
  apply (e.H _).nested e.hk _
    (e.isCenter _ Costs.Z (by rwa [hy₁])) (e.isCenter _ Costs.W (by rwa [hy₂]))
    (e.center_entry v y Costs.AB Costs.Z (by rwa [ab,hy₁]))
    (e.center_entry v y Costs.AC Costs.W (by rwa [ac,hy₂]))
    (e.ordinary_entry v y Costs.BC (by rwa [bc]))
  have he : countLabels (Costs.gap ∘ label v y) + countLabels X = countLabels Y := by
    simp only [countLabels,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have hh := hs x
    simp only [Function.comp_apply,Costs.gap,label,y,sides,Costs.Z,Costs.W]
    cases h₁ : X x <;> cases h₂ : Y x <;> first | rfl | exact (Bool.false_ne_true (h₂.symm.trans (hh h₁))).elim
  have hc := e.sizes.sizes _ hx
  have hd := e.sizes.sizes _ hy
  change countLabels (Costs.gap ∘ label v y) ≤ 2
  omega

/-- Classification of a pair of centers, independent of the height and weights. -/
def Geometry : Prop := ∀ u : α → State, State.z ∘ u ∈ e.C → State.w ∘ u ∈ e.C →
    sub (State.z ∘ u) (State.w ∘ u) ∨ sub (State.w ∘ u) (State.z ∘ u) ∨
    4*e.k-2 ≤ dist (State.z ∘ u) (State.w ∘ u) ∨
    Directions u (fun Z => Z ∈ e.C) e.k

/-- The single branch depending on the particular family, discharged below
for each family of the paper. -/
def Cross : Prop := ∀ u : α → State, Directions u (fun Z => Z ∈ e.C) e.k →
  Selected u e.sets e.wt e.k e.h → Fineq u e.h

theorem two (g : e.Geometry) (hc : e.Cross)
    (hp : e.Mid (AB ∘ v)) (hq : e.Mid (AC ∘ v)) (hr : e.O (BC ∘ v)) :
    Fineq v e.h := by
  obtain ⟨X,hx,hp⟩ := hp
  obtain ⟨Y,hy,hq⟩ := hq
  let u := fun x => (⟨(v x).f, X x, Y x⟩ : State)
  rcases g u hx hy with hs|hs|hd|hd
  · exact e.nested v X Y hx hy hs hp hq hr
  · apply (switched_f v e.h).mp
    obtain ⟨h₁,h₂,h₃⟩ := switched_sides v
    exact e.nested _ Y X hy hx hs (by rwa [h₁]) (by rwa [h₂]) (by rwa [h₃])
  · exact e.far v X Y hd hp hq hr
  · exact hc u hd ⟨hp,hq,hr⟩

theorem mid_opp (I : Mask α) (hm : e.Mid I) : e.Mid (opposite I) := by
  obtain ⟨Z,hz,hp⟩ := hm
  refine ⟨opposite Z,e.sizes.closed _ hz,?_⟩
  unfold At ctr
  rw [e.bounds.symmetric,opposite_value]
  exact hp

theorem both_opp (I : Mask α) (ho : e.Both I) : e.Both (opposite I) := by
  rcases ho with ho|ho
  · have he : opposite (opposite I) = I := by funext x; simp [opposite]
    exact Or.inr (by rwa [he])
  · exact Or.inl ho

theorem cases_pair (I : Mask α) : e.Both I ∨ e.Mid I := by
  rcases e.minimum.attains I with ho|ho|hc
  · exact Or.inl (Or.inl ho)
  · exact Or.inl (Or.inr ((e.bounds.symmetric I).trans ho))
  · exact Or.inr hc

end Data

/- The permutations of the four flags used for normalization. The two
independent changes of orientation flip AB,BC and AC,BC respectively.
Exchanging B,C swaps AB with AC. Exchanging A,C swaps AB with BC. -/
def orient (i : Flag) : Flag := match i with
  | a => c | b => d | c => a | d => b
def orient' (i : Flag) : Flag := match i with
  | a => b | b => a | c => d | d => c
def swapAC (i : Flag) : Flag := match i with
  | a => c | b => b | c => a | d => d

def relabel (v : α → State) (p : Flag → Flag) : α → State :=
  fun x => {v x with f := p (v x).f}

section Permute
omit [Fintype α]
variable (v : α → State) (h : Mask α → ℤ)

theorem relabel_flag (p : Flag → Flag) (hi : ∀ i, p (p i) = i) (i : Flag) :
    flagSet (relabel v p) i = flagSet v (p i) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [flagSet,relabel,beq_iff_eq]
  constructor <;> intro he <;> simpa only [hi] using congrArg p he

theorem part_relabel (p : Flag → Flag) (hi : ∀ i, p (p i) = i)
    (hv : Part v) : Part (relabel v p) := by
  intro i
  obtain ⟨x,hx⟩ := hv (p i)
  exact ⟨x,by simp [relabel,hx,hi]⟩

theorem orient_sides :
    AB ∘ relabel v orient = opposite (AB ∘ v) ∧ AC ∘ relabel v orient = AC ∘ v ∧
    BC ∘ relabel v orient = opposite (BC ∘ v) := by
  refine ⟨?_,?_,?_⟩ <;> funext x <;>
    simp only [Function.comp_apply,AB,AC,BC,relabel,opposite] <;> cases (v x).f <;> rfl

theorem orient'_sides :
    AB ∘ relabel v orient' = AB ∘ v ∧ AC ∘ relabel v orient' = opposite (AC ∘ v) ∧
    BC ∘ relabel v orient' = opposite (BC ∘ v) := by
  refine ⟨?_,?_,?_⟩ <;> funext x <;>
    simp only [Function.comp_apply,AB,AC,BC,relabel,opposite] <;> cases (v x).f <;> rfl

theorem swap_sides :
    AB ∘ relabel v swapAC = BC ∘ v ∧ AC ∘ relabel v swapAC = AC ∘ v ∧
    BC ∘ relabel v swapAC = AB ∘ v := by
  refine ⟨?_,?_,?_⟩ <;> funext x <;>
    simp only [Function.comp_apply,AB,AC,BC,relabel] <;> cases (v x).f <;> rfl

theorem swap_F : Fineq (relabel v swapAC) h ↔ Fineq v h := by
  obtain ⟨h₁,h₂,h₃⟩ := swap_sides v
  have he : ∀ i, swapAC (swapAC i) = i := by intro i; cases i <;> rfl
  simp only [Fineq,total,relabel_flag v swapAC he,h₁,h₂,h₃,swapAC]
  omega

end Permute

namespace Data
variable (e : Data α) (v : α → State)

theorem orient_F : Fineq (relabel v orient) e.h ↔ Fineq v e.h := by
  obtain ⟨h₁,h₂,h₃⟩ := orient_sides v
  have he : ∀ i, orient (orient i) = i := by intro i; cases i <;> rfl
  simp only [Fineq,total,relabel_flag v orient he,h₁,h₂,h₃,orient,e.bounds.symmetric]
  omega

theorem orient'_F : Fineq (relabel v orient') e.h ↔ Fineq v e.h := by
  obtain ⟨h₁,h₂,h₃⟩ := orient'_sides v
  have he : ∀ i, orient' (orient' i) = i := by intro i; cases i <;> rfl
  simp only [Fineq,total,relabel_flag v orient' he,h₁,h₂,h₃,orient',e.bounds.symmetric]
  omega

theorem zero (hv : Part v) (hp : e.Both (AB ∘ v)) (hq : e.Both (AC ∘ v))
    (hr : e.Both (BC ∘ v)) : Fineq v e.h := by
  have step : ∀ u : α → State, Part u → e.O (AB ∘ u) → e.Both (AC ∘ u) →
      e.Both (BC ∘ u) → Fineq u e.h := by
    intro u hu p q r
    rcases q with q|q
    · exact e.ordinaryAB u p q r hu
    · obtain ⟨h₁,h₂,h₃⟩ := orient'_sides u
      apply (e.orient'_F u).mp
      apply e.ordinaryAB _ (by rwa [h₁]) (by rwa [h₂]) (by rw [h₃]; exact e.both_opp _ r)
      exact part_relabel u orient' (by intro i; cases i <;> rfl) hu
  rcases hp with hp|hp
  · exact step v hv hp hq hr
  · obtain ⟨h₁,h₂,h₃⟩ := orient_sides v
    apply (e.orient_F v).mp
    exact step _ (part_relabel v orient (by intro i; cases i <;> rfl) hv)
      (by rwa [h₁]) (by rwa [h₂]) (by rw [h₃]; exact e.both_opp _ hr)

theorem one_any (hp : e.Mid (AB ∘ v)) (hq : e.Both (AC ∘ v))
    (hr : e.Both (BC ∘ v)) : Fineq v e.h := by
  have step : ∀ u : α → State, e.Mid (AB ∘ u) → e.O (opposite (AC ∘ u)) →
      e.Both (BC ∘ u) → Fineq u e.h := by
    intro u p q r
    rcases r with r|r
    · exact e.one u p q r
    · obtain ⟨h₁,h₂,h₃⟩ := orient_sides u
      apply (e.orient_F u).mp
      exact e.one _ (by rw [h₁];exact e.mid_opp _ p) (by rwa [h₂]) (by rwa [h₃])
  rcases hq with hq|hq
  · obtain ⟨h₁,h₂,h₃⟩ := orient'_sides v
    apply (e.orient'_F v).mp
    have he : opposite (opposite (AC ∘ v)) = AC ∘ v := by funext x; simp [opposite]
    exact step _ (by rwa [h₁]) (by rwa [h₂,he]) (by rw [h₃]; exact e.both_opp _ hr)
  · exact step v hp hq hr

theorem two_any (g : e.Geometry) (hc : e.Cross) (hp : e.Mid (AB ∘ v))
    (hq : e.Mid (AC ∘ v)) (hr : e.Both (BC ∘ v)) : Fineq v e.h := by
  rcases hr with hr|hr
  · exact e.two v g hc hp hq hr
  · obtain ⟨h₁,h₂,h₃⟩ := orient_sides v
    apply (e.orient_F v).mp
    exact e.two _ g hc (by rw [h₁];exact e.mid_opp _ hp) (by rwa [h₂]) (by rwa [h₃])


/-- All eight possible patterns of ordinary/center pair entries. Together
with orient and orient' these cover both sides of every ordinary split. -/
theorem all_patterns (g : e.Geometry) (hc : e.Cross) (hv : Part v) : Fineq v e.h := by
  obtain ⟨s₁,s₂,s₃⟩ := switched_sides v
  obtain ⟨t₁,t₂,t₃⟩ := swap_sides v
  rcases e.cases_pair (AB ∘ v) with p|p <;>
    rcases e.cases_pair (AC ∘ v) with q|q <;>
      rcases e.cases_pair (BC ∘ v) with r|r
  · exact e.zero v hv p q r
  · apply (swap_F v e.h).mp
    exact e.one_any _ (by rwa [t₁]) (by rwa [t₂]) (by rwa [t₃])
  · apply (switched_f v e.h).mp
    exact e.one_any _ (by rwa [s₁]) (by rwa [s₂]) (by rwa [s₃])
  · apply (swap_F v e.h).mp
    exact e.two_any _ g hc (by rwa [t₁]) (by rwa [t₂]) (by rwa [t₃])
  · exact e.one_any v p q r
  · apply (switched_f v e.h).mp
    apply (swap_F (switched v) e.h).mp
    obtain ⟨h₁,h₂,h₃⟩ := swap_sides (switched v)
    exact e.two_any _ g hc (by rwa [h₁,s₃]) (by rwa [h₂,s₂]) (by rwa [h₃,s₁])
  · exact e.two_any v g hc p q r
  · exact e.three v p q r

end Data

variable [DecidableEq α]

def mask (S : Finset α) : Mask α := fun x => decide (x ∈ S)

def Partition (A B C D : Finset α) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧ D.Nonempty ∧
  Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ D = univ \ (A ∪ B ∪ C)

def AllF (h : Intersection.Height α) : Prop :=
  ∀ A B C D, Partition A B C D → 0 ≤ Intersection.fDegree h A B C D

theorem mask_count (S : Finset α) : countLabels (mask S) = S.card := by
  rw [count_filter]
  congr 1
  ext
  simp [mask]

theorem mask_compl (S : Finset α) : mask Sᶜ = opposite (mask S) := by
  funext x
  simp [mask,opposite]

omit [Fintype α] in
theorem mask_union (S T : Finset α) : mask (S ∪ T) = fun x => mask S x || mask T x := by
  funext x
  simp [mask]

theorem represent {A B C D : Finset α} (hp : Partition A B C D) :
    ∃ v : α → State, Part v ∧ mask A = flagSet v a ∧ mask B = flagSet v b ∧
    mask C = flagSet v c ∧ mask D = flagSet v d ∧ univ \ (A ∪ D) = B ∪ C := by
  obtain ⟨ha,hb,hc,hd,hab,hac,hbc,he⟩ := hp
  subst D
  let v := fun x => (⟨if x ∈ A then a else if x ∈ B then b else if x ∈ C then c else d,
    false,false⟩ : State)
  have eqs : ∀ x, (mask A x = flagSet v a x) ∧ (mask B x = flagSet v b x) ∧
      (mask C x = flagSet v c x) ∧ (mask (univ \ (A ∪ B ∪ C)) x = flagSet v d x) := by
    intro x
    by_cases h₁ : x ∈ A
    · have h₂ := disjoint_left.mp hab h₁
      have h₃ := disjoint_left.mp hac h₁
      simp [mask,flagSet,v,h₁,h₂,h₃]
    by_cases h₂ : x ∈ B
    · have h₃ := disjoint_left.mp hbc h₂
      simp [mask,flagSet,v,h₁,h₂,h₃]
    by_cases h₃ : x ∈ C <;> simp [mask,flagSet,v,h₁,h₂,h₃]
  have nonempty : ∀ S i, (S : Finset α).Nonempty → mask S = flagSet v i →
      ∃ x, (v x).f = i := by
    intro S i hs he
    obtain ⟨x,hx⟩ := hs
    exact ⟨x, by simpa [flagSet,mask,hx] using congrFun he.symm x⟩
  have h₁ := funext fun x => (eqs x).1
  have h₂ := funext fun x => (eqs x).2.1
  have h₃ := funext fun x => (eqs x).2.2.1
  have h₄ := funext fun x => (eqs x).2.2.2
  refine ⟨v,?_,h₁,h₂,h₃,h₄,?_⟩
  · intro i
    cases i
    · exact nonempty _ _ ha h₁
    · exact nonempty _ _ hb h₂
    · exact nonempty _ _ hc h₃
    · exact nonempty _ _ hd h₄
  · ext x
    by_cases ha' : x ∈ A
    · simp [ha',disjoint_left.mp hab ha',disjoint_left.mp hac ha']
    · by_cases hb' : x ∈ B <;> simp [ha',hb']

namespace Data
variable (e : Data α)
def divisor : Intersection.Height α := fun S => (e.h (mask S) : ℚ)

theorem symmetric (S : Finset α) : e.divisor S = e.divisor (univ \ S) := by
  have he : univ \ S = Sᶜ := by ext; simp
  simp only [divisor,he,mask_compl,e.bounds.symmetric]

theorem integral (S : Finset α) : ∃ n : ℤ, e.divisor S = (n : ℚ) := ⟨_,rfl⟩

theorem all_f (g : e.Geometry) (hc : e.Cross) : AllF e.divisor := by
  intro A B C D hp
  obtain ⟨v,hv,h₁,h₂,h₃,h₄,hcmp⟩ := represent hp
  apply (Intersection.fTest e.divisor e.symmetric A B C D hcmp).mpr
  simp only [divisor,mask_union,h₁,h₂,h₃,h₄]
  have h := e.all_patterns v g hc hv
  unfold Fineq total at h
  exact_mod_cast h

end Data

open scoped symmDiff
theorem mask_dist (S T : Finset α) : dist (mask S) (mask T) = (S ∆ T).card := by
  rw [dist,count_filter]
  congr 1
  ext x
  by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp [mask,mem_symmDiff,hs,ht]

omit [Fintype α] in
theorem sub_mask {S T : Finset α} (h : S ⊆ T) : sub (mask S) (mask T) := by
  intro x hx
  exact decide_eq_true (h (of_decide_eq_true hx))

namespace Odd
open Blocks
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "q" => Fintype.card F
local notation "V" => Label F

def signFlip (F : Type) : Label F ≃ Label F where
  toFun x := (x.1,!x.2)
  invFun x := (x.1,!x.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

def sideAt (i : V) (large : Bool) := mask (Blocks.center i large)
def allCenters (F : Type) [Field F] [Fintype F] [DecidableEq F] :=
  univ.image fun t : Label F × Bool => sideAt t.1 t.2

theorem mem_center (X : Mask V) : X ∈ allCenters F ↔ ∃ i l, X = sideAt i l := by
  simp [allCenters,eq_comm]

theorem side_complement (i : V) (l : Bool) : opposite (sideAt i l) = sideAt i (!l) := by
  cases l <;> simp [sideAt,Blocks.center,← mask_compl]

theorem side_card (i : V) (l : Bool) :
    countLabels (sideAt i l) = if l then q+2 else q := by
  unfold sideAt
  rw [mask_count]
  have hc : (signedBlock i).card = q := block_card _ (eps_sign _)
  cases l <;> simp [Blocks.center,hc,card_compl] 
  omega

theorem sizes (hF : ringChar F ≠ 2) :
    CenterSizes (fun Z => Z ∈ allCenters F) (q/2+1) := by
  have odd := FiniteField.odd_card_of_char_ne_two hF
  constructor
  · rw [label_card]; omega
  · intro X hx
    obtain ⟨i,l,rfl⟩ := (mem_center _).mp hx
    rw [side_complement]
    exact (mem_center _).mpr ⟨i,!l,rfl⟩
  · intro X hx
    obtain ⟨i,l,rfl⟩ := (mem_center _).mp hx
    rw [side_card]
    split <;> omega

theorem exc_bound (X : Mask V) (hx : X ∈ allCenters F) :
    Costs.exceptions (signFlip F) X ≤ 2 := by
  obtain ⟨i,l,rfl⟩ := (mem_center _).mp hx
  change countLabels (fun x => sideAt i l x == sideAt i l (signFlip F x)) ≤ 2
  rw [count_filter, ← pair_card (F := F) i.1]
  apply card_le_card
  rintro ⟨z,b⟩ hx
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  obtain ⟨_,hh⟩ := mem_filter.mp hx
  change i.1 = z
  by_contra hne
  change (sideAt i l (z,b) == sideAt i l (z,!b)) = true at hh
  simp only [sideAt,mask,Blocks.center,signedBlock] at hh
  rcases off_pair hne with hs|hs <;> cases l <;>
    simp only [Bool.false_eq_true,↓reduceIte,mem_compl,Blocks.mem,Blocks.val,hs] at hh <;>
    cases b <;> cases h : i.2 <;> simp [h,eps] at hh

theorem distinct_dist (hF : ringChar F ≠ 2) {i j : V} (h : i.1 ≠ j.1) (l m : Bool) :
    dist (sideAt i l) (sideAt j m) = 2*(q/2+1) := by
  rw [sideAt,sideAt,mask_dist,center_distance hF h]
  have := FiniteField.odd_card_of_char_ne_two hF
  omega


theorem disjoint_blocks {i j : V} (hz : i.1 = j.1) (hh : i.2 ≠ j.2) :
    Disjoint (signedBlock i) (signedBlock j) := by
  rw [disjoint_left]
  intro x hx hy
  have hi := (Blocks.mem i.1 _ x).mp hx
  have hj := (Blocks.mem j.1 _ x).mp hy
  rw [hz] at hi
  have he := hi.symm.trans hj
  cases h : i.2 <;> cases h' : j.2 <;> simp [h,h',eps] at hh he

theorem same_direction_cases {i j : V} (hz : i.1 = j.1) (l m : Bool) :
    sub (sideAt i l) (sideAt j m) ∨ sub (sideAt j m) (sideAt i l) ∨
      2*q ≤ dist (sideAt i l) (sideAt j m) := by
  by_cases he : i.2 = j.2
  · obtain rfl := Prod.ext hz he
    by_cases hl : l = m
    · subst m; exact Or.inl (fun _ h => h)
    · right; right
      have hm : m = !l := by cases m <;> cases l <;> first | rfl | contradiction
      rw [hm,← side_complement]
      have hc : ∀ X : Mask V, dist X (opposite X) = Fintype.card V := by
        intro X
        have ht : ∀ b : Bool, (b != (!b)).toNat = 1 := by decide
        simp only [dist,countLabels,opposite,ht]
        simp
      rw [hc,label_card]
      omega
  have hd := disjoint_blocks hz he
  have hd' : dist (sideAt i false) (sideAt j false) = 2*q := by
    change dist (mask (signedBlock i)) (mask (signedBlock j)) = 2*q
    rw [mask_dist]
    have hu : signedBlock i ∆ signedBlock j = signedBlock i ∪ signedBlock j := by
      ext x
      have hh : x ∈ signedBlock i → x ∉ signedBlock j := fun hx => disjoint_left.mp hd hx
      simp only [mem_symmDiff,mem_union]
      tauto
    rw [hu,card_union_of_disjoint hd]
    have hc : ∀ t : V, (signedBlock t).card = q := fun t => block_card _ (eps_sign _)
    rw [hc,hc]; omega
  cases l <;> cases m
  · exact Or.inr (Or.inr hd'.ge)
  · apply Or.inl
    apply sub_mask
    intro x hx
    exact mem_compl.mpr (disjoint_left.mp hd hx)
  · apply Or.inr; apply Or.inl
    apply sub_mask
    intro x hx
    exact mem_compl.mpr (disjoint_left.mp hd.symm hx)
  · right; right
    have ht := opposite_dist (sideAt i false) (sideAt j false)
    rw [side_complement,side_complement,hd'] at ht
    exact ht.ge

omit [Field F] [DecidableEq F] in
theorem sub_distance {X Y : Mask V} (hs : sub X Y) :
    dist X Y + countLabels X = countLabels Y := by
  simp only [dist,countLabels,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases hx : X x <;> cases hy : Y x <;> first
    | rfl
    | exact (Bool.false_ne_true (hy.symm.trans (hs x hx))).elim

theorem identify (hF : ringChar F ≠ 2) (hq : 17 ≤ q)
    {i j : V} {l m : Bool} (hd : dist (sideAt i l) (sideAt j m) = 2*(q/2+1)) :
    i.1 ≠ j.1 := by
  intro he
  have h₁ := side_card i l
  have h₂ := side_card j m
  rcases same_direction_cases he l m with h|h|h
  · have hh := sub_distance h
    split_ifs at h₁ h₂ <;> omega
  · have hh := sub_distance h
    have eq : dist (sideAt j m) (sideAt i l) = dist (sideAt i l) (sideAt j m) := by
      unfold sideAt
      rw [mask_dist,mask_dist,symmDiff_comm]
    split_ifs at h₁ h₂ <;> omega
  · have := FiniteField.odd_card_of_char_ne_two hF
    omega

def build (hF : ringChar F ≠ 2) (hq : 17 ≤ q)
    (𝒯 : Finset (Finset V)) (wt : Finset V → ℤ)
    (hw : ∀ T ∈ 𝒯, 0 ≤ wt T) (ht : ∀ T ∈ 𝒯, q/2 ≤ T.card) : Data V where
  C := allCenters F
  k := q/2+1
  hk := by omega
  sets := 𝒯
  wt := wt
  hw := hw
  big := ht
  sizes := sizes hF
  flip := signFlip F
  exc := exc_bound

theorem geometry (hF : ringChar F ≠ 2) (hq : 17 ≤ q)
    (𝒯 : Finset (Finset V)) (wt : Finset V → ℤ)
    (hw : ∀ T ∈ 𝒯, 0 ≤ wt T) (ht : ∀ T ∈ 𝒯, q/2 ≤ T.card)

    : (build hF hq 𝒯 wt hw ht).Geometry := by
  intro u hz hw'
  obtain ⟨i,l,hz'⟩ := (mem_center _).mp hz
  obtain ⟨j,m,hw''⟩ := (mem_center _).mp hw'
  by_cases he : i.1 = j.1
  · rw [hz',hw'']
    rcases same_direction_cases he l m with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · right; right; left
      change 4*(q/2+1)-2 ≤ _
      have := FiniteField.odd_card_of_char_ne_two hF
      omega
  right; right; right
  refine ⟨hz,hw',?_,?_⟩
  · rw [hz',hw'']
    exact distinct_dist hF he l m
  · intro Y hY
    obtain ⟨r,s,rfl⟩ := (mem_center _).mp hY
    rw [hz',hw'']
    by_cases hr : i.1 = r.1
    · exact Or.inr (distinct_dist hF (fun h => he (hr.trans h.symm)) m s)
    · exact Or.inl (distinct_dist hF hr l s)


def E (F : Type) [Field F] [Fintype F] [DecidableEq F] : Finset (Finset (Label F)) :=
  (univ.filter (fun t : Label F × Label F => t.1.1 ≠ t.2.1)).image
    (fun t => signedBlock t.1 ∩ signedBlock t.2)

theorem family : blockPairs (E F) signedBlock Prod.fst := by
  intro T
  simp [E,eq_comm]

theorem member_card (hchar : ringChar F ≠ 2) {T : Finset V} (hT : T ∈ E F) :
    T.card = q/2 := by
  obtain ⟨i,j,hij,rfl⟩ := (family T).mp hT
  exact common_card hchar hij (eps_sign _) (eps_sign _)

theorem signed_same (i j : V) (h : i.1 = j.1) (l : Bool) :
    ∃ b, ∀ x ∈ signedBlock j, sideAt i l x = b := by
  by_cases he : i.2 = j.2
  · obtain rfl := Prod.ext h he
    refine ⟨!l,?_⟩
    intro x hx
    cases l <;> simp [sideAt,mask,Blocks.center,hx]
  · have hd := disjoint_blocks h he
    refine ⟨l,?_⟩
    intro x hx
    have hn := disjoint_left.mp hd.symm hx
    cases l <;> simp [sideAt,mask,Blocks.center,hn]

theorem actual_blocks (v : V → State) (p : State → Bool) (i : V) (l : Bool)
    (he : p ∘ v = sideAt i l) :
    centerBlocks v signedBlock Prod.fst p i.1 := by
  have he' : ∀ x, p (v x) = sideAt i l x := fun x => congrFun he x
  constructor
  · intro b
    by_cases hb : b = !l
    · refine ⟨i,rfl,?_⟩
      intro x hx
      rw [he',hb]
      cases l <;> simp [sideAt,mask,Blocks.center,hx]
    · let j : V := (i.1,!i.2)
      have hd := disjoint_blocks (i := i) (j := j) rfl (by simp [j])
      refine ⟨j,rfl,?_⟩
      intro x hx
      have hn := disjoint_left.mp hd.symm hx
      rw [he']
      cases l <;> cases b <;> first | contradiction | simp [sideAt,mask,Blocks.center,hn]
  · intro j hj
    obtain ⟨b,hb⟩ := signed_same i j hj.symm l
    exact ⟨b,fun x hx => (he' x).trans (hb x hx)⟩

theorem find_blocks (hchar : ringChar F ≠ 2) (hsize : 17 ≤ q)
    (u : V → State) (hd : Directions u (fun X => X ∈ allCenters F) (q/2+1)) :
    ∃ dz dw : Option F, dz ≠ dw ∧ centerBlocks u signedBlock Prod.fst State.z dz ∧
      centerBlocks u signedBlock Prod.fst State.w dw := by
  obtain ⟨i,l,hz⟩ := (mem_center _).mp hd.first
  obtain ⟨j,m,hw'⟩ := (mem_center _).mp hd.second
  have hh := hd.distance
  rw [hz,hw'] at hh
  exact ⟨i.1,j.1,identify hchar hsize hh,actual_blocks u State.z i l hz,
    actual_blocks u State.w j m hw'⟩

theorem witnesses_E (hchar : ringChar F ≠ 2) (hsize : 17 ≤ q)
    (u : V → State) (hd : Directions u (fun X => X ∈ allCenters F) (q/2+1)) :
    witnesses u (E F) := by
  obtain ⟨_,_,hne,hz,hw'⟩ := find_blocks hchar hsize u hd
  exact block_witnesses u (E F) signedBlock Prod.fst hne hz hw' family

def uniform (hchar : ringChar F ≠ 2) (hsize : 17 ≤ q) : Data V :=
  build hchar hsize (E F) (fun _ => 1) (fun _ _ => by decide)
    (fun _ hT => (member_card hchar hT).ge)

theorem uniform_nef (hchar : ringChar F ≠ 2) (hsize : 17 ≤ q)
    (ho : 25 < q ∨ q = 19 ∨ q = 23) : AllF (uniform hchar hsize).divisor := by
  apply Data.all_f _ (geometry hchar hsize (E F) (fun _ => 1) (fun _ _ => by decide)
    (fun _ hT => (member_card hchar hT).ge))
  intro u hd hp
  obtain ⟨_,_,hne,hz,hw'⟩ := find_blocks hchar hsize u hd
  have hn : nonemptyFamily (E F) := by
    intro T hT
    rw [← card_pos,member_card hchar hT]
    omega
  exact uniform_fineq u _ _ _ (E F) signedBlock Prod.fst hne hz hw' family (four_meet hchar ho)
    hn (sizes hchar).labels hd (uniform hchar hsize).bounds hp


open Intersection

theorem degree (hF : ringChar F ≠ 2) (hq : 17 ≤ q)
    (𝒯 : Finset (Finset V)) (wt : Finset V → ℤ)
    (hw : ∀ T ∈ 𝒯, 0 ≤ wt T) (ht : ∀ T ∈ 𝒯, q/2 ≤ T.card) :
    liftedDegree (build hF hq 𝒯 wt hw ht).divisor recorded ((q/2 : ℕ) : ℚ) =
      -2*((q : ℚ)+1) := by
  let e := build hF hq 𝒯 wt hw ht
  have small : ∀ S : Finset V, S.card ≤ 2 →
      e.divisor S = ((Ties.scale 𝒯 wt : ℤ) : ℚ) * S.card := by
    intro S hs
    have ht' : ∀ T ∈ 𝒯, 2 < T.card := fun T hT => by have := ht T hT; omega
    have hl := height_small 𝒯 wt (fun Z => Z ∈ allCenters F) (q/2+1) e.h
      e.sizes e.minimum hw ht' (by omega) (mask S) (by rwa [mask_count])
    simp only [Data.divisor,hl,mask_count,Int.cast_mul,Int.cast_natCast]
  have big : ∀ i : V, e.divisor (signedBlock i) =
      (((q/2 : ℕ) : ℚ)+1) * (Ties.scale 𝒯 wt : ℚ) - 1 := by
    intro i
    have hmem : mask (signedBlock i) ∈ allCenters F := (mem_center _).mpr ⟨i,false,rfl⟩
    have hl := height_center 𝒯 wt (fun Z => Z ∈ allCenters F) (q/2+1) e.h
      e.sizes e.minimum hw (by omega) _ hmem
    rw [Data.divisor,hl,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_one,
      Nat.cast_add,Nat.cast_one,mul_comm]
  apply uniform_degree hF _ (Ties.scale 𝒯 wt : ℚ)
  · intro i
    change e.divisor {i} = _
    simp [small _ (show ({i} : Finset V).card ≤ 2 by simp)]
  · intro z
    exact ⟨big (z,true),big (z,false)⟩
  · intro z
    change e.divisor (pair z) = _
    rw [small _ (by rw [pair_card]),pair_card]
    push_cast
    ring

/-- Numerical conclusion of the construction, using exactly the pullback
and F-curve formulas in §§2–3. -/
def Result (e : Data V) : Prop :=
  (∀ S, e.divisor S = e.divisor (univ \ S)) ∧
  (∀ S, ∃ n : ℤ, e.divisor S = (n : ℚ)) ∧
  AllF e.divisor ∧
  liftedDegree e.divisor recorded ((q/2 : ℕ) : ℚ) = -2*((q : ℚ)+1)

theorem result (hF : ringChar F ≠ 2) (hq : 17 ≤ q)
    (𝒯 : Finset (Finset V)) (wt : Finset V → ℤ)
    (hw : ∀ T ∈ 𝒯, 0 ≤ wt T) (ht : ∀ T ∈ 𝒯, q/2 ≤ T.card)
    (hc : (build hF hq 𝒯 wt hw ht).Cross) : Result (build hF hq 𝒯 wt hw ht) :=
  ⟨Data.symmetric _,Data.integral _, Data.all_f _ (geometry hF hq 𝒯 wt hw ht) hc,
    degree hF hq 𝒯 wt hw ht⟩

/-- Theorem 8.16. No unproved incidence or F-nefness hypothesis. -/
theorem theorem_8_16 (hF : ringChar F ≠ 2) (ho : 25 < q ∨ q = 19 ∨ q = 23) :
    Result (uniform hF (by omega)) := by
  refine ⟨Data.symmetric _,Data.integral _,uniform_nef hF _ ho,?_⟩
  exact degree hF (by omega) (E F) (fun _ => 1) (fun _ _ => by decide)
    (fun _ hT => (member_card hF hT).ge)

open Numerical

/-- Standard geometric realization of §§2–3. The only input about each
intersection is its formula, with arbitrary symmetric height and without
any positivity or sign condition. -/
structure Realization (X : Space) (F : Type) [Field F] [Fintype F] [DecidableEq F] where
  hDiv : Intersection.Height (Label F) → X.Divisor
  paired : X.Curve
  flag : ∀ h, (∀ S, h S = h (univ \ S)) → ∀ f, X.IsF f →
    ∃ A B C D, Partition A B C D ∧ X.degree (hDiv h) f = fDegree h A B C D
  curve : ∀ h, (∀ S, h S = h (univ \ S)) →
    X.degree (hDiv h) paired = liftedDegree h recorded ((Fintype.card F / 2 : ℕ) : ℚ)

theorem atDegree {X : Space} (r : Realization X F) {e : Data V} (hr : Result e) :
    X.AtDegree (-2*((q : ℚ)+1)) := by
  refine ⟨r.hDiv e.divisor,r.paired,?_,(r.curve _ hr.1).trans hr.2.2.2⟩
  intro f hf
  obtain ⟨A,B,C,D,hp,he⟩ := r.flag _ hr.1 f hf
  rw [he]
  exact hr.2.2.1 A B C D hp

theorem uniform_atDegree {X : Space} (r : Realization X F) (hF : ringChar F ≠ 2)
    (ho : 25 < q ∨ q = 19 ∨ q = 23) : X.AtDegree (-2*((q : ℚ)+1)) :=
  atDegree r (theorem_8_16 hF ho)


/-! The two weighted families of §8.3. -/
def K (F : Type) [Field F] [Fintype F] [DecidableEq F] : Finset (Finset (Label F)) :=
  (univ.filter (fun t : Label F × Label F => t.1.1 ≠ t.2.1)).image
    (fun t => (signedBlock t.1)ᶜ ∩ (signedBlock t.2)ᶜ)

theorem K_def (T : Finset V) : T ∈ K F ↔
    ∃ i j : V, i.1 ≠ j.1 ∧ T = (signedBlock i)ᶜ ∩ (signedBlock j)ᶜ := by
  simp [K,eq_comm]

theorem K_card (hF : ringChar F ≠ 2) {T : Finset V} (hT : T ∈ K F) :
    T.card = q/2+2 := by
  obtain ⟨i,j,hij,rfl⟩ := (K_def _).mp hT
  have he : (signedBlock i)ᶜ ∩ (signedBlock j)ᶜ = (signedBlock i ∪ signedBlock j)ᶜ := by
    ext
    simp
  rw [he,card_compl,label_card]
  have h := card_union_add_card_inter (signedBlock i) (signedBlock j)
  have hh := member_card hF ((family _).mpr ⟨i,j,hij,rfl⟩)
  have hc : ∀ t : V, (signedBlock t).card = q := fun t => block_card _ (eps_sign _)
  rw [hc,hc] at h
  omega

def histogram (H J : Finset V) (n : ℕ) : ℕ :=
  ((E F).filter fun T => T ⊆ H ∧ (T ∩ J).card = n).card
def pieces (i : V) : Finset (Finset V) :=
  let H := signedBlock i
  ((H.powersetCard 4).filter fun J =>
    histogram H J 0 = 2 ∧ histogram H J 1 = 10 ∧ histogram H J 2 = 12 ∧
    histogram H J 3 = 10 ∧ histogram H J 4 = 0).image fun J => H \ J
def L (F : Type) [Field F] [Fintype F] [DecidableEq F] : Finset (Finset (Label F)) :=
  (univ : Finset (Label F)).biUnion pieces

theorem L_card {T : Finset V} (hT : T ∈ L F) : T.card = q-4 := by
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hT
  unfold pieces at h
  obtain ⟨J,hJ,rfl⟩ := mem_image.mp h
  obtain ⟨hj,hc⟩ := mem_powersetCard.mp (mem_filter.mp hJ).1
  rw [card_sdiff_of_subset hj,hc]
  exact congrArg (· - 4) (block_card _ (eps_sign _))

def weighted (F : Type) [Field F] [Fintype F] [DecidableEq F] (extra : Finset (Finset (Label F))) :=
  E F ∪ K F ∪ extra

def weight (e : ℤ) (T : Finset V) : ℤ :=
  if T ∈ E F then e else if T ∈ K F then 3 else 10000

theorem separate (hF : ringChar F ≠ 2) (extra : Finset (Finset V))
    (hs : ∀ T ∈ extra, q/2+2 < T.card) (e : ℤ) :
    WeightedFamily (weighted F extra) (weight e) (E F) (K F) extra e 10000 := by
  have hd : Disjoint (E F) (K F) := by
    apply disjoint_left.mpr
    intro T h₁ h₂
    have h₃ := member_card hF h₁
    have h₄ := K_card hF h₂
    omega
  have hd' : Disjoint (E F ∪ K F) extra := by
    apply disjoint_left.mpr
    intro T h₁ h₂
    have h₃ := hs T h₂
    rcases mem_union.mp h₁ with h₁|h₁
    · have := member_card hF h₁; omega
    · have := K_card hF h₁; omega
  refine ⟨rfl,hd,hd',?_,?_,?_⟩
  · intro T hT
    simp [weight,hT]
  · intro T hT
    simp [weight,hT,disjoint_left.mp hd.symm hT]
  · intro T hT
    have hh := disjoint_left.mp hd'.symm hT
    simp only [mem_union,not_or] at hh
    simp [weight,hh.1,hh.2]

theorem family_25 (hF : ringChar F ≠ 2) :
    WeightedFamily (weighted F ∅) (weight 4000) (E F) (K F) ∅ 4000 0 := by
  have hf := separate hF ∅ (by simp) 4000
  exact ⟨hf.all,hf.disjointEK,hf.disjointL,hf.weightE,hf.weightK,by simp⟩

theorem family_17 (hF : ringChar F ≠ 2) (ho : q = 17) :
    WeightedFamily (weighted F (L F)) (weight 100000000) (E F) (K F) (L F) 100000000 10000 := by
  apply separate hF
  intro T hT
  rw [L_card hT]
  omega

theorem weighted_big (hF : ringChar F ≠ 2) (extra : Finset (Finset V))
    (hs : ∀ T ∈ extra, q/2 ≤ T.card) : ∀ T ∈ weighted F extra, q/2 ≤ T.card := by
  intro T hT
  rw [weighted,mem_union,mem_union] at hT
  rcases hT with (h|h)|h
  · exact (member_card hF h).ge
  · rw [K_card hF h]; omega
  · exact hs _ h

def weighted25 (hF : ringChar F ≠ 2) (ho : q = 25) : Data V :=
  build hF (by omega) (weighted F ∅) (weight 4000)
    (weights_nonnegative _ _ _ _ _ (family_25 hF) (by decide) (by decide))
    (weighted_big hF _ (by simp))

def weighted17 (hF : ringChar F ≠ 2) (ho : q = 17) : Data V :=
  build hF (by omega) (weighted F (L F)) (weight 100000000)
    (weights_nonnegative _ _ _ _ _ (family_17 hF ho) (by decide) (by decide))
    (weighted_big hF _ (by intro T hT; rw [L_card hT]; omega))

theorem result_build (hF : ringChar F ≠ 2) (hq : 17 ≤ q)
    (𝒯 : Finset (Finset V)) (wt : Finset V → ℤ)
    (hw : ∀ T ∈ 𝒯, 0 ≤ wt T) (ht : ∀ T ∈ 𝒯, q/2 ≤ T.card)
    (hc : ∀ u : V → State, Directions u (fun X => X ∈ allCenters F) (q/2+1) →
      Selected u 𝒯 wt (q/2+1) (height 𝒯 wt (q/2+1) (allCenters F)) →
      Fineq u (height 𝒯 wt (q/2+1) (allCenters F))) :
    Result (build hF hq 𝒯 wt hw ht) :=
  result hF hq 𝒯 wt hw ht hc

theorem weighted25_result (hF : ringChar F ≠ 2) (ho : q = 25)
    (hi : Facts25 (fun X => X ∈ allCenters F) (E F) (K F)) :
    Result (weighted25 hF ho) := by
  unfold weighted25
  apply result_build
  have hk : q/2+1 = 13 := by omega
  rw [hk]
  have hs := sizes hF
  rw [hk] at hs
  intro u hd hp
  exact weighted25_fineq u _ _ _ _ _ _ hs (height_bounds _ _ _ _ hs) hd hp (family_25 hF) hi

theorem weighted17_result (hF : ringChar F ≠ 2) (ho : q = 17)
    (hi : Facts17 (fun X => X ∈ allCenters F) (E F) (K F) (L F)) :
    Result (weighted17 hF ho) := by
  unfold weighted17
  apply result_build
  have hk : q/2+1 = 9 := by omega
  rw [hk]
  have hs := sizes hF
  rw [hk] at hs
  intro u hd hp
  exact weighted17_fineq u _ _ _ _ _ _ _ hs (height_bounds _ _ _ _ hs) hd hp (family_17 hF ho) hi


/-! Reduce the weighted applications to *finite incidence tests* on the
sets of §8.3. None of these tests quantifies over flag partitions.
The caps and family size hypotheses, ordinary witnesses in R and S,
and the K witness in S have already been proved or are proved below. -/
def pairState (X Y : Mask V) : V → State := fun x => ⟨a, X x, Y x⟩
def ec (i j : V) (large : Bool) : V → State :=
  pairState (sideAt i false) (sideAt j large)
def exList (v : V → State) := (E F).filter fun T => exceptional (hits v T)
def missingS (v : V → State) (T : Finset V) := both (hits v T) && !hits v T S

def colsA (v : V → State) (𝒜 : Finset (Finset V)) (J : Finset V) : ℕ :=
  (𝒜.filter fun T => T ⊆ traceOn v S univ ∪ J).card
def colsB (v : V → State) (𝒜 : Finset (Finset V)) (J : Finset V) : ℕ :=
  (𝒜.filter fun T => crosses (hits v T) State.w ∧
    (T.filter fun x => !(v x).w) ⊆ traceOn v P univ \ J).card

abbrev C1 (v : V → State) : Prop :=
  ∀ T ∈ E F, both (hits v T) → hits v T R ∧ hits v T S

abbrev C2 (v : V → State) : Prop :=
  (∀ T ∈ E F, both (hits v T) → hits v T S) ∧
  (∀ T ∈ K F, both (hits v T) → hits v T R) ∧
  (∀ T ∈ K F, missingS v T → ∀ U ∈ exList v,
    ((T ∩ U).filter fun x => P (v x)).Nonempty ∧
    ((T ∩ U).filter fun x => Q (v x)).Nonempty)

abbrev C3 (v : V → State) : Prop :=
  ∀ T ∈ exList v, ∀ U ∈ exList v, T ≠ U →
    7 ≤ (unionTwo v P T U).card ∧ 7 ≤ (unionTwo v Q T U).card

abbrev C4side (v : V → State) (p : State → Bool) : Prop :=
  (∀ T ∈ exList v, (traceOn v p T).card = 3) ∧
  (∀ T ∈ exList v, ∀ U ∈ exList v, T ≠ U → traceOn v p T ≠ traceOn v p U) ∧
  (∀ T ∈ exList v, ∀ U ∈ exList v, ∀ W ∈ exList v,
    T ≠ U → T ≠ W → U ≠ W → 5 ≤ (unionTwo v p T U ∪ traceOn v p W).card) ∧
  (∀ T ∈ L F, exceptional (hits v T) → 5 ≤ (traceOn v p T).card)

abbrev C4 (v : V → State) : Prop :=
  (∀ T ∈ L F, both (hits v T) → hits v T S) ∧ C4side v P ∧ C4side v Q

abbrev C5 (v : V → State) : Prop :=
  ∀ T ∈ exList v, ∀ U ∈ exList v, T ≠ U →
    let J := unionTwo v P T U
    J.card = 4 →
    (colsA v (E F) J = 1 ∧ colsB v (E F) J = 1 ∧
      colsA v (L F) J = 0 ∧ colsB v (L F) J = 1) ∨
    (colsA v (E F) J = 1 ∧ colsB v (E F) J = 2 ∧
      colsA v (L F) J = 0 ∧ colsB v (L F) J = 0)

/-- The ordered pair convention includes the P and Q versions of (C5). -/
abbrev Check17 (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  (K F).card = 612 ∧ (L F).card = 4896 ∧
  ∀ i j : Label F, i.1 ≠ j.1 → C1 (ec i j true) ∧ C2 (ec i j false) ∧
    C4 (ec i j false) ∧ C5 (ec i j false)

abbrev Check25 (F : Type) [Field F] [Fintype F] [DecidableEq F] : Prop :=
  (K F).card = 1300 ∧
  ∀ i j : Label F, i.1 ≠ j.1 → C1 (ec i j true) ∧ C2 (ec i j false) ∧ C3 (ec i j false)

theorem represented_pair (hF : ringChar F ≠ 2) (hq : 17 ≤ q)
    (v : V → State) (hd : Directions v (fun X => X ∈ allCenters F) (q/2+1))
    (l : Bool) (hz : size v State.z = q) (hw : size v State.w = if l then q+2 else q) :
    ∃ i j : V, i.1 ≠ j.1 ∧ pairState (State.z ∘ v) (State.w ∘ v) = ec i j l := by
  obtain ⟨i,s,h₁⟩ := (mem_center _).mp hd.first
  obtain ⟨j,t,h₂⟩ := (mem_center _).mp hd.second
  have hh := hd.distance
  change countLabels (State.z ∘ v) = q at hz
  change countLabels (State.w ∘ v) = _ at hw
  rw [h₁,side_card] at hz
  rw [h₂,side_card] at hw
  have hs : s = false := by cases s <;> simp at hz ⊢
  have ht : t = l := by cases t <;> cases l <;> simp at hw ⊢
  subst s t
  rw [h₁,h₂] at hh
  exact ⟨i,j,identify hF hq hh,by rw [h₁,h₂]; rfl⟩

theorem k_witness (hF : ringChar F ≠ 2) (hq : 17 ≤ q)
    (v : V → State) (hd : Directions v (fun X => X ∈ allCenters F) (q/2+1))
    (hz : size v State.z = q) (hw : size v State.w = q) :
    ∃ T ∈ K F, inside (hits v T) S := by
  obtain ⟨i,j,hij,hpair⟩ := represented_pair hF hq v hd false hz hw
  refine ⟨_,(K_def _).mpr ⟨i,j,hij,rfl⟩,(inside_iff _ _ _).mpr ?_⟩
  intro x hx
  obtain ⟨ha,hb⟩ := mem_inter.mp hx
  change S (pairState (State.z ∘ v) (State.w ∘ v) x) = true
  rw [hpair]
  simp [S,ec,pairState,sideAt,Blocks.center,mask,mem_compl.mp ha,mem_compl.mp hb]

theorem from_C2 (v : V → State) (hc : C2 v) (hs : ∃ T ∈ K F, inside (hits v T) S) :
    missesNoS v (E F) ∧ KIncidence v (E F) (K F) := by
  refine ⟨hc.1,hs,hc.2.1,?_⟩
  intro T ht hb hS U hu
  have hl : missingS v T = true := by simp [missingS,hb,hS]
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := hc.2.2 T ht hl U (mem_filter.mpr hu)
  obtain ⟨h₁,hp⟩ := mem_filter.mp hx
  obtain ⟨h₂,hq⟩ := mem_filter.mp hy
  exact ⟨⟨x,(mem_inter.mp h₁).1,(mem_inter.mp h₁).2,hp⟩,
    ⟨y,(mem_inter.mp h₂).1,(mem_inter.mp h₂).2,hq⟩⟩

theorem from_C4 (v : V → State) (p : State → Bool) (hc : C4side v p) :
    Trace17 v (E F) (L F) p := by
  have hm : ∀ T, excIn v (E F) T → T ∈ exList v := fun _ h => mem_filter.mpr h
  refine ⟨trace_pair_from_C4 v (E F) p (fun T h => hc.1 T (hm _ h)) ?_,?_,?_⟩
  · exact fun T U ht hu => hc.2.1 T (hm _ ht) U (hm _ hu)
  · exact fun T U W ht hu hw => hc.2.2.1 T (hm _ ht) U (hm _ hu) W (hm _ hw)
  · exact fun T ht => hc.2.2.2 T ht.1 ht.2

theorem from_C5 (v : V → State) (hc : C5 v) : counts17 v (E F) (L F) := by
  intro T U ht hu hne he hs
  have h := hc T (mem_filter.mpr ht) U (mem_filter.mpr hu) hne
  dsimp only at h
  rw [he] at h
  have ha : ∀ 𝒜, tally v 𝒜 inJ = (colsA v 𝒜 (dTrace v P) : ℤ) := by
    intro 𝒜
    rw [tally_filter,colsA]
    congr 2
    apply filter_congr
    exact fun t _ => (c5_tests v t).1
  have hb : ∀ 𝒜, tally v 𝒜 inU = (colsB v 𝒜 (dTrace v P) : ℤ) := by
    intro 𝒜
    rw [tally_filter,colsB]
    congr 2
    apply filter_congr
    exact fun t _ => (c5_tests v t).2
  simp only [ha,hb]
  exact_mod_cast h hs


theorem facts25 (hF : ringChar F ≠ 2) (ho : q = 25) (hc : Check25 F) :
    Facts25 (fun X => X ∈ allCenters F) (E F) (K F) := by
  have hq : 17 ≤ q := by omega
  have hk : q/2+1 = 13 := by omega
  have rows : ∀ v : V → State, Directions v (fun X => X ∈ allCenters F) 13 →
      size v State.z = 25 → size v State.w = 25 →
      (missesNoS v (E F) ∧ KIncidence v (E F) (K F)) ∧ C3 v := by
    intro v hd hz hw
    rw [← hk] at hd
    rw [← ho] at hz hw
    obtain ⟨i,j,hne,he⟩ := represented_pair hF hq v hd false hz hw
    have hs := (hc.2 i j hne).2
    rw [← he] at hs
    exact ⟨from_C2 v hs.1 (k_witness hF hq v hd hz hw),hs.2⟩
  refine ⟨?_,?_,hc.1,?_,?_,fun v hd hz hw => (rows v hd hz hw).1,?_⟩
  · intro T hT
    rw [← card_pos,member_card hF hT,ho]
    decide
  · intro T hT
    rw [← card_pos,K_card hF hT,ho]
    decide
  · intro v hd
    rw [← hk] at hd
    exact witnesses_E hF hq v hd
  · intro v hd hz hw
    rw [← hk] at hd
    obtain ⟨i,j,hne,he⟩ := represented_pair hF hq v hd true (hz.trans ho.symm)
      (by simp only [↓reduceIte]; omega)
    have hh := (hc.2 i j hne).1
    rw [← he] at hh
    exact hh
  · intro v hd hz hw T U ht hu
    exact (rows v hd hz hw).2 T (mem_filter.mpr ht) U (mem_filter.mpr hu)

theorem facts17 (hF : ringChar F ≠ 2) (ho : q = 17) (hc : Check17 F) :
    Facts17 (fun X => X ∈ allCenters F) (E F) (K F) (L F) := by
  have hq : 17 ≤ q := by omega
  have hk : q/2+1 = 9 := by omega
  have rows : ∀ v : V → State, Directions v (fun X => X ∈ allCenters F) 9 →
      size v State.z = 17 → size v State.w = 17 →
      (missesNoS v (E F) ∧ KIncidence v (E F) (K F)) ∧ C4 v ∧ C5 v := by
    intro v hd hz hw
    rw [← hk] at hd
    rw [← ho] at hz hw
    obtain ⟨i,j,hne,he⟩ := represented_pair hF hq v hd false hz hw
    have hs := (hc.2.2 i j hne).2
    rw [← he] at hs
    exact ⟨from_C2 v hs.1 (k_witness hF hq v hd hz hw),hs.2⟩
  refine ⟨?_,?_,?_,hc.1,hc.2.1,?_,?_,fun v hd hz hw => (rows v hd hz hw).1,?_,?_⟩
  · intro T hT
    rw [member_card hF hT,ho]
    decide
  · intro T hT
    rw [← card_pos,K_card hF hT,ho]
    decide
  · intro T hT
    rw [L_card hT,ho]
    decide
  · intro v hd
    rw [← hk] at hd
    exact witnesses_E hF hq v hd
  · intro v hd hz hw
    rw [← hk] at hd
    obtain ⟨i,j,hne,he⟩ := represented_pair hF hq v hd true (hz.trans ho.symm)
      (by simp only [↓reduceIte]; omega)
    have hh := (hc.2.2 i j hne).1
    rw [← he] at hh
    exact hh
  · intro v hd hz hw
    have hh := (rows v hd hz hw).2.1
    exact ⟨hh.1,from_C4 v _ hh.2.1,from_C4 v _ hh.2.2⟩
  · intro v hd hz hw _
    exact from_C5 v (rows v hd hz hw).2.2

/-- Theorem 8.18, with Proposition 8.19 as explicit finite incidence input. -/
theorem theorem_8_18_17 (hF : ringChar F ≠ 2) (ho : q = 17) (hc : Check17 F) :
    Result (weighted17 hF ho) :=
  weighted17_result hF ho (facts17 hF ho hc)

theorem theorem_8_18_25 (hF : ringChar F ≠ 2) (ho : q = 25) (hc : Check25 F) :
    Result (weighted25 hF ho) :=
  weighted25_result hF ho (facts25 hF ho hc)


/-! The collineation reduction for the finite incidence tests. Two prescribed
signed blocks of different directions can be normalized simultaneously. -/

abbrev firstBlock (F : Type) [Zero F] : Label F := (some 0,true)
abbrev lastBlock (F : Type) : Label F := (none,true)
local notation "χ" => quadraticChar F

def transform (p r u : F × F) : F × F := (Four.atPoint u p, Four.atPoint u r)
def pullPoint (p r x : F × F) : F × F :=
  (x.1*p.1+x.2*r.1,x.1*p.2+x.2*r.2)

omit [Fintype F] [DecidableEq F] in
theorem transform_inj {p r : F × F} (hd : Four.det p r ≠ 0) :
    Function.Injective (transform p r) := by
  have inv : ∀ u : F × F, (transform p r u).1 * r.2 - (transform p r u).2 * p.2 =
      Four.det p r * u.1 ∧
      (transform p r u).2 * p.1 - (transform p r u).1 * r.1 = Four.det p r * u.2 := by
    intro u
    simp only [transform,Four.atPoint,Four.det]
    constructor <;> ring
  intro u v he
  apply Prod.ext
  · exact mul_left_cancel₀ hd (by rw [← (inv u).1,← (inv v).1,he])
  · exact mul_left_cancel₀ hd (by rw [← (inv u).2,← (inv v).2,he])

omit [Fintype F] [DecidableEq F] in
theorem trans_eval (p r u x : F × F) :
    Four.atPoint (transform p r u) x = Four.atPoint u (pullPoint p r x) := by
  simp only [Four.atPoint,transform,pullPoint]
  ring

omit [Fintype F] [DecidableEq F] in
theorem project_point {p r : F × F} (hd : Four.det p r ≠ 0) (z : Option F) :
    ∃ w : Option F, ∃ a : F, a ≠ 0 ∧ pullPoint p r (pt z) = Blocks.scale a (pt w) := by
  have hn : pullPoint p r (pt z) ≠ (0,0) := by
    have ht : transform (p.1,r.1) (p.2,r.2) (pt z) = pullPoint p r (pt z) := rfl
    rw [← ht]
    have h₀ : transform (p.1,r.1) (p.2,r.2) (0,0) = (0,0) := by simp [transform,Four.atPoint]
    rw [← h₀]
    exact (transform_inj (p := (p.1,r.1)) (r := (p.2,r.2))
      (by simpa [Four.det,mul_comm] using hd)).ne (by cases z <;> simp [pt])
  generalize pullPoint p r (pt z) = x at *
  by_cases hx : x.1 = 0
  · exact ⟨none,x.2,fun he => hn (Prod.ext hx he),by ext <;> simp [pt,Blocks.scale,hx]⟩
  · exact ⟨some (x.2/x.1),x.1,hx,by ext <;> simp [pt,Blocks.scale,mul_div_cancel₀ _ hx]⟩

theorem sign_factor (hF : ringChar F ≠ 2) (b : Bool) :
    ∃ a : F, a ≠ 0 ∧ χ a = eps b := by
  obtain ⟨a,ha⟩ : ∃ a : F, χ a = eps b := by
    cases b
    · exact quadraticChar_exists_neg_one hF
    · exact ⟨1,map_one _⟩
  exact ⟨a,fun h => (eps_sign b).ne (by rw [← ha,h,MulChar.map_zero]),ha⟩

omit [Fintype α] [DecidableEq α] in
theorem reindex_mem (σ : α ≃ α) (T : Finset α) (x : α) :
    x ∈ T.map σ.toEmbedding ↔ σ.symm x ∈ T := by
  rw [mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa using hy
  · intro hx
    exact ⟨σ.symm x,hx,σ.apply_symm_apply x⟩

def movesBlocks (σ : V ≃ V) : Prop :=
  ∀ i : V, ∃ j : V, (signedBlock i).map σ.toEmbedding = signedBlock j

/-- Construct the normalization on labels by applying the transpose of a
change of coordinates to representatives of the signed linear forms. -/
theorem normalize_blocks (hF : ringChar F ≠ 2) {i j : V} (hne : i.1 ≠ j.1) :
    ∃ σ : V ≃ V, movesBlocks σ ∧
      (signedBlock (firstBlock F)).map σ.toEmbedding = signedBlock i ∧
      (signedBlock (lastBlock F)).map σ.toEmbedding = signedBlock j := by
  classical
  obtain ⟨s,hs,hs'⟩ := sign_factor hF i.2
  obtain ⟨t,ht,ht'⟩ := sign_factor hF j.2
  let p := Blocks.scale s (pt i.1)
  let r := Blocks.scale t (pt j.1)
  have hd : Four.det p r ≠ 0 := by
    have eq : Four.det p r = s*t*Four.det (pt i.1) (pt j.1) := by
      simp only [Four.det,p,r,Blocks.scale]
      ring
    rw [eq]
    exact mul_ne_zero (mul_ne_zero hs ht) (different hne)
  choose u hu hv using representative hF
  have hn (x : V) : transform p r (u x) ≠ (0,0) := by
    have eq : transform p r (0,0) = (0,0) := by simp [transform,Four.atPoint]
    rw [← eq]
    exact (transform_inj hd).ne (hu x)
  choose m hm using fun x => signed_label (hn x)
  have hinj : Function.Injective m := by
    intro x y he
    obtain ⟨b,hb,hb',heq⟩ := (square_scaling (hn x) (hn y)).mp
      (fun z => (hm x z).symm.trans (by rw [he,hm]))
    have htt : transform p r (Blocks.scale b (u y)) = Blocks.scale b (transform p r (u y)) := by
      ext <;> simp only [transform,Four.atPoint,Blocks.scale] <;> ring
    have hu' := transform_inj hd (heq.trans htt.symm)
    apply label_ext
    intro z
    rw [hv,hv]
    exact (square_scaling (hu x) (hu y)).mpr ⟨b,hb,hb',hu'⟩ z
  let σ := (Equiv.ofBijective m (Finite.injective_iff_bijective.mp hinj)).symm
  have mapped (x : V) (z : Option F) : Blocks.val z (m x) =
      χ (Four.atPoint (u x) (pullPoint p r (pt z))) := by
    rw [hm,trans_eval]
  have carried (w : V) (z : Option F) (b : F) (hb : b ≠ 0)
      (hh : pullPoint p r (pt w.1) = Blocks.scale b (pt z))
      (l : Bool) (hl : eps l = χ b * eps w.2) :
      (signedBlock w).map σ.toEmbedding = signedBlock (z,l) := by
    ext x
    have hx : σ.symm x = m x := rfl
    rw [reindex_mem, hx]
    have hbt : χ b * χ b = 1 := by
      rcases quadraticChar_dichotomy hb with h|h <;> rw [h] <;> decide
    have hvar : Four.atPoint (u x) (Blocks.scale b (pt z)) = b * Four.atPoint (u x) (pt z) := by
      simp only [Four.atPoint,Blocks.scale]
      ring
    simp only [signedBlock,Blocks.mem,mapped,hh,hvar,map_mul,← hv,hl]
    constructor
    · intro he
      rw [← he,← mul_assoc,hbt,one_mul]
    · intro he
      rw [he,← mul_assoc,hbt,one_mul]
  refine ⟨σ,?_,?_,?_⟩
  · intro w
    obtain ⟨z,b,hb,hh⟩ := project_point hd w.1
    rcases (show Four.Sign (χ b) from quadraticChar_dichotomy hb).mul (eps_sign w.2) with hl|hl
    · exact ⟨(z,true),carried w z b hb hh true hl.symm⟩
    · exact ⟨(z,false),carried w z b hb hh false hl.symm⟩
  · exact carried _ i.1 s hs (by simp [pt,pullPoint,p]) i.2 (by simp [hs',eps])
  · exact carried _ j.1 t ht (by simp [pt,pullPoint,r]) j.2 (by simp [ht',eps])

def stable (σ : V ≃ V) (𝒜 : Finset (Finset V)) :=
  ∀ T ∈ 𝒜, T.map σ.toEmbedding ∈ 𝒜

omit [Field F] [Fintype F] [DecidableEq F] in
theorem transport {σ : V ≃ V} {𝒜 : Finset (Finset V)} (hs : stable σ 𝒜)
    {T : Finset V} (hT : T ∈ 𝒜) : ∃ U ∈ 𝒜, T = U.map σ.toEmbedding := by
  let f : Finset V ↪ Finset V := ⟨Finset.map σ.toEmbedding,map_injective _⟩
  have he : 𝒜.map f = 𝒜 := by
    apply eq_of_subset_of_card_le _ (by rw [card_map])
    intro S hS
    obtain ⟨U,hU,rfl⟩ := mem_map.mp hS
    exact hs U hU
  rw [← he] at hT
  obtain ⟨U,hU,heq⟩ := mem_map.mp hT
  exact ⟨U,hU,heq.symm⟩

omit [Field F] [Fintype F] [DecidableEq F] in
theorem sub_map (σ : V ≃ V) (T U : Finset V) :
    T.map σ.toEmbedding ⊆ U.map σ.toEmbedding ↔ T ⊆ U := by
  constructor
  · intro h x hx
    have hv := h (mem_map.mpr ⟨x,hx,rfl⟩)
    rw [reindex_mem] at hv
    simpa using hv
  · intro h x hx
    exact (reindex_mem _ _ _).mpr (h ((reindex_mem _ _ _).mp hx))

omit [Field F] in
theorem complement (σ : V ≃ V) (T : Finset V) :
    Tᶜ.map σ.toEmbedding = (T.map σ.toEmbedding)ᶜ := by
  ext
  rw [reindex_mem,mem_compl,mem_compl,reindex_mem]

theorem map_directions (hF : ringChar F ≠ 2) (hq : 17 ≤ q) {σ : V ≃ V}
    {i j i' j' : V} (hij : i.1 ≠ j.1)
    (hi : (signedBlock i).map σ.toEmbedding = signedBlock i')
    (hj : (signedBlock j).map σ.toEmbedding = signedBlock j') : i'.1 ≠ j'.1 := by
  have hc := member_card hF ((family _).mpr ⟨i,j,hij,rfl⟩)
  have hh : (signedBlock i' ∩ signedBlock j').card = q/2 := by
    rw [← hi,← hj,← map_inter,card_map]
    exact hc
  intro he
  by_cases hs : i'.2 = j'.2
  · obtain rfl := Prod.ext he hs
    rw [inter_self] at hh
    have hl : (signedBlock i').card = q := block_card _ (eps_sign _)
    omega
  · rw [disjoint_iff_inter_eq_empty.mp (disjoint_blocks he hs),card_empty] at hh
    omega

theorem stable_E (hF : ringChar F ≠ 2) (hq : 17 ≤ q) {σ : V ≃ V} (hs : movesBlocks σ) :
    stable σ (E F) := by
  intro T hT
  obtain ⟨i,j,hij,rfl⟩ := (family _).mp hT
  obtain ⟨i',hi⟩ := hs i
  obtain ⟨j',hj⟩ := hs j
  exact (family _).mpr ⟨i',j',map_directions hF hq hij hi hj,by rw [map_inter,hi,hj]⟩

theorem stable_K (hF : ringChar F ≠ 2) (hq : 17 ≤ q) {σ : V ≃ V} (hs : movesBlocks σ) :
    stable σ (K F) := by
  intro T hT
  obtain ⟨i,j,hij,rfl⟩ := (K_def _).mp hT
  obtain ⟨i',hi⟩ := hs i
  obtain ⟨j',hj⟩ := hs j
  exact (K_def _).mpr ⟨i',j',map_directions hF hq hij hi hj,
    by rw [map_inter,complement,complement,hi,hj]⟩

omit [Field F] [Fintype F] [DecidableEq F] in
theorem filter_card {σ : V ≃ V} {𝒜 : Finset (Finset V)} (hs : stable σ 𝒜)
    (p r : Finset V → Prop) [DecidablePred p] [DecidablePred r]
    (he : ∀ T, p T ↔ r (T.map σ.toEmbedding)) : (𝒜.filter p).card = (𝒜.filter r).card := by
  apply card_bij (fun T _ => T.map σ.toEmbedding)
  · intro T hT
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨hs _ h₁,(he _).mp h₂⟩
  · exact fun _ _ _ _ heq => map_injective _ heq
  · intro U hU
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hU
    obtain ⟨T,hT,rfl⟩ := transport hs h₁
    exact ⟨T,mem_filter.mpr ⟨hT,(he T).mpr h₂⟩,rfl⟩

theorem stable_L (hF : ringChar F ≠ 2) (hq : 17 ≤ q) {σ : V ≃ V} (hs : movesBlocks σ) :
    stable σ (L F) := by
  intro T hT
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hT
  unfold pieces at hi
  obtain ⟨J,hJ,rfl⟩ := mem_image.mp hi
  obtain ⟨hJ,hc⟩ := mem_filter.mp hJ
  obtain ⟨hj,hj'⟩ := mem_powersetCard.mp hJ
  obtain ⟨i',he⟩ := hs i
  have hist (n : ℕ) : histogram (signedBlock i) J n =
      histogram (signedBlock i') (J.map σ.toEmbedding) n := by
    unfold histogram
    apply filter_card (stable_E hF hq hs)
    intro U
    rw [← he,sub_map,← map_inter,card_map]
  refine mem_biUnion.mpr ⟨i',mem_univ _,?_⟩
  unfold pieces
  apply mem_image.mpr
  refine ⟨J.map σ.toEmbedding,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩,?_⟩
  · rw [← he,sub_map]; exact hj
  · rwa [card_map]
  · simpa only [← hist] using hc
  · rw [map_sdiff,he]


section Transport
variable {σ : Label F ≃ Label F} {v w : Label F → State}

def aligned (σ : V ≃ V) (v w : V → State) := ∀ x, w (σ x) = v x

omit [Field F] [Fintype F] [DecidableEq F] in
theorem mapped_hits (h : aligned σ v w) (T : Finset V) :
    hits w (T.map σ.toEmbedding) = hits v T := by
  funext p
  rw [Bool.eq_iff_iff,hits_iff,hits_iff]
  constructor
  · rintro ⟨x,hx,hp⟩
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact ⟨y,hy,by rw [← h]; exact hp⟩
  · rintro ⟨x,hx,hp⟩
    exact ⟨σ x,mem_map.mpr ⟨x,hx,rfl⟩,by rw [h,hp]⟩

omit [Field F] [Fintype F] [DecidableEq F] in
theorem mapped_trace (h : aligned σ v w) (p : State → Bool) (T : Finset V) :
    traceOn w p (T.map σ.toEmbedding) = (traceOn v p T).map σ.toEmbedding := by
  ext x
  have he : w x = v (σ.symm x) := by simpa using h (σ.symm x)
  simp only [traceOn,mem_filter,reindex_mem,he]

omit [Field F] [Fintype F] in
theorem mapped_union (h : aligned σ v w) (p : State → Bool) (T U : Finset V) :
    unionTwo w p (T.map σ.toEmbedding) (U.map σ.toEmbedding) =
      (unionTwo v p T U).map σ.toEmbedding := by
  simp only [unionTwo,mapped_trace h,map_union]

theorem pre_ex (hs : stable σ (E F)) (h : aligned σ v w) {T : Finset V} (ht : T ∈ exList w) :
    ∃ U ∈ exList v, T = U.map σ.toEmbedding := by
  obtain ⟨hm,hx⟩ := mem_filter.mp ht
  obtain ⟨U,hu,rfl⟩ := transport hs hm
  rw [mapped_hits h] at hx
  exact ⟨U,mem_filter.mpr ⟨hu,hx⟩,rfl⟩

theorem move_C1 (hs : stable σ (E F)) (h : aligned σ v w) (hc : C1 v) : C1 w := by
  intro T hT
  obtain ⟨U,hU,rfl⟩ := transport hs hT
  rw [mapped_hits h]
  exact hc _ hU

theorem move_C2 (hs : stable σ (E F)) (hk : stable σ (K F))
    (h : aligned σ v w) (hc : C2 v) : C2 w := by
  refine ⟨?_,?_,?_⟩
  · intro T hT
    obtain ⟨U,hU,rfl⟩ := transport hs hT
    rw [mapped_hits h]
    exact hc.1 _ hU
  · intro T hT
    obtain ⟨U,hU,rfl⟩ := transport hk hT
    rw [mapped_hits h]
    exact hc.2.1 _ hU
  · intro T hT hx U hU
    obtain ⟨A,hA,rfl⟩ := transport hk hT
    obtain ⟨B,hB,rfl⟩ := pre_ex hs h hU
    unfold missingS at hx
    rw [mapped_hits h] at hx
    change (traceOn w P _).Nonempty ∧ (traceOn w Q _).Nonempty
    rw [← map_inter,mapped_trace h,mapped_trace h,map_nonempty,map_nonempty]
    exact hc.2.2 _ hA hx _ hB

theorem move_C3 (hs : stable σ (E F)) (h : aligned σ v w) (hc : C3 v) : C3 w := by
  intro T hT U hU hne
  obtain ⟨A,hA,rfl⟩ := pre_ex hs h hT
  obtain ⟨B,hB,rfl⟩ := pre_ex hs h hU
  rw [mapped_union h,mapped_union h,card_map,card_map]
  exact hc _ hA _ hB (fun he => hne (by rw [he]))

theorem move_C4side (hs : stable σ (E F)) (hl : stable σ (L F))
    (h : aligned σ v w) (p : State → Bool) (hc : C4side v p) : C4side w p := by
  refine ⟨?_,?_,?_,?_⟩
  · intro T hT
    obtain ⟨A,hA,rfl⟩ := pre_ex hs h hT
    rw [mapped_trace h,card_map]
    exact hc.1 _ hA
  · intro T hT U hU hne
    obtain ⟨A,hA,rfl⟩ := pre_ex hs h hT
    obtain ⟨B,hB,rfl⟩ := pre_ex hs h hU
    rw [mapped_trace h,mapped_trace h]
    exact (map_injective _).ne (hc.2.1 _ hA _ hB (fun he => hne (by rw [he])))
  · intro T hT U hU W hW h₁ h₂ h₃
    obtain ⟨A,hA,rfl⟩ := pre_ex hs h hT
    obtain ⟨B,hB,rfl⟩ := pre_ex hs h hU
    obtain ⟨C,hC,rfl⟩ := pre_ex hs h hW
    rw [mapped_union h,mapped_trace h,← map_union,card_map]
    exact hc.2.2.1 _ hA _ hB _ hC (fun he => h₁ (by rw [he]))
      (fun he => h₂ (by rw [he])) (fun he => h₃ (by rw [he]))
  · intro T hT
    obtain ⟨A,hA,rfl⟩ := transport hl hT
    rw [mapped_hits h,mapped_trace h,card_map]
    exact hc.2.2.2 _ hA

theorem move_C4 (hs : stable σ (E F)) (hl : stable σ (L F))
    (h : aligned σ v w) (hc : C4 v) : C4 w := by
  refine ⟨?_,move_C4side hs hl h P hc.2.1,move_C4side hs hl h Q hc.2.2⟩
  intro T hT
  obtain ⟨A,hA,rfl⟩ := transport hl hT
  rw [mapped_hits h]
  exact hc.1 _ hA

omit [Field F] in
theorem mapped_columns {𝒜 : Finset (Finset V)} (hs : stable σ 𝒜)
    (h : aligned σ v w) (J : Finset V) :
    colsA w 𝒜 (J.map σ.toEmbedding) = colsA v 𝒜 J ∧
    colsB w 𝒜 (J.map σ.toEmbedding) = colsB v 𝒜 J := by
  have hu (p : State → Bool) : traceOn w p univ = (traceOn v p univ).map σ.toEmbedding := by
    simpa only [map_univ_equiv] using mapped_trace h p univ
  constructor
  · symm
    apply filter_card hs
    intro T
    rw [hu,← map_union,sub_map]
  · symm
    apply filter_card hs
    intro T
    change (_ ∧ traceOn v (fun s => !s.w) T ⊆ _) ↔
      (_ ∧ traceOn w (fun s => !s.w) (T.map σ.toEmbedding) ⊆ _)
    rw [mapped_hits h,hu,← map_sdiff,mapped_trace h,sub_map]

theorem move_C5 (hs : stable σ (E F)) (hl : stable σ (L F))
    (h : aligned σ v w) (hc : C5 v) : C5 w := by
  intro T hT U hU hne
  obtain ⟨A,hA,rfl⟩ := pre_ex hs h hT
  obtain ⟨B,hB,rfl⟩ := pre_ex hs h hU
  dsimp only
  rw [mapped_union h,card_map,(mapped_columns hs h _).1,(mapped_columns hs h _).2,
    (mapped_columns hl h _).1,(mapped_columns hl h _).2]
  exact hc _ hA _ hB (fun he => hne (by rw [he]))

theorem ec_aligned {i j : V} (hi : (signedBlock (firstBlock F)).map σ.toEmbedding = signedBlock i)
    (hj : (signedBlock (lastBlock F)).map σ.toEmbedding = signedBlock j) (l : Bool) :
    aligned σ (ec (firstBlock F) (lastBlock F) l) (ec i j l) := by
  intro x
  have hi' : σ x ∈ signedBlock i ↔ x ∈ signedBlock (firstBlock F) := by
    rw [← hi,reindex_mem]; simp
  have hj' : σ x ∈ signedBlock j ↔ x ∈ signedBlock (lastBlock F) := by
    rw [← hj,reindex_mem]; simp
  cases l <;> simp [ec,pairState,sideAt,mask,Blocks.center,hi',hj']

end Transport

abbrev base (F : Type) [Field F] [Fintype F] [DecidableEq F] (l : Bool) :=
  ec (firstBlock F) (lastBlock F) l

theorem reduce17 (hF : ringChar F ≠ 2) (ho : q = 17)
    (hk : (K F).card = 612) (hl : (L F).card = 4896)
    (h1 : C1 (base F true)) (h2 : C2 (base F false)) (h4 : C4 (base F false))
    (h5 : C5 (base F false)) : Check17 F := by
  refine ⟨hk,hl,?_⟩
  intro i j hij
  obtain ⟨σ,hs,hi,hj⟩ := normalize_blocks hF hij
  have he := stable_E hF ho.ge hs
  have hv := stable_L hF ho.ge hs
  have ha := ec_aligned hi hj false
  exact ⟨move_C1 he (ec_aligned hi hj true) h1,move_C2 he (stable_K hF ho.ge hs) ha h2,
    move_C4 he hv ha h4,move_C5 he hv ha h5⟩

theorem reduce25 (hF : ringChar F ≠ 2) (ho : q = 25)
    (hk : (K F).card = 1300)
    (h1 : C1 (base F true)) (h2 : C2 (base F false)) (h3 : C3 (base F false)) : Check25 F := by
  refine ⟨hk,?_⟩
  intro i j hij
  obtain ⟨σ,hs,hi,hj⟩ := normalize_blocks hF hij
  have hq : 17 ≤ q := by omega
  have he := stable_E hF hq hs
  have ha := ec_aligned hi hj false
  exact ⟨move_C1 he (ec_aligned hi hj true) h1,move_C2 he (stable_K hF hq hs) ha h2,
    move_C3 he ha h3⟩


/-! Family cardinalities. An intersection cannot lie in a third block:
away from three exceptional pairs, a two-out-of-three implication for
both signs forces the three membership bits to agree. -/

theorem pair_size (hF : ringChar F ≠ 2) {i j : V} (hij : i.1 ≠ j.1) (l : Bool) :
    (Blocks.center i l ∩ Blocks.center j l).card = if l then q/2+2 else q/2 := by
  cases l
  · exact common_card hF hij (eps_sign _) (eps_sign _)
  · exact K_card hF ((K_def _).mpr ⟨i,j,hij,rfl⟩)

theorem same_pair_size {i j : V} (hij : i.1 = j.1) (hne : i ≠ j) (l : Bool) :
    (Blocks.center i l ∩ Blocks.center j l).card ≤ 2 := by
  have hd := disjoint_blocks hij (fun h => hne (Prod.ext hij h))
  cases l
  · change (signedBlock i ∩ signedBlock j).card ≤ 2
    rw [disjoint_iff_inter_eq_empty.mp hd,card_empty]
    decide
  · have he : Blocks.center i true ∩ Blocks.center j true = (signedBlock i ∪ signedBlock j)ᶜ := by
      ext
      simp [Blocks.center]
    have hc : ∀ r : V, (signedBlock r).card = q := fun r => block_card _ (eps_sign _)
    rw [he,card_compl,label_card,card_union_of_disjoint hd,hc,hc]
    omega

abbrev together (x y z : Bool) : Prop :=
  (x → y → z) ∧ (x → z → y) ∧ (y → z → x)

omit [Field F] [DecidableEq F] in
theorem close_three (σ : V ≃ V) (X Y Z : Mask V)
    (hx : Costs.exceptions σ X ≤ 2) (hy : Costs.exceptions σ Y ≤ 2)
    (hz : Costs.exceptions σ Z ≤ 2) (ht : ∀ x, together (X x) (Y x) (Z x)) :
    dist X Y ≤ 6 := by
  have point : ∀ x y z p r s : Bool, together x y z → together p r s →
      (x != y).toNat ≤ (x == p).toNat + (y == r).toNat + (z == s).toNat := by decide
  have hh := sum_le_sum (s := univ) fun i _ =>
    point _ _ _ _ _ _ (ht i) (ht (σ i))
  simp only [sum_add_distrib] at hh
  simp only [Costs.exceptions,dist,countLabels] at *
  omega

theorem unique_pair (hF : ringChar F ≠ 2) (hq : 17 ≤ q) {i j : V} (hij : i.1 ≠ j.1)
    (l : Bool) (r : V) (hr : Blocks.center i l ∩ Blocks.center j l ⊆ Blocks.center r l) :
    r = i ∨ r = j := by
  by_contra! he
  have hpair := pair_size hF hij l
  have hn : 2 < (Blocks.center i l ∩ Blocks.center j l).card := by
    split_ifs at hpair <;> omega
  have h₁ : Blocks.center i l ∩ Blocks.center j l ⊆ Blocks.center i l ∩ Blocks.center r l :=
    subset_inter inter_subset_left hr
  have h₂ : Blocks.center i l ∩ Blocks.center j l ⊆ Blocks.center j l ∩ Blocks.center r l :=
    subset_inter inter_subset_right hr
  have hir : i.1 ≠ r.1 := fun h =>
    hn.not_ge ((card_le_card h₁).trans (same_pair_size h he.1.symm l))
  have hjr : j.1 ≠ r.1 := fun h =>
    hn.not_ge ((card_le_card h₂).trans (same_pair_size h he.2.symm l))
  have he₁ := eq_of_subset_of_card_le h₁ ((pair_size hF hir l).trans hpair.symm).le
  have he₂ := eq_of_subset_of_card_le h₂ ((pair_size hF hjr l).trans hpair.symm).le
  have ht : ∀ x, together (sideAt i l x) (sideAt j l x) (sideAt r l x) := by
    intro x
    simp only [sideAt,mask,together,decide_eq_true_eq]
    refine ⟨fun hi hj => hr (mem_inter.mpr ⟨hi,hj⟩),?_,?_⟩
    · intro hi hr'
      have hh := mem_inter.mpr ⟨hi,hr'⟩
      rw [← he₁] at hh
      exact (mem_inter.mp hh).2
    · intro hj hr'
      have hh := mem_inter.mpr ⟨hj,hr'⟩
      rw [← he₂] at hh
      exact (mem_inter.mp hh).1
  have hexc (s : V) := exc_bound (sideAt s l) ((mem_center _).mpr ⟨s,l,rfl⟩)
  have hh := close_three _ _ _ _ (hexc i) (hexc j) (hexc r) ht
  rw [distinct_dist hF hij] at hh
  omega

def dom (F : Type) [Fintype F] [DecidableEq F] :=
  univ.filter (fun t : Label F × Label F => t.1.1 ≠ t.2.1)

omit [Field F] in
theorem dom_card : (dom F).card = 2*(q+1)*(2*q) := by
  have hf (i : V) : ((dom F).filter (fun t => t.1 = i)).card = 2*q := by
    have hh : ((dom F).filter (fun t => t.1 = i)).card = ((pair i.1)ᶜ).card := by
      apply card_bij (fun t _ => t.2)
      · intro t ht
        simp only [mem_filter,dom,mem_univ,true_and] at ht
        simp [pair,← ht.2,ht.1]
      · intro t ht s hs he
        exact Prod.ext ((mem_filter.mp ht).2.trans (mem_filter.mp hs).2.symm) he
      · intro j hj
        simp [pair] at hj
        exact ⟨(i,j),by simp [dom,hj],rfl⟩
    rw [hh,card_compl,label_card,pair_card]
    omega
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  simp only [hf,sum_const,card_univ,label_card,smul_eq_mul]

def cut (l : Bool) (t : V × V) : Finset V := Blocks.center t.1 l ∩ Blocks.center t.2 l

theorem two_orders (hF : ringChar F ≠ 2) (hq : 17 ≤ q) (l : Bool)
    {T : Finset V} (ht : T ∈ (dom F).image (cut l)) :
    ((dom F).filter fun t => cut l t = T).card = 2 := by
  obtain ⟨⟨i,j⟩,hm,rfl⟩ := mem_image.mp ht
  have hij : i.1 ≠ j.1 := (mem_filter.mp hm).2
  have he : ((dom F).filter fun t => cut l t = cut l (i,j)) = {(i,j),(j,i)} := by
    apply Finset.ext
    rintro ⟨r,s⟩
    rw [mem_filter,dom,mem_filter,mem_insert,mem_singleton]
    simp only [mem_univ,true_and,cut,Prod.mk.injEq]
    constructor
    · rintro ⟨hne,h⟩
      have hr := unique_pair hF hq hij l r (by rw [← h];exact inter_subset_left)
      have hs := unique_pair hF hq hij l s (by rw [← h];exact inter_subset_right)
      rcases hr with rfl|rfl <;> rcases hs with rfl|rfl <;> simp_all
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨hij,rfl⟩
      · exact ⟨hij.symm,inter_comm _ _⟩
  have hne : (i,j) ≠ (j,i) := fun h => hij (congrArg (fun p : V × V => p.1.1) h)
  rw [he,card_pair hne]

theorem family_card (hF : ringChar F ≠ 2) (hq : 17 ≤ q) (l : Bool) :
    ((dom F).image (cut l)).card = 2*((q+1)*q) := by
  have hc := card_eq_sum_card_fiberwise (f := cut l) (s := dom F) (t := (dom F).image (cut l))
    (fun _ h => mem_image_of_mem (cut l) h)
  rw [dom_card,sum_congr rfl (fun _ h => two_orders hF hq l h),sum_const,nsmul_eq_mul] at hc
  rw [show 2*(q+1)*(2*q) = 4*((q+1)*q) by ring] at hc
  change 4*((q+1)*q) = ((dom F).image (cut l)).card * 2 at hc
  omega

theorem size_EK (hF : ringChar F ≠ 2) (hq : 17 ≤ q) :
    (E F).card = 2*((q+1)*q) ∧ (K F).card = 2*((q+1)*q) :=
  ⟨family_card hF hq false,family_card hF hq true⟩

theorem carry_pieces (hF : ringChar F ≠ 2) (hq : 17 ≤ q) {σ : V ≃ V} (hs : movesBlocks σ)
    {i j : V} (he : (signedBlock i).map σ.toEmbedding = signedBlock j)
    (T : Finset V) (ht : T ∈ pieces i) : T.map σ.toEmbedding ∈ pieces j := by
  unfold pieces at ht
  obtain ⟨J,hJ,rfl⟩ := mem_image.mp ht
  obtain ⟨hJ,hc⟩ := mem_filter.mp hJ
  obtain ⟨hj,hj'⟩ := mem_powersetCard.mp hJ
  have hist (n : ℕ) : histogram (signedBlock i) J n =
      histogram (signedBlock j) (J.map σ.toEmbedding) n := by
    unfold histogram
    apply filter_card (stable_E hF hq hs)
    intro U
    rw [← he,sub_map,← map_inter,card_map]
  unfold pieces
  refine mem_image.mpr ⟨J.map σ.toEmbedding,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩,?_⟩
  · rw [← he,sub_map]; exact hj
  · rwa [card_map]
  · simpa only [← hist] using hc
  · rw [map_sdiff,he]

theorem inverse_moves {σ : V ≃ V} (hs : movesBlocks σ) : movesBlocks σ.symm := by
  let B := (univ : Finset V).image signedBlock
  have hb : stable σ B := by
    intro T ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    obtain ⟨j,hj⟩ := hs i
    exact mem_image.mpr ⟨j,mem_univ _,hj.symm⟩
  intro i
  obtain ⟨U,hu,he⟩ := transport hb (mem_image_of_mem signedBlock (mem_univ i))
  obtain ⟨j,_,rfl⟩ := mem_image.mp hu
  refine ⟨j,?_⟩
  rw [he]
  ext x
  simp only [reindex_mem,Equiv.symm_symm,Equiv.symm_apply_apply]

theorem piece_count (hF : ringChar F ≠ 2) (hq : 17 ≤ q) (i : V) :
    (pieces i).card = (pieces (firstBlock F)).card := by
  obtain ⟨w,hw⟩ := other i.1
  obtain ⟨σ,hs,he,_⟩ := normalize_blocks hF (i := i) (j := (w,true)) hw.symm
  have le {τ : V ≃ V} (ht : movesBlocks τ) {x y : V}
      (hu : (signedBlock x).map τ.toEmbedding = signedBlock y) :
      (pieces x).card ≤ (pieces y).card := by
    apply card_le_card_of_injOn (fun T => T.map τ.toEmbedding)
    · exact fun T hT => carry_pieces hF hq ht hu T hT
    · exact (map_injective _).injOn
  apply le_antisymm _ (le hs he)
  apply le (inverse_moves hs)
  rw [← he]
  ext x
  simp only [reindex_mem,Equiv.symm_symm,Equiv.symm_apply_apply]

theorem size_L (hF : ringChar F ≠ 2) (ho : q = 17) :
    (L F).card = 36*(pieces (firstBlock F)).card := by
  have subp (i : V) (T : Finset V) (hT : T ∈ pieces i) : T ⊆ signedBlock i := by
    unfold pieces at hT
    obtain ⟨J,_,rfl⟩ := mem_image.mp hT
    exact sdiff_subset
  have hd : Set.PairwiseDisjoint (↑(univ : Finset V) : Set V) pieces := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro T ht hu
    have h₁ := L_card (T := T) (mem_biUnion.mpr ⟨i,mem_univ _,ht⟩)
    have h₂ := card_le_card (subset_inter (subp i T ht) (subp j T hu))
    by_cases he : i.1 = j.1
    · rw [disjoint_iff_inter_eq_empty.mp (disjoint_blocks he (fun h => hij (Prod.ext he h))),
        card_empty] at h₂
      omega
    · have h₃ := member_card hF ((family _).mpr ⟨i,j,he,rfl⟩)
      omega
  unfold L
  rw [card_biUnion hd]
  simp only [piece_count hF ho.ge,sum_const,card_univ,label_card,ho,nsmul_eq_mul]
  rfl


/-- The residual computations in Proposition 8.19 need only the two
standard signed blocks, at 0 and infinity. -/
abbrev residual17 (F : Type) [Field F] [Fintype F] [DecidableEq F] :=
  (pieces (firstBlock F)).card = 136 ∧
    C1 (base F true) ∧ C2 (base F false) ∧ C4 (base F false) ∧ C5 (base F false)

abbrev residual25 (F : Type) [Field F] [Fintype F] [DecidableEq F] :=
  C1 (base F true) ∧ C2 (base F false) ∧ C3 (base F false)

theorem check_all17 (hF : ringChar F ≠ 2) (ho : q = 17) (hc : residual17 F) : Check17 F := by
  obtain ⟨hp,h₁,h₂,h₄,h₅⟩ := hc
  apply reduce17 hF ho _ _ h₁ h₂ h₄ h₅
  · rw [(size_EK hF ho.ge).2,ho]
  · rw [size_L hF ho,hp]

theorem check_all25 (hF : ringChar F ≠ 2) (ho : q = 25) (hc : residual25 F) : Check25 F := by
  obtain ⟨h₁,h₂,h₃⟩ := hc
  apply reduce25 hF ho _ h₁ h₂ h₃
  rw [(size_EK hF (by omega)).2,ho]

theorem weighted_atDegree {X : Space} (r : Realization X F) (hF : ringChar F ≠ 2)
    (ho : q = 17 ∨ q = 25) (h17 : q = 17 → residual17 F) (h25 : q = 25 → residual25 F) :
    X.AtDegree (-2*((q:ℚ)+1)) := by
  rcases ho with h|h
  · exact atDegree r (theorem_8_18_17 hF h (check_all17 hF h (h17 h)))
  · exact atDegree r (theorem_8_18_25 hF h (check_all25 hF h (h25 h)))

end Odd
#print axioms Odd.theorem_8_16
#print axioms Odd.uniform_atDegree
#print axioms Odd.theorem_8_18_17
#print axioms Odd.theorem_8_18_25
#print axioms Odd.weighted_atDegree
end FP.Uniform
