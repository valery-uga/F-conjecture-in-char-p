import ThreePairReduceOrbit

/-! Before generating a group image, bound the three prices just from
the dimensions of the three finite pair sides. For x = |X|, y = |Y|
and k = |X ∩ Y|, the third side has size x + y − 2k. -/
noncomputable section
namespace FP.Three
open Descent Finset
open scoped symmDiff

def thirdSize (x y k : ℕ) := x + y - 2*k
def budget (x y k : ℕ) := hi k + hi (x-k) + hi (y-k) + hi (x+y-k)

def region (x y k : ℕ) : ℤ :=
  min (rectangle k (x-k) (y-k) + hi (x-k) + hi (y-k))
    (rectangle (x-k) k (28-(x+y-k)) + hi k + hi (x+y-k))

theorem sdiff_size (X Y : S) : (X \ Y).card = X.card - (X ∩ Y).card := by
  rw [show X \ Y = X \ (X ∩ Y) by ext; simp]
  exact card_sdiff_of_subset inter_subset_left

theorem union_size (X Y : S) :
    (X ∪ Y).card = X.card + Y.card - (X ∩ Y).card := by
  have := card_union_add_card_inter X Y
  omega

theorem third_size (X Y : S) :
    (X ∆ Y).card = thirdSize X.card Y.card (X ∩ Y).card := by
  rw [show X ∆ Y = (X ∪ Y) \ (X ∩ Y) by ext; simp [mem_symmDiff]; tauto]
  rw [card_sdiff_of_subset (inter_subset_left.trans subset_union_left),union_size,thirdSize]
  omega

theorem finite_diff {X Y : S} (hx : 27 ∉ X) (hy : 27 ∉ Y) : 27 ∉ X ∆ Y := by
  simp [mem_symmDiff,hx,hy]

theorem region_eq {X Y : S} (hx : 27 ∉ X) (hy : 27 ∉ Y) :
    oppositeBound X Y = region X.card Y.card (X ∩ Y).card := by
  have hu : 27 ∉ X ∪ Y := by simp [hx,hy]
  unfold oppositeBound diagonal ceiling
  rw [show X ∩ Yᶜ = X \ Y by ext; simp,
      show X \ Yᶜ = X ∩ Y by ext; simp,
      show Yᶜ \ X = (X ∪ Y)ᶜ by ext; simp [and_comm],
      finiteSide_compl,finiteSide_eq hu,finiteSide_eq (X:=X ∩ Y) (by simp [hx]),
      finiteSide_eq (X:=X \ Y) (by simp [hx]),finiteSide_eq (X:=Y \ X) (by simp [hy]),
      card_compl,Fintype.card_fin,sdiff_size,sdiff_size,inter_comm Y X,union_size]
  rfl

theorem region_other {X Y : S} (hx : 27 ∉ X) (hy : 27 ∉ Y) :
    oppositeBound X (X ∆ Y) =
      region X.card (thirdSize X.card Y.card (X ∩ Y).card) (X.card-(X ∩ Y).card) := by
  rw [region_eq hx (finite_diff hx hy),third_size,
    show X ∩ (X ∆ Y) = X \ Y by ext; simp [mem_symmDiff]; tauto,sdiff_size]

abbrev Cut := I → ℕ → ℕ → ℤ

/-- A candidate for either route. Only the dimensions, the first
representative and its price are needed here. -/
def validSizes (i : I) (y k : ℕ) :=
  0 < k ∧ k < dim i ∧ k < y ∧ dim i + y - k ≤ 27 ∧
    137 + price i < region y (thirdSize (dim i) y k) (y-k)

/-- Direct route, where the orbit of Y is generated. -/
def directRange (θ : Cut) (i j : I) (k : ℕ) :=
  let x := dim i
  let y := dim j
  let z := thirdSize x y k
  validSizes i y k ∧ price j < θ i y k ∧
    137 + price j < region x z (x-k) ∧
    137 + lo z < region x y k ∧
    137 + lo z + price i + price j < budget x y k

/-- Transposed route, where the orbit of Z is generated. There is no
center condition on Z. The possible price of Y has three independent
lower bounds, so one can discard most Z-orbits before generating them. -/
def transposedRange (θ : Cut) (i l : I) (y k : ℕ) :=
  let x := dim i
  let z := dim l
  let lower := max (θ i y k) (max (price i) (lo y))
  validSizes i y k ∧ z = thirdSize x y k ∧
    price i + 2 * lower < W ∧ 137 + lower < region x z (x-k) ∧
    137 + price l < region x y k ∧
    137 + price l + price i + lower < budget x y k

theorem numeric_bounds {T : Lookup} {i j : I} {X Y : S}
    (hx : 27 ∉ X) (hy : 27 ∉ Y) (cx : X.card = dim i) (cy : Y.card = dim j)
    (h : beforeThird i j X Y) (hh : beforeFlags i j X Y (T.h (X ∆ Y))) :
    let k := (X ∩ Y).card
    let x := dim i
    let y := dim j
    validSizes i y k ∧ 137 + price j < region x (thirdSize x y k) (x-k) ∧
    137 + T.h (X ∆ Y) < region x y k ∧
    137 + T.h (X ∆ Y) + price i + price j < budget x y k := by
  obtain ⟨⟨ha,hb,hc,_⟩,⟨hi,hj⟩,_⟩ := h
  obtain ⟨he,hz⟩ := hh
  rw [region_other hy hx,inter_comm Y X,thirdSize,Nat.add_comm Y.card X.card,← thirdSize,
    cx,cy] at hi
  rw [region_other hx hy,cx,cy] at hj
  rw [region_eq hx hy,cx,cy] at hz
  have hu := card_lt_univ_of_notMem (show 27 ∉ X ∪ Y by simp [hx,hy])
  rw [union_size,cx,cy,Fintype.card_fin] at hu
  have hp := card_pos.mpr hb
  have hq := card_pos.mpr hc
  rw [sdiff_size,cx] at hp
  rw [sdiff_size,inter_comm Y X,cy] at hq
  refine ⟨⟨card_pos.mpr ha,by omega,by omega,by omega,hi⟩,hj,hz,?_⟩
  change 137 + T.h (X ∆ Y) < budget (dim i) (dim j) (X ∩ Y).card - (price i + price j) at he
  omega

end FP.Three
