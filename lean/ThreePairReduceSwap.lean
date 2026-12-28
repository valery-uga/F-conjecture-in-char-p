import ThreePairReduceSizes

/-! Transpose the search by replacing Y by Z = X △ Y.
Both routes retain X. Each one uses a price interval that can be tested
on representatives, before any orbit expansion. A cutoff can be chosen
separately for every left representative, right size and overlap. -/
noncomputable section
namespace FP.Three
open Descent Finset
open scoped symmDiff

/-- The direct route includes only second centers below the cutoff.
The transposed route reconstructs the second center from the third side,
and checks its height only after testing the overlap. -/
structure SplitPairs (T : Lookup) (θ : Cut) : Prop where
  direct : ∀ i j, Active T i → Active T j → ordered i j →
    3 * price i < W → price i + 2 * price j < W →
    ∀ k, directRange θ i j k →
    ∀ Y : S, (∃ g : G, act g (rep j) = Y) →
      let X := rep i
      let z := T.h (X ∆ Y)
      (X ∩ Y).card = k → minimalAt X Y →
      beforeThird i j X Y → beforeFlags i j X Y z →
      afterFirstFlag T i j X Y z → loss T.h X Y ≤ 137
  transposed : ∀ i l, Active T i → 3 * price i < W →
    ∀ y k, transposedRange θ i l y k →
    ∀ Z : S, (∃ g : G, act g (rep l) = Z) →
      let X := rep i
      let Y := X ∆ Z
      let j := T.index Y
      Y.card = y → (X ∩ Y).card = k → minimalAt X Y →
      Active T j → ordered i j → price i + 2 * price j < W → θ i y k ≤ price j →
      beforeThird i j X Y → beforeFlags i j X Y (price l) →
      afterFirstFlag T i j X Y (price l) → loss T.h X Y ≤ 137

variable {T : Lookup} {θ : Cut}

theorem SplitPairs.reduce (P : SplitPairs T θ) : ReducedPairs T := by
  constructor
  intro i j ha hb hord hs hw Y hY
  dsimp only
  intro hmin hfirst hthird hflag
  obtain ⟨g,rfl⟩ := hY
  let X := rep i
  let Y := act g (rep j)
  let Z := X ∆ Y
  let k := (X ∩ Y).card
  have hx : 27 ∉ X := exterior_free i
  have hy : 27 ∉ Y := by simp [Y,exterior_free]
  have hz : 27 ∉ Z := finite_diff hx hy
  have cx : X.card = dim i := rfl
  have cy : Y.card = dim j := act_card _ _
  have cz : Z.card = thirdSize (dim i) (dim j) k := by
    rw [show Z = X ∆ Y from rfl,third_size,cx,cy]
  obtain ⟨valid,py,pz,amount⟩ := numeric_bounds (T:=T) hx hy cx cy hfirst hthird
  by_cases low : price j < θ i (dim j) k
  · have hz₀ := (T.finite_envelope Z hz).1
    rw [cz] at hz₀
    have ok : directRange θ i j k :=
      ⟨valid,low,py,lt_of_le_of_lt (add_le_add_right hz₀ _) pz,
        lt_of_le_of_lt (add_le_add_left (add_le_add_left (add_le_add_right hz₀ _) _) _) amount⟩
    exact P.direct i j ha hb hord hs hw k ok Y ⟨g,rfl⟩ rfl hmin hfirst hthird hflag
  · have hlow : θ i (dim j) k ≤ price j := le_of_not_gt low
    have hle : price i ≤ price j := by unfold ordered at hord; omega
    have lower : max (θ i (dim j) k) (max (price i) (lo (dim j))) ≤ price j :=
      max_le hlow (max_le hle (envelope j).1)
    obtain ⟨f,hf⟩ := T.representation Z
    rw [finiteSide_eq hz] at hf
    have hl : dim (T.index Z) = thirdSize (dim i) (dim j) k := by
      unfold dim
      rw [← act_card f,hf,cz]
      rfl
    have ok : transposedRange θ i (T.index Z) (dim j) k := by
      refine ⟨valid,hl,by omega,?_,pz,?_⟩
      · rw [hl]
        exact lt_of_le_of_lt (add_le_add_right lower _) py
      · exact lt_of_le_of_lt (add_le_add_right lower _) amount
    have hh := P.transposed i (T.index Z) ha hs (dim j) k ok Z ⟨f,hf⟩
    have eq : rep i ∆ Z = act g (rep j) := by
      unfold Z X Y
      ext
      simp
    dsimp only at hh
    rw [eq,T.index_act_rep] at hh
    exact hh cy rfl hmin hb hord hw hlow hfirst hthird hflag

theorem SplitPairs.toPairs (P : SplitPairs T θ) (H : SquareTests T) : Pairs T :=
  P.reduce.toPairs H

/-- The left-hand price and dimension tests are common to both routes.
Rows passing these inequalities can be indexed by cardinality and price. -/
def leftCandidate (T : Lookup) (i j : I) :=
  Active T j ∧ ordered i j ∧ price i + 2 * price j < W

open scoped Classical in
def directRows (T : Lookup) (t : ℤ) (i : I) (y k : ℕ) :=
  univ.filter (fun j : I => dim j = y ∧ leftCandidate T i j ∧
    directRange (fun _ _ _ => t) i j k)

open scoped Classical in
def transposedRows (t : ℤ) (i : I) (y k : ℕ) :=
  univ.filter (fun l : I => transposedRange (fun _ _ _ => t) i l y k)

/-- Representative counts, prior to expanding the 2106 group operations.
This count concerns a single fixed overlap. -/
def loadAt (T : Lookup) (i : I) (y k : ℕ) (t : ℤ) :=
  (directRows T t i y k).card + (transposedRows t i y k).card

theorem cut_exists (T : Lookup) (i : I) (y k : ℕ) :
    ∃ t : ℤ, ∀ u : ℤ, loadAt T i y k t ≤ loadAt T i y k u := by
  classical
  let p (n : ℕ) := ∃ t : ℤ, loadAt T i y k t = n
  have hp : ∃ n, p n := ⟨_,0,rfl⟩
  obtain ⟨t,ht⟩ := Nat.find_spec hp
  refine ⟨t,fun u => ?_⟩
  rw [ht]
  exact Nat.find_min' hp ⟨u,rfl⟩

def optimalCut (T : Lookup) : Cut := fun i y k => (cut_exists T i y k).choose

theorem optimalCut_spec (T : Lookup) (i : I) (y k : ℕ) (u : ℤ) :
    loadAt T i y k (optimalCut T i y k) ≤ loadAt T i y k u :=
  (cut_exists T i y k).choose_spec u

#print axioms SplitPairs.toPairs
#print axioms optimalCut_spec
end FP.Three
