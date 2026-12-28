import ThreePairReduce

/-! Double cosets and the single-flag filter. Before reading all four
flag heights, consult just the flag whose smaller side has the greatest
cardinality. The other three are still bounded by their envelopes. -/
noncomputable section
namespace FP.Three
open Descent Finset
open scoped symmDiff

def packSide (Y : S) := ∑ i ∈ Y, 2^i.val

def minimalAt (X Y : S) :=
  ∀ f : G, act f X = X → packSide Y ≤ packSide (act f Y)

theorem minimize_right (X Y : S) :
    ∃ f : G, act f X = X ∧ minimalAt X (act f Y) := by
  classical
  let stabilizer := (univ : Finset G).filter fun f => act f X = X
  have hs : stabilizer.Nonempty := ⟨one,mem_filter.mpr ⟨mem_univ _,act_one X⟩⟩
  obtain ⟨f,hf,hmin⟩ := exists_min_image stabilizer (fun g => packSide (act g Y)) hs
  have hx := (mem_filter.mp hf).2
  refine ⟨f,hx,?_⟩
  intro g hg
  obtain ⟨u,hu⟩ := act_mul g f
  rw [← hu]
  exact hmin u (mem_filter.mpr ⟨mem_univ _,by rw [hu,hx,hg]⟩)

def width (A : S) := min A.card (28 - A.card)

def larger (A B : S) := if width A < width B then B else A

def widest (X Y : S) :=
  larger (larger (X ∩ Y) (X \ Y)) (larger (Y \ X) (X ∪ Y))

theorem largest_or (X Y : S) :
    widest X Y = X ∩ Y ∨ widest X Y = X \ Y ∨
    widest X Y = Y \ X ∨ widest X Y = X ∪ Y := by
  unfold widest larger
  split_ifs <;> tauto

def envelopeLimit (X Y : S) :=
  ceiling (X ∩ Y) + ceiling (X \ Y) + ceiling (Y \ X) + ceiling (X ∪ Y)

def oneFlag (T : Lookup) (X Y : S) :=
  envelopeLimit X Y - ceiling (widest X Y) + T.h (widest X Y)

theorem oneFlag_bound (T : Lookup) (X Y : S) :
    loss T.h X Y + T.h X + T.h Y + T.h (X ∆ Y) ≤ oneFlag T X Y := by
  have a := flag_ceiling T (X ∩ Y)
  have b := flag_ceiling T (X \ Y)
  have c := flag_ceiling T (Y \ X)
  have d := flag_ceiling T (X ∪ Y)
  unfold oneFlag envelopeLimit loss
  rcases largest_or X Y with h|h|h|h <;> rw [h] <;> omega

/-- The filters in order of lookup cost. The first group depends only on
the representatives, the cell sizes, and the stabilizer. The second reads
the third pair. The last reads just one of the four flags. -/
def beforeThird (i j : I) (X Y : S) :=
  let k := (X ∩ Y).card
  crossed X Y ∧ priceScreen X Y (price i) (price j) ∧
    137 + target i j k < need i j k

def beforeFlags (i j : I) (X Y : S) (z : ℤ) :=
  137 + z < need i j (X ∩ Y).card ∧ 137 + z < oppositeBound X Y

def afterFirstFlag (T : Lookup) (i j : I) (X Y : S) (z : ℤ) :=
  137 + price i + price j + z < oneFlag T X Y

variable {T : Lookup}

/-- Only the orbit images passing all the filters have to be tested.
The right side is specified as a set so repeated images count just once. -/
structure ReducedPairs (T : Lookup) : Prop where
  tests : ∀ i j, Active T i → Active T j → ordered i j →
    3 * price i < W → price i + 2 * price j < W →
    ∀ Y : S, (∃ g : G, act g (rep j) = Y) →
      let X := rep i
      let z := T.h (X ∆ Y)
      minimalAt X Y → beforeThird i j X Y → beforeFlags i j X Y z →
      afterFirstFlag T i j X Y z → loss T.h X Y ≤ 137

theorem reduced_on_reps (H : SquareTests T) (P : ReducedPairs T)
    {i j : I} (a : Active T i) (b : Active T j) (ord : ordered i j)
    (h₁ : 3 * price i < W) (h₂ : price i + 2 * price j < W) (g : G) :
    loss T.h (rep i) (act g (rep j)) ≤ 137 := by
  obtain ⟨f,hf,hmin⟩ := minimize_right (rep i) (act g (rep j))
  obtain ⟨u,hu⟩ := act_mul f g
  have eq := T.loss_act (rep i) (act g (rep j)) f
  rw [hf,← hu] at eq
  rw [← eq]
  rw [← hu] at hmin
  by_contra! hp
  have hz := price_screen H hp
  have hr := oneFlag_bound T (rep i) (act u (rep j))
  obtain ⟨ha,hb⟩ := remaining T i j u
  have hc := opposite_bound H (rep i) (act u (rep j))
  rw [T.price_rep,T.invariant,T.price_rep] at hz hr
  apply hp.not_ge
  apply P.tests i j a b ord h₁ h₂ _ ⟨u,rfl⟩ hmin
  · refine ⟨crossed_of_ne T (by omega),hz,?_⟩
    omega
  · unfold beforeFlags
    omega
  · unfold afterFirstFlag
    omega

theorem ReducedPairs.toPairs (P : ReducedPairs T) (H : SquareTests T) : Pairs T := by
  constructor
  intro i j a b ord h₁ h₂ g
  dsimp only
  intro _ _
  have h := reduced_on_reps H P a b ord h₁ h₂ g
  unfold loss at h
  rw [T.price_rep,T.invariant,T.price_rep] at h
  omega

/-- No change in the coefficient table, the requested pair error or the
descent proof. Only the domain of finite pair testing changes. -/
theorem reduced_inputs (C : SquareTests table) (P : ReducedPairs table) :
    SquareInputs table.h := square_inputs C (P.toPairs C)

#print axioms reduced_inputs
end FP.Three
