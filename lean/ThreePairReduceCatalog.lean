import ThreePairReduceShapes

/-!
The catalog now has 449 triples (x,y,k), 1,187 possible first rows and
5,830 possible second rows. Within a triple the remaining condition is
that each surviving image occurs in the 7,820-element set.
-/
noncomputable section
namespace FP.Three.PairCheck
open Descent
open scoped symmDiff

structure CatalogCoverage : Prop where
  tests : ∀ x y k, (x,y,k) ∈ shapes →
    ∀ i ∈ first, dim i = x → ∀ j ∈ second, dim j = y →
    ordered i j → price i + 2 * price j < W →
    ∀ g : G, let X := rep i
             let Y := act g (rep j)
             let z := table.h (X ∆ Y)
             (X ∩ Y).card = k → minimalAt X Y →
             beforeThird i j X Y → beforeFlags i j X Y z →
             afterFirstFlag table i j X Y z → (X,Y) ∈ rows

theorem CatalogCoverage.covered (c : CatalogCoverage) : PairCoverage := by
  constructor
  intro i j a b o s t Y g
  dsimp only
  intro m u v w
  have ai := (active_iff _).mpr a
  have bj := (active_iff _).mpr b
  have h := shape_mem ai bj o s t g u v
  obtain ⟨f,rfl⟩ := g
  exact c.tests _ _ _ h i ((mem_first _).mpr ⟨ai,s⟩) rfl j (mem_second ai bj t)
    rfl o t f rfl m u v w

theorem CatalogCoverage.toPairs (c : CatalogCoverage) (sq : SquareTests table) :
    Pairs table := c.covered.toPairs sq

#print axioms first_card
#print axioms second_card
#print axioms shape_count
#print axioms CatalogCoverage.toPairs

end FP.Three.PairCheck

