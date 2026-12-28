import TableSquaresProof
import TableSquaresCheck13
import TableSquaresPairs
import TableSquaresGlue
import TableSquaresPageCheck0
import TableSquaresPageCheck1
import TableSquaresPageCheck2
import TableSquaresPageCheck3
import TableSquaresPageCheck4
import TableRepLookup13

/-! All entries of all 28-label elementary squares, using the orbit
representatives to identify the dense table. -/
namespace FP.Table.Squares13
open Uniform Ties Moves FP.Table.Prime FP.Table.Count FP.Table.Count.P13 Final Digits
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

private theorem len : planes.length = 8 := by decide +kernel
private theorem bounded : planes.all (fun x => (x >>> (2^28)) == 0) := by decide +kernel

theorem complement : planes.map (Sq.bar 28) = planes :=
  Sq.map_bar planes len bounded test4

theorem generators : ∀ j < 4, Sq.Generated d planes j := by
  intro j hj
  rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 from by omega with rfl|rfl|rfl|rfl
  · exact ⟨front0 ++ low0,by decide +kernel,by decide +kernel,
      Sq.map_wire planes len bounded front0 low0 (by decide +kernel) (by decide +kernel)
        (Sq.half_wire planes id mid0 small0 (by decide +kernel) (by decide +kernel) test0)⟩
  · exact ⟨front1 ++ low1,by decide +kernel,by decide +kernel,
      Sq.map_upper_swap planes len bounded low1 (by decide +kernel) (by decide +kernel)
        (Sq.half_wire planes Sq.swapPage mid1 small1 (by decide +kernel) (by decide +kernel) test1)⟩
  · exact ⟨front2 ++ low2,by decide +kernel,by decide +kernel,
      Sq.map_wire planes len bounded front2 low2 (by decide +kernel) (by decide +kernel) test2⟩
  · exact ⟨front3 ++ low3,by decide +kernel,by decide +kernel,
      Sq.map_wire planes len bounded front3 low3 (by decide +kernel) (by decide +kernel) test3⟩

local notation "V" => Blocks.Label (ZMod 13)
private theorem enough : 7 ≤ Fintype.card (ZMod 13) := by rw [order13];decide
noncomputable def height := (Odd.metric odd13 enough).h (table13 (bits 13))

theorem invariant (σ : Perm V) (hw : Word Gen σ) (X : Mask V) :
    height (move σ X) = height X :=
  ((Moves.symmetry odd13 enough
    (Lookup.invariant (bits 13) Gen 18 coeff13 (by decide) lo13 hi13)).motion hw).height X

theorem dense (X : Mask V) : height X = Sq.readHeight planes X := by
  apply Sq.all_values verify planes generators complement (by decide) (by decide +kernel) mass
    height invariant (Metric.h_symm _ _)
  intro i
  rw [RepHeight.lookup13]
  exact RepHeight.repr13_eq i

theorem squares : ∀ X, Loop.Global.Squares height X :=
  Sq.from_lower odd13 invariant planes dense same diff

end FP.Table.Squares13
