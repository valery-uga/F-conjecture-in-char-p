import TableSquaresProof
import TableSquaresCheck11
import TableSquaresWire0
import TableSquaresWire1
import TableSquaresWire2
import TableSquaresWire3
import TableSquaresBar
import TableRepLookup11

/-! All entries of all 24-label elementary squares, using the orbit
representatives to identify the dense table. -/
namespace FP.Table.Squares11
open Uniform Ties Moves FP.Table.Prime FP.Table.Count FP.Table.Count.P11 Final Digits
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

theorem generators : ∀ j < 4, Sq.Generated d planes j := by
  intro j hj
  rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 from by omega with rfl|rfl|rfl|rfl
  · exact ⟨ops0,by decide +kernel,by decide +kernel,gen0⟩
  · exact ⟨ops1,by decide +kernel,by decide +kernel,gen1⟩
  · exact ⟨ops2,by decide +kernel,by decide +kernel,gen2⟩
  · exact ⟨ops3,by decide +kernel,by decide +kernel,gen3⟩

local notation "V" => Blocks.Label (ZMod 11)
private theorem enough : 7 ≤ Fintype.card (ZMod 11) := by rw [order11];decide
noncomputable def height := (Odd.metric odd11 enough).h (table11 (bits 11))

theorem invariant (σ : Perm V) (hw : Word Gen σ) (X : Mask V) :
    height (move σ X) = height X :=
  ((Moves.symmetry odd11 enough
    (Lookup.invariant (bits 11) Gen 36 coeff11 (by decide) lo11 hi11)).motion hw).height X

theorem dense (X : Mask V) : height X = Sq.readHeight planes X := by
  apply Sq.all_values verify planes generators complement (by decide) (by decide +kernel) mass
    height invariant (Metric.h_symm _ _)
  intro i
  rw [RepHeight.lookup11]
  exact RepHeight.repr11_eq i

theorem squares : ∀ X, Loop.Global.Squares height X :=
  Sq.from_dense odd11 invariant planes dense same diff

end FP.Table.Squares11
