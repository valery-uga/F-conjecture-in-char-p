import compiled.FiveSweepEquiv
import compiled.FiveSweepSound
import compiled.FiveSweepRun

/-! Complete the characteristic-five triple side of the criterion.
The numerical evaluator is used only in FiveSweepRun. -/
namespace FP.Five.Compiled
open FP.Five.Test.Triple

theorem triples : Raw.CoverageFrom 43 := Sweep.sound Sweep.tested

theorem reduced_of_pairs (p : PairScan) : FP.Five.Test.Reduced :=
  Book.sufficient p (Raw.covers (Matrix.coverage triples))

end FP.Five.Compiled
