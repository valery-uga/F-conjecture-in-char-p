import compiled.FivePairRun
import compiled.FivePairSound

/-! All characteristic-five pair inequalities. The sole evaluation
for this part of the verification is Compiled.passed in FivePairRun. -/
namespace FP.Five.Compiled

theorem pairs : Test.Triple.PairScan := sound book passed

theorem pair_test : cost.PairTest := Test.Triple.pair_test pairs

end FP.Five.Compiled
