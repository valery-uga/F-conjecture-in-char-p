import compiled.FiveBucket
import compiled.FiveComplete
import compiled.FivePair
import compiled.FivePairBound
import compiled.FivePairCheck
import compiled.FivePairData
import compiled.FivePairFast
import compiled.FivePairRun
import compiled.FivePairSound
import compiled.FivePop
import compiled.FivePopFast
import compiled.FiveSweep
import compiled.FiveSweepCore
import compiled.FiveSweepEquiv
import compiled.FiveSweepRun
import compiled.FiveSweepSound
import compiled.FiveSweepTables
import compiled.FiveTriple
import compiled.Odd
import compiled.Order11
import compiled.Order13
import compiled.Results
import compiled.Sweep11
import compiled.Sweep13
import compiled.ThreeCheck
import compiled.ThreeDictionary
import compiled.ThreeImages
import compiled.ThreeInputs
import compiled.ThreeNative
import compiled.ThreeRun
import Lean.Util.CollectAxioms

/-! Additional audit of the compiler-assisted modules. Require exactly the
five specified native decisions in the numerical corollary. -/
open Lean
set_option maxHeartbeats 500000000
set_option maxRecDepth 20000
run_cmd do
  let env ← getEnv
  let modules := #[`compiled.FiveBucket, `compiled.FiveComplete, `compiled.FivePair, `compiled.FivePairBound, `compiled.FivePairCheck, `compiled.FivePairData, `compiled.FivePairFast, `compiled.FivePairRun, `compiled.FivePairSound, `compiled.FivePop, `compiled.FivePopFast, `compiled.FiveSweep, `compiled.FiveSweepCore, `compiled.FiveSweepEquiv, `compiled.FiveSweepRun, `compiled.FiveSweepSound, `compiled.FiveSweepTables, `compiled.FiveTriple, `compiled.Odd, `compiled.Order11, `compiled.Order13, `compiled.Results, `compiled.Sweep11, `compiled.Sweep13, `compiled.ThreeCheck, `compiled.ThreeDictionary, `compiled.ThreeImages, `compiled.ThreeInputs, `compiled.ThreeNative, `compiled.ThreeRun]
  let evaluations := #[
    `FP.Three.Fast.passed._native.native_decide.ax_1_1,
    `FP.Five.Sweep.passed._native.native_decide.ax_1_1,
    `FP.Five.Compiled.passed._native.native_decide.ax_1_1,
    `FP.Table.Residual.Crit11.allPairs._native.native_decide.ax_1_1,
    `FP.Table.Residual.Crit13.allPairs13._native.native_decide.ax_1_1]
  let allowed := #[`propext, `Classical.choice, `Quot.sound] ++ evaluations
  let mut count := 0
  for m in modules do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let ns := env.header.moduleData[idx]!.constNames
    if ns.isEmpty then throwError "Empty module {m}"
    for n in ns do
      for ax in ← Lean.collectAxioms n do
        unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
    count := count + ns.size
  let used ← Lean.collectAxioms `FP.Paper.Checked.corollary_1_3
  for x in evaluations do
    unless used.contains x do throwError "Missing decision {x} from the corollary"
  logInfo m!"Checked {count} declarations from {modules.size} modules. Permitted axioms {allowed}."
