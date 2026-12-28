import compiled.ThreeInputs

namespace FP.Three.Fast

/-- The only compiler-assisted evaluation in this optional proof. -/
theorem passed : full maps data = true := by native_decide

end FP.Three.Fast
