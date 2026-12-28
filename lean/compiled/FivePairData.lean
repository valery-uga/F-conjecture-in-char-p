import compiled.FivePairFast
import compiled.FiveSweep
import Lean.Elab.Term

namespace FP.Five.Compiled

def data : Input where
  cells := Sweep.cells
  buckets := Sweep.buckets
  keys := Array.ofFn fun d : Fin 14 =>
    ((List.range 4096).filter (fun m => decide (bits12 m ≤ (d.val:ℤ)))).toArray
  low := Array.ofFn fun b : Band => (lo b).toNat
  p0 := Sweep.p0
  p1 := Sweep.p1
  p2 := Sweep.p2
  p3 := Sweep.p3
  p4 := Sweep.p4
  key := FP.Five.key

open Lean Elab Term

elab "candidateIndices" : term => do
  return mkStrLit (← IO.FS.readFile "compiled/five_hints.txt")

end FP.Five.Compiled
