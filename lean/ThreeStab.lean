import ThreeStabRead

namespace FP.Three

set_option maxRecDepth 16384
set_option maxHeartbeats 15000000
def tally : List ℕ := stabilizerBits 0
def afterOne : List ℕ := stabilizerBits 1
def afterTwo : List ℕ := stabilizerBits 2

def piece (m : ℕ) := (List.range 26).flatMap fun a =>
    (List.range 27).map fun b => (a+1,b,m)

def addPart (m : ℕ) (start : List ℕ) :=
  (piece m).foldr (fun t u => addOne (fixedRows t) u) start

theorem last_tally : addPart 2 [] = afterTwo := by decide +kernel
theorem middle_tally : addPart 1 afterTwo = afterOne := by decide +kernel
theorem first_tally : addPart 0 afterOne = tally := by decide +kernel

theorem tally_verified : counts groupList = tally := by
  have e : groupList = piece 0 ++ (piece 1 ++ (piece 2 ++ [])) := by
    unfold groupList
    rw [show List.range 3 = [0,1,2] by decide]
    simp only [List.flatMap_cons, List.flatMap_nil, piece]
  rw [counts, e, List.foldr_append, List.foldr_append, List.foldr_append, List.foldr_nil]
  change addPart 0 (addPart 1 (addPart 2 [])) = tally
  rw [last_tally, middle_tally, first_tally]

def contribution (i : ℕ) := 2106 / bitsAt i tally

end FP.Three
