import Incidence17
namespace FP.Uniform.Incidence

def distinct : List ℕ → Bool
  | [] => true
  | x::xs => !xs.contains x && distinct xs

def validPiece (r t : ℕ) :=
  t &&& r == t && pop 36 (r ^^^ t) == 4 &&
  good (E17.filter fun e => e &&& r == e) (r ^^^ t)

def validList (r : ℕ) (X : List ℕ) :=
  X.length == 136 && distinct X && X.all (validPiece r)

def catalog := [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27, part28, part29, part30, part31, part32, part33, part34, part35]

set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
theorem checked0 : validList 45522507368 part0 := by decide +kernel
theorem checked1 : validList 23196969364 part1 := by decide +kernel
theorem checked2 : validList 44651076002 part2 := by decide +kernel
theorem checked3 : validList 24068400721 part3 := by decide +kernel
theorem checked4 : validList 41165350538 part4 := by decide +kernel
theorem checked5 : validList 27554126149 part5 := by decide +kernel
theorem checked6 : validList 44402317865 part6 := by decide +kernel
theorem checked7 : validList 24317158678 part7 := by decide +kernel
theorem checked8 : validList 40170317990 part8 := by decide +kernel
theorem checked9 : validList 28549157977 part9 := by decide +kernel
theorem checked10 : validList 40422187673 part10 := by decide +kernel
theorem checked11 : validList 28297285990 part11 := by decide +kernel
theorem checked12 : validList 41429666405 part12 := by decide +kernel
theorem checked13 : validList 27289798042 part13 := by decide +kernel
theorem checked14 : validList 45459581333 part14 := by decide +kernel
theorem checked15 : validList 23259846250 part15 := by decide +kernel
theorem checked16 : validList 44399371862 part16 := by decide +kernel
theorem checked17 : validList 24319908265 part17 := by decide +kernel
theorem checked18 : validList 40158533978 part18 := by decide +kernel
theorem checked19 : validList 28560156325 part19 := by decide +kernel
theorem checked20 : validList 40375051625 part20 := by decide +kernel
theorem checked21 : validList 28341279382 part21 := by decide +kernel
theorem checked22 : validList 41241122213 part22 := by decide +kernel
theorem checked23 : validList 27465771610 part23 := by decide +kernel
theorem checked24 : validList 44705404565 part24 := by decide +kernel
theorem checked25 : validList 23963740522 part25 := by decide +kernel
theorem checked26 : validList 41382664790 part26 := by decide +kernel
theorem checked27 : validList 27135485353 part27 := by decide +kernel
theorem checked28 : validList 45271574873 part28 := by decide +kernel
theorem checked29 : validList 22642595494 part29 := by decide +kernel
theorem checked30 : validList 43647346022 part30 := by decide +kernel
theorem checked31 : validList 21850905241 part31 := by decide +kernel
theorem checked32 : validList 37150430618 part32 := by decide +kernel
theorem checked33 : validList 18684144229 part33 := by decide +kernel
theorem checked34 : validList 11453246122 part34 := by decide +kernel
theorem checked35 : validList 5726623061 part35 := by decide +kernel

end FP.Uniform.Incidence
