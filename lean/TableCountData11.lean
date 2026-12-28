import TableCountRead
namespace FP.Table.Count.P11
def planes : List Nat := [tableWitness 11 0, tableWitness 11 1, tableWitness 11 2, tableWitness 11 3, tableWitness 11 4, tableWitness 11 5, tableWitness 11 6, tableWitness 11 7, tableWitness 11 8, tableWitness 11 9, tableWitness 11 10, tableWitness 11 11, tableWitness 11 12, tableWitness 11 13, tableWitness 11 14, tableWitness 11 15, tableWitness 11 16, tableWitness 11 17, tableWitness 11 18, tableWitness 11 19, tableWitness 11 20, tableWitness 11 21, tableWitness 11 22, tableWitness 11 23]
def moves : Nat := tableWitness 11 24
def aux : Nat := tableWitness 11 25
def base : Nat := tableWitness 11 26
def affine : Nat := tableWitness 11 27
def whereAff : Nat := tableWitness 11 28
def step11 : List Nat := []
def step10 : List Nat := [tableWitness 11 29, tableWitness 11 30, tableWitness 11 31, tableWitness 11 32, tableWitness 11 33, tableWitness 11 34, tableWitness 11 35, tableWitness 11 36]
def step9 : List Nat := [tableWitness 11 37, tableWitness 11 38, tableWitness 11 39, tableWitness 11 40, tableWitness 11 41, tableWitness 11 42, tableWitness 11 43, tableWitness 11 44, tableWitness 11 45]
def step8 : List Nat := [tableWitness 11 46, tableWitness 11 47, tableWitness 11 48, tableWitness 11 49, tableWitness 11 50, tableWitness 11 51, tableWitness 11 52, tableWitness 11 53, tableWitness 11 54, tableWitness 11 55]
def step7 : List Nat := [tableWitness 11 56, tableWitness 11 57, tableWitness 11 58, tableWitness 11 59, tableWitness 11 60, tableWitness 11 61, tableWitness 11 62, tableWitness 11 63, tableWitness 11 64, tableWitness 11 65]
def step6 : List Nat := [tableWitness 11 66, tableWitness 11 67, tableWitness 11 68, tableWitness 11 69, tableWitness 11 70, tableWitness 11 71, tableWitness 11 72, tableWitness 11 73, tableWitness 11 74, tableWitness 11 75, tableWitness 11 76]
def step5 : List Nat := [tableWitness 11 77, tableWitness 11 78, tableWitness 11 79, tableWitness 11 80, tableWitness 11 81, tableWitness 11 82, tableWitness 11 83, tableWitness 11 84, tableWitness 11 85, tableWitness 11 86, tableWitness 11 87]
def step4 : List Nat := [tableWitness 11 88, tableWitness 11 89, tableWitness 11 90, tableWitness 11 91, tableWitness 11 92, tableWitness 11 93, tableWitness 11 94, tableWitness 11 95, tableWitness 11 96, tableWitness 11 97, tableWitness 11 98]
def step3 : List Nat := [tableWitness 11 99, tableWitness 11 100, tableWitness 11 101, tableWitness 11 102, tableWitness 11 103, tableWitness 11 104, tableWitness 11 105, tableWitness 11 106, tableWitness 11 107, tableWitness 11 108, tableWitness 11 109]
def step2 : List Nat := [tableWitness 11 110, tableWitness 11 111, tableWitness 11 112, tableWitness 11 113, tableWitness 11 114, tableWitness 11 115, tableWitness 11 116, tableWitness 11 117, tableWitness 11 118, tableWitness 11 119, tableWitness 11 120, tableWitness 11 121]
def step1 : List Nat := [tableWitness 11 122, tableWitness 11 123, tableWitness 11 124, tableWitness 11 125, tableWitness 11 126, tableWitness 11 127, tableWitness 11 128, tableWitness 11 129, tableWitness 11 130, tableWitness 11 131, tableWitness 11 132, tableWitness 11 133]
def step0 : List Nat := [tableWitness 11 134, tableWitness 11 135, tableWitness 11 136, tableWitness 11 137, tableWitness 11 138, tableWitness 11 139, tableWitness 11 140, tableWitness 11 141, tableWitness 11 142, tableWitness 11 143, tableWitness 11 144, tableWitness 11 145]
def sizes : List Nat := [1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 24, 40, 48, 110, 220, 2640]
def d : Data := ⟨24,3412,2640,planes,step0,sizes,moves,aux,base,affine,whereAff⟩
set_option maxRecDepth 8000
set_option maxHeartbeats 60000000
theorem order : d.strict = true := by decide +kernel
theorem part0 : d.confirm 0 240 step1 step0 := by decide +kernel
theorem part1 : d.confirm 240 240 step2 step1 := by decide +kernel
theorem part2 : d.confirm 480 240 step3 step2 := by decide +kernel
theorem part3 : d.confirm 720 240 step4 step3 := by decide +kernel
theorem part4 : d.confirm 960 240 step5 step4 := by decide +kernel
theorem part5 : d.confirm 1200 240 step6 step5 := by decide +kernel
theorem part6 : d.confirm 1440 240 step7 step6 := by decide +kernel
theorem part7 : d.confirm 1680 240 step8 step7 := by decide +kernel
theorem part8 : d.confirm 1920 240 step9 step8 := by decide +kernel
theorem part9 : d.confirm 2160 240 step10 step9 := by decide +kernel
theorem part10 : d.confirm 2400 240 step11 step10 := by decide +kernel
theorem cert : d.confirm 0 d.num [] d.tally :=
  (Data.merge (n := 2400) part0 (Data.merge (n := 2160) part1 (Data.merge (n := 1920) part2 (Data.merge (n := 1680) part3 (Data.merge (n := 1440) part4 (Data.merge (n := 1200) part5 (Data.merge (n := 960) part6 (Data.merge (n := 720) part7 (Data.merge (n := 480) part8 (Data.merge (n := 240) part9 part10))))))))))
end FP.Table.Count.P11
