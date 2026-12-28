import FiveTripleMatrix

/-! Separate batches bound the kernel's reduction cache. -/
namespace FP.Five.Test.Triple.Matrix
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

private theorem r1_0 : row 24 9 0 := by decide +kernel
private theorem r1_1 : row 24 9 1 := by decide +kernel
private theorem r1_2 : row 24 9 2 := by decide +kernel
private theorem r1_3 : row 24 9 3 := by decide +kernel
private theorem r1_4 : row 24 9 4 := by decide +kernel
private theorem r1_5 : row 24 9 5 := by decide +kernel
private theorem r1_6 : row 24 9 6 := by decide +kernel
private theorem r1_7 : row 24 9 7 := by decide +kernel
private theorem r1_8 : row 24 9 8 := by decide +kernel
private theorem r1_9 : row 24 9 9 := by decide +kernel
private theorem r1_10 : row 24 9 10 := by decide +kernel
private theorem r1_11 : row 24 9 11 := by decide +kernel
private theorem r1_12 : row 24 9 12 := by decide +kernel
private theorem r1_13 : row 24 9 13 := by decide +kernel
private theorem r1_14 : row 24 9 14 := by decide +kernel
private theorem r1_15 : row 24 9 15 := by decide +kernel
private theorem r1_16 : row 24 9 16 := by decide +kernel
private theorem r1_17 : row 24 9 17 := by decide +kernel
private theorem r1_18 : row 24 9 18 := by decide +kernel
private theorem r1_19 : row 24 9 19 := by decide +kernel
private theorem r1_20 : row 24 9 20 := by decide +kernel
private theorem r1_21 : row 24 9 21 := by decide +kernel
private theorem r1_22 : row 24 9 22 := by decide +kernel
private theorem r1_23 : row 24 9 23 := by decide +kernel
private theorem r1_24 : row 24 9 24 := by decide +kernel
private theorem r1_25 : row 24 9 25 := by decide +kernel
private theorem r1_26 : row 24 9 26 := by decide +kernel
private theorem r1_27 : row 24 9 27 := by decide +kernel
private theorem r1_28 : row 24 9 28 := by decide +kernel
private theorem r1_29 : row 24 9 29 := by decide +kernel
private theorem r1_30 : row 24 9 30 := by decide +kernel
private theorem r1_31 : row 24 9 31 := by decide +kernel
private theorem r1_32 : row 24 9 32 := by decide +kernel

theorem rows1 : ∀ i : Fin 33, row 24 9 i.val := by
  intro i
  fin_cases i
  · exact r1_0
  · exact r1_1
  · exact r1_2
  · exact r1_3
  · exact r1_4
  · exact r1_5
  · exact r1_6
  · exact r1_7
  · exact r1_8
  · exact r1_9
  · exact r1_10
  · exact r1_11
  · exact r1_12
  · exact r1_13
  · exact r1_14
  · exact r1_15
  · exact r1_16
  · exact r1_17
  · exact r1_18
  · exact r1_19
  · exact r1_20
  · exact r1_21
  · exact r1_22
  · exact r1_23
  · exact r1_24
  · exact r1_25
  · exact r1_26
  · exact r1_27
  · exact r1_28
  · exact r1_29
  · exact r1_30
  · exact r1_31
  · exact r1_32

private theorem r2_0 : row 33 2 0 := by decide +kernel
private theorem r2_1 : row 33 2 1 := by decide +kernel
private theorem r2_2 : row 33 2 2 := by decide +kernel
private theorem r2_3 : row 33 2 3 := by decide +kernel
private theorem r2_4 : row 33 2 4 := by decide +kernel
private theorem r2_5 : row 33 2 5 := by decide +kernel
private theorem r2_6 : row 33 2 6 := by decide +kernel
private theorem r2_7 : row 33 2 7 := by decide +kernel
private theorem r2_8 : row 33 2 8 := by decide +kernel
private theorem r2_9 : row 33 2 9 := by decide +kernel
private theorem r2_10 : row 33 2 10 := by decide +kernel
private theorem r2_11 : row 33 2 11 := by decide +kernel
private theorem r2_12 : row 33 2 12 := by decide +kernel
private theorem r2_13 : row 33 2 13 := by decide +kernel
private theorem r2_14 : row 33 2 14 := by decide +kernel
private theorem r2_15 : row 33 2 15 := by decide +kernel
private theorem r2_16 : row 33 2 16 := by decide +kernel
private theorem r2_17 : row 33 2 17 := by decide +kernel
private theorem r2_18 : row 33 2 18 := by decide +kernel
private theorem r2_19 : row 33 2 19 := by decide +kernel
private theorem r2_20 : row 33 2 20 := by decide +kernel
private theorem r2_21 : row 33 2 21 := by decide +kernel
private theorem r2_22 : row 33 2 22 := by decide +kernel
private theorem r2_23 : row 33 2 23 := by decide +kernel
private theorem r2_24 : row 33 2 24 := by decide +kernel
private theorem r2_25 : row 33 2 25 := by decide +kernel
private theorem r2_26 : row 33 2 26 := by decide +kernel
private theorem r2_27 : row 33 2 27 := by decide +kernel
private theorem r2_28 : row 33 2 28 := by decide +kernel
private theorem r2_29 : row 33 2 29 := by decide +kernel
private theorem r2_30 : row 33 2 30 := by decide +kernel
private theorem r2_31 : row 33 2 31 := by decide +kernel
private theorem r2_32 : row 33 2 32 := by decide +kernel
private theorem r2_33 : row 33 2 33 := by decide +kernel
private theorem r2_34 : row 33 2 34 := by decide +kernel

theorem rows2 : ∀ i : Fin 35, row 33 2 i.val := by
  intro i
  fin_cases i
  · exact r2_0
  · exact r2_1
  · exact r2_2
  · exact r2_3
  · exact r2_4
  · exact r2_5
  · exact r2_6
  · exact r2_7
  · exact r2_8
  · exact r2_9
  · exact r2_10
  · exact r2_11
  · exact r2_12
  · exact r2_13
  · exact r2_14
  · exact r2_15
  · exact r2_16
  · exact r2_17
  · exact r2_18
  · exact r2_19
  · exact r2_20
  · exact r2_21
  · exact r2_22
  · exact r2_23
  · exact r2_24
  · exact r2_25
  · exact r2_26
  · exact r2_27
  · exact r2_28
  · exact r2_29
  · exact r2_30
  · exact r2_31
  · exact r2_32
  · exact r2_33
  · exact r2_34

private theorem r3_0 : row 35 8 0 := by decide +kernel
private theorem r3_1 : row 35 8 1 := by decide +kernel
private theorem r3_2 : row 35 8 2 := by decide +kernel
private theorem r3_3 : row 35 8 3 := by decide +kernel
private theorem r3_4 : row 35 8 4 := by decide +kernel
private theorem r3_5 : row 35 8 5 := by decide +kernel
private theorem r3_6 : row 35 8 6 := by decide +kernel
private theorem r3_7 : row 35 8 7 := by decide +kernel
private theorem r3_8 : row 35 8 8 := by decide +kernel
private theorem r3_9 : row 35 8 9 := by decide +kernel
private theorem r3_10 : row 35 8 10 := by decide +kernel
private theorem r3_11 : row 35 8 11 := by decide +kernel
private theorem r3_12 : row 35 8 12 := by decide +kernel
private theorem r3_13 : row 35 8 13 := by decide +kernel
private theorem r3_14 : row 35 8 14 := by decide +kernel
private theorem r3_15 : row 35 8 15 := by decide +kernel
private theorem r3_16 : row 35 8 16 := by decide +kernel
private theorem r3_17 : row 35 8 17 := by decide +kernel
private theorem r3_18 : row 35 8 18 := by decide +kernel
private theorem r3_19 : row 35 8 19 := by decide +kernel
private theorem r3_20 : row 35 8 20 := by decide +kernel
private theorem r3_21 : row 35 8 21 := by decide +kernel
private theorem r3_22 : row 35 8 22 := by decide +kernel
private theorem r3_23 : row 35 8 23 := by decide +kernel
private theorem r3_24 : row 35 8 24 := by decide +kernel
private theorem r3_25 : row 35 8 25 := by decide +kernel
private theorem r3_26 : row 35 8 26 := by decide +kernel
private theorem r3_27 : row 35 8 27 := by decide +kernel
private theorem r3_28 : row 35 8 28 := by decide +kernel
private theorem r3_29 : row 35 8 29 := by decide +kernel
private theorem r3_30 : row 35 8 30 := by decide +kernel
private theorem r3_31 : row 35 8 31 := by decide +kernel
private theorem r3_32 : row 35 8 32 := by decide +kernel
private theorem r3_33 : row 35 8 33 := by decide +kernel
private theorem r3_34 : row 35 8 34 := by decide +kernel
private theorem r3_35 : row 35 8 35 := by decide +kernel
private theorem r3_36 : row 35 8 36 := by decide +kernel
private theorem r3_37 : row 35 8 37 := by decide +kernel
private theorem r3_38 : row 35 8 38 := by decide +kernel
private theorem r3_39 : row 35 8 39 := by decide +kernel
private theorem r3_40 : row 35 8 40 := by decide +kernel
private theorem r3_41 : row 35 8 41 := by decide +kernel
private theorem r3_42 : row 35 8 42 := by decide +kernel

theorem rows3 : ∀ i : Fin 43, row 35 8 i.val := by
  intro i
  fin_cases i
  · exact r3_0
  · exact r3_1
  · exact r3_2
  · exact r3_3
  · exact r3_4
  · exact r3_5
  · exact r3_6
  · exact r3_7
  · exact r3_8
  · exact r3_9
  · exact r3_10
  · exact r3_11
  · exact r3_12
  · exact r3_13
  · exact r3_14
  · exact r3_15
  · exact r3_16
  · exact r3_17
  · exact r3_18
  · exact r3_19
  · exact r3_20
  · exact r3_21
  · exact r3_22
  · exact r3_23
  · exact r3_24
  · exact r3_25
  · exact r3_26
  · exact r3_27
  · exact r3_28
  · exact r3_29
  · exact r3_30
  · exact r3_31
  · exact r3_32
  · exact r3_33
  · exact r3_34
  · exact r3_35
  · exact r3_36
  · exact r3_37
  · exact r3_38
  · exact r3_39
  · exact r3_40
  · exact r3_41
  · exact r3_42

end FP.Five.Test.Triple.Matrix
