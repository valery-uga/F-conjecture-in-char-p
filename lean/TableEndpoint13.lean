import TableEndpoint

/-! Exact heights at the endpoint pairs for q=13, via the certified permutation rows. -/
namespace FP.Table.Endpoint.Q13
open Uniform Uniform.Odd Ties Blocks FP.Table.Count Moves Lookup Final FP.Table.Prime Digits
open FP.Table.Count.P13
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

private theorem sufficient : 7 ≤ Fintype.card (ZMod 13) := by rw [order13]; decide
local notation "E" => Odd.metric odd13 sufficient
local notation "T" => table13 (bits 13)
local notation "H" => Metric.h E T
local notation "S" => system (ZMod 13)

private theorem symm : (S).Symmetry E T :=
  Moves.symmetry odd13 sufficient
    (invariant (bits 13) Gen 18 coeff13 (by decide) lo13 hi13)

private theorem row1286 : H (Data.rep d ⟨1286,by decide⟩) = 108 := by
  rw [Metric.h]
  have hn : Bounds (Data.rep (p:=13) d ⟨1286,by decide⟩) 6 := by decide +kernel
  rw [ordinary odd13 (by decide +kernel) sufficient _ _ hn]
  change 18 * 6 - coeff13 (rank (bits 13) Gen (Data.rep d ⟨1286,by decide⟩)) = _
  rw [at_rank verify (by decide) (by decide +kernel) mass]
  decide +kernel

private theorem row3275 : H (Data.rep d ⟨3275,by decide⟩) = 125 := by
  rw [Metric.h]
  have hn : Bounds (Data.rep (p:=13) d ⟨3275,by decide⟩) 7 := by decide +kernel
  rw [ordinary odd13 (by decide +kernel) sufficient _ _ hn]
  change 18 * 7 - coeff13 (rank (bits 13) Gen (Data.rep d ⟨3275,by decide⟩)) = _
  rw [at_rank verify (by decide) (by decide +kernel) mass]
  decide +kernel

private theorem row5499 : H (Data.rep d ⟨5499,by decide⟩) = 142 := by
  rw [Metric.h]
  have hn : Bounds (Data.rep (p:=13) d ⟨5499,by decide⟩) 8 := by decide +kernel
  rw [ordinary odd13 (by decide +kernel) sufficient _ _ hn]
  change 18 * 8 - coeff13 (rank (bits 13) Gen (Data.rep d ⟨5499,by decide⟩)) = _
  rw [at_rank verify (by decide) (by decide +kernel) mass]
  decide +kernel

private theorem row11681 : H (Data.rep d ⟨11681,by decide⟩) = 250 := by
  rw [Metric.h]
  have hn : Bounds (Data.rep (p:=13) d ⟨11681,by decide⟩) 14 := by decide +kernel
  rw [ordinary odd13 (by decide +kernel) sufficient _ _ hn]
  change 18 * 14 - coeff13 (rank (bits 13) Gen (Data.rep d ⟨11681,by decide⟩)) = _
  rw [at_rank verify (by decide) (by decide +kernel) mass]
  decide +kernel

private theorem row31726 : H (Data.rep d ⟨31726,by decide⟩) = 125 := by
  rw [Metric.h]
  have he : Data.rep d ⟨31726,by decide⟩ = positive 13 := by
    apply (bits 13).unique
    rw [Data.rep_code verify]
    have h := blockCode (p:=13)
    have ht : d.value 31726 = 22369621 := target
    change d.value 31726 = _
    rw [ht]
    norm_num at h
    omega
  rw [he,Metric.center _ _ ((mem_center _).mpr ⟨(none,true),false,rfl⟩)]
  change 18 * ((Fintype.card (ZMod 13) / 2+1 : ℕ):ℤ) - coeff13 (rank (bits 13) Gen (positive 13)) = _
  rw [order13,P13.blockRank]
  decide +kernel

theorem endpoints : ∀ i j l, Loop.Global.Endpoints H ((S).N i) ((S).P j l) := by
  apply explicit odd13 (by decide +kernel)
  intro i j l
  cases i <;> cases j <;> cases l
  · refine packed
      (transfer verify symm row11681 _ ⟨2094,by decide⟩ false (by decide +kernel))
      (transfer verify symm row3275 _ ⟨1453,by decide⟩ false (by decide +kernel))
      (transfer verify symm row3275 _ ⟨4283,by decide⟩ false (by decide +kernel))
      (transfer verify symm row5499 _ ⟨1883,by decide⟩ true (by decide +kernel))
      (transfer verify symm row1286 _ ⟨477,by decide⟩ false (by decide +kernel))
      (transfer verify symm row31726 _ ⟨0,by decide⟩ false (by decide +kernel))
      (transfer verify symm row31726 _ ⟨489,by decide⟩ false (by decide +kernel))
      (by decide)
  · refine packed
      (transfer verify symm row11681 _ ⟨2094,by decide⟩ true (by decide +kernel))
      (transfer verify symm row1286 _ ⟨477,by decide⟩ false (by decide +kernel))
      (transfer verify symm row5499 _ ⟨1883,by decide⟩ false (by decide +kernel))
      (transfer verify symm row3275 _ ⟨4283,by decide⟩ true (by decide +kernel))
      (transfer verify symm row3275 _ ⟨1453,by decide⟩ false (by decide +kernel))
      (transfer verify symm row31726 _ ⟨0,by decide⟩ false (by decide +kernel))
      (transfer verify symm row31726 _ ⟨489,by decide⟩ true (by decide +kernel))
      (by decide)
  · refine packed
      (transfer verify symm row11681 _ ⟨1883,by decide⟩ false (by decide +kernel))
      (transfer verify symm row3275 _ ⟨1252,by decide⟩ false (by decide +kernel))
      (transfer verify symm row3275 _ ⟨4059,by decide⟩ false (by decide +kernel))
      (transfer verify symm row5499 _ ⟨2094,by decide⟩ true (by decide +kernel))
      (transfer verify symm row1286 _ ⟨377,by decide⟩ false (by decide +kernel))
      (transfer verify symm row31726 _ ⟨0,by decide⟩ false (by decide +kernel))
      (transfer verify symm row31726 _ ⟨327,by decide⟩ false (by decide +kernel))
      (by decide)
  · refine packed
      (transfer verify symm row11681 _ ⟨1883,by decide⟩ true (by decide +kernel))
      (transfer verify symm row1286 _ ⟨377,by decide⟩ false (by decide +kernel))
      (transfer verify symm row5499 _ ⟨2094,by decide⟩ false (by decide +kernel))
      (transfer verify symm row3275 _ ⟨4059,by decide⟩ true (by decide +kernel))
      (transfer verify symm row3275 _ ⟨1252,by decide⟩ false (by decide +kernel))
      (transfer verify symm row31726 _ ⟨0,by decide⟩ false (by decide +kernel))
      (transfer verify symm row31726 _ ⟨327,by decide⟩ true (by decide +kernel))
      (by decide)
  · refine packed
      (transfer verify symm row11681 _ ⟨2033,by decide⟩ true (by decide +kernel))
      (transfer verify symm row5499 _ ⟨1932,by decide⟩ false (by decide +kernel))
      (transfer verify symm row1286 _ ⟨539,by decide⟩ false (by decide +kernel))
      (transfer verify symm row3275 _ ⟨1414,by decide⟩ true (by decide +kernel))
      (transfer verify symm row3275 _ ⟨4221,by decide⟩ false (by decide +kernel))
      (transfer verify symm row31726 _ ⟨6,by decide⟩ true (by decide +kernel))
      (transfer verify symm row31726 _ ⟨489,by decide⟩ false (by decide +kernel))
      (by decide)
  · refine packed
      (transfer verify symm row11681 _ ⟨2033,by decide⟩ false (by decide +kernel))
      (transfer verify symm row3275 _ ⟨4221,by decide⟩ false (by decide +kernel))
      (transfer verify symm row3275 _ ⟨1414,by decide⟩ false (by decide +kernel))
      (transfer verify symm row1286 _ ⟨539,by decide⟩ true (by decide +kernel))
      (transfer verify symm row5499 _ ⟨1932,by decide⟩ false (by decide +kernel))
      (transfer verify symm row31726 _ ⟨6,by decide⟩ true (by decide +kernel))
      (transfer verify symm row31726 _ ⟨489,by decide⟩ true (by decide +kernel))
      (by decide)
  · refine packed
      (transfer verify symm row11681 _ ⟨1932,by decide⟩ true (by decide +kernel))
      (transfer verify symm row5499 _ ⟨2033,by decide⟩ false (by decide +kernel))
      (transfer verify symm row1286 _ ⟨315,by decide⟩ false (by decide +kernel))
      (transfer verify symm row3275 _ ⟨1303,by decide⟩ true (by decide +kernel))
      (transfer verify symm row3275 _ ⟨4121,by decide⟩ false (by decide +kernel))
      (transfer verify symm row31726 _ ⟨6,by decide⟩ true (by decide +kernel))
      (transfer verify symm row31726 _ ⟨327,by decide⟩ false (by decide +kernel))
      (by decide)
  · refine packed
      (transfer verify symm row11681 _ ⟨1932,by decide⟩ false (by decide +kernel))
      (transfer verify symm row3275 _ ⟨4121,by decide⟩ false (by decide +kernel))
      (transfer verify symm row3275 _ ⟨1303,by decide⟩ false (by decide +kernel))
      (transfer verify symm row1286 _ ⟨315,by decide⟩ true (by decide +kernel))
      (transfer verify symm row5499 _ ⟨2033,by decide⟩ false (by decide +kernel))
      (transfer verify symm row31726 _ ⟨6,by decide⟩ true (by decide +kernel))
      (transfer verify symm row31726 _ ⟨327,by decide⟩ true (by decide +kernel))
      (by decide)

theorem separation
    (steps : ∀ X, (Leader (bits 13) Gen X ∨ Leader (bits 13) Gen (opposite X)) →
      Loop.Global.Squares H X) :
    ∀ i j l, Loop.Separated H ((S).N i) ((S).P j l) :=
  corners13 steps endpoints

#print axioms endpoints
#print axioms separation
end FP.Table.Endpoint.Q13
