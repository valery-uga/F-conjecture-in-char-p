import TableEndpoint

/-! Exact heights at the endpoint pairs for q=11, via the certified permutation rows. -/
namespace FP.Table.Endpoint.Q11
open Uniform Uniform.Odd Ties Blocks FP.Table.Count Moves Lookup Final FP.Table.Prime Digits
open FP.Table.Count.P11
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

private theorem sufficient : 7 ≤ Fintype.card (ZMod 11) := by rw [order11]; decide
local notation "E" => Odd.metric odd11 sufficient
local notation "T" => table11 (bits 11)
local notation "H" => Metric.h E T
local notation "S" => system (ZMod 11)

private theorem symm : (S).Symmetry E T :=
  Moves.symmetry odd11 sufficient
    (invariant (bits 11) Gen 36 coeff11 (by decide) lo11 hi11)

private theorem row39 : H (Data.rep d ⟨39,by decide⟩) = 180 := by
  rw [Metric.h]
  have hn : Bounds (Data.rep (p:=11) d ⟨39,by decide⟩) 5 := by decide +kernel
  rw [ordinary odd11 (by decide +kernel) sufficient _ _ hn]
  change 36 * 5 - coeff11 (rank (bits 11) Gen (Data.rep d ⟨39,by decide⟩)) = _
  rw [at_rank verify (by decide) (by decide +kernel) mass]
  decide +kernel

private theorem row259 : H (Data.rep d ⟨259,by decide⟩) = 215 := by
  rw [Metric.h]
  have hn : Bounds (Data.rep (p:=11) d ⟨259,by decide⟩) 6 := by decide +kernel
  rw [ordinary odd11 (by decide +kernel) sufficient _ _ hn]
  change 36 * 6 - coeff11 (rank (bits 11) Gen (Data.rep d ⟨259,by decide⟩)) = _
  rw [at_rank verify (by decide) (by decide +kernel) mass]
  decide +kernel

private theorem row1453 : H (Data.rep d ⟨1453,by decide⟩) = 250 := by
  rw [Metric.h]
  have hn : Bounds (Data.rep (p:=11) d ⟨1453,by decide⟩) 7 := by decide +kernel
  rw [ordinary odd11 (by decide +kernel) sufficient _ _ hn]
  change 36 * 7 - coeff11 (rank (bits 11) Gen (Data.rep d ⟨1453,by decide⟩)) = _
  rw [at_rank verify (by decide) (by decide +kernel) mass]
  decide +kernel

private theorem row2166 : H (Data.rep d ⟨2166,by decide⟩) = 430 := by
  rw [Metric.h]
  have hn : Bounds (Data.rep (p:=11) d ⟨2166,by decide⟩) 12 := by decide +kernel
  rw [ordinary odd11 (by decide +kernel) sufficient _ _ hn]
  change 36 * 12 - coeff11 (rank (bits 11) Gen (Data.rep d ⟨2166,by decide⟩)) = _
  rw [at_rank verify (by decide) (by decide +kernel) mass]
  decide +kernel

private theorem row3365 : H (Data.rep d ⟨3365,by decide⟩) = 215 := by
  rw [Metric.h]
  have he : Data.rep d ⟨3365,by decide⟩ = positive 11 := by
    apply (bits 11).unique
    rw [Data.rep_code verify]
    have h := blockCode (p:=11)
    have ht : d.value 3365 = 1398101 := target
    change d.value 3365 = _
    rw [ht]
    norm_num at h
    omega
  rw [he,Metric.center _ _ ((mem_center _).mpr ⟨(none,true),false,rfl⟩)]
  change 36 * ((Fintype.card (ZMod 11) / 2+1 : ℕ):ℤ) - coeff11 (rank (bits 11) Gen (positive 11)) = _
  rw [order11,P11.blockRank]
  decide +kernel

theorem endpoints : ∀ i j l, Loop.Global.Endpoints H ((S).N i) ((S).P j l) := by
  apply explicit odd11 (by decide +kernel)
  intro i j l
  cases i <;> cases j <;> cases l
  · refine packed
      (transfer verify symm row2166 _ ⟨662,by decide⟩ true (by decide +kernel))
      (transfer verify symm row259 _ ⟨502,by decide⟩ false (by decide +kernel))
      (transfer verify symm row259 _ ⟨1276,by decide⟩ false (by decide +kernel))
      (transfer verify symm row1453 _ ⟨1873,by decide⟩ true (by decide +kernel))
      (transfer verify symm row39 _ ⟨554,by decide⟩ false (by decide +kernel))
      (transfer verify symm row3365 _ ⟨0,by decide⟩ false (by decide +kernel))
      (transfer verify symm row3365 _ ⟨347,by decide⟩ false (by decide +kernel))
      (by decide)
  · refine packed
      (transfer verify symm row2166 _ ⟨662,by decide⟩ false (by decide +kernel))
      (transfer verify symm row39 _ ⟨554,by decide⟩ false (by decide +kernel))
      (transfer verify symm row1453 _ ⟨1873,by decide⟩ false (by decide +kernel))
      (transfer verify symm row259 _ ⟨1276,by decide⟩ true (by decide +kernel))
      (transfer verify symm row259 _ ⟨502,by decide⟩ false (by decide +kernel))
      (transfer verify symm row3365 _ ⟨0,by decide⟩ false (by decide +kernel))
      (transfer verify symm row3365 _ ⟨347,by decide⟩ true (by decide +kernel))
      (by decide)
  · refine packed
      (transfer verify symm row2166 _ ⟨815,by decide⟩ true (by decide +kernel))
      (transfer verify symm row259 _ ⟨554,by decide⟩ false (by decide +kernel))
      (transfer verify symm row259 _ ⟨1102,by decide⟩ false (by decide +kernel))
      (transfer verify symm row1453 _ ⟨1796,by decide⟩ true (by decide +kernel))
      (transfer verify symm row39 _ ⟨502,by decide⟩ false (by decide +kernel))
      (transfer verify symm row3365 _ ⟨0,by decide⟩ false (by decide +kernel))
      (transfer verify symm row3365 _ ⟨232,by decide⟩ false (by decide +kernel))
      (by decide)
  · refine packed
      (transfer verify symm row2166 _ ⟨815,by decide⟩ false (by decide +kernel))
      (transfer verify symm row39 _ ⟨502,by decide⟩ false (by decide +kernel))
      (transfer verify symm row1453 _ ⟨1796,by decide⟩ false (by decide +kernel))
      (transfer verify symm row259 _ ⟨1102,by decide⟩ true (by decide +kernel))
      (transfer verify symm row259 _ ⟨554,by decide⟩ false (by decide +kernel))
      (transfer verify symm row3365 _ ⟨0,by decide⟩ false (by decide +kernel))
      (transfer verify symm row3365 _ ⟨232,by decide⟩ true (by decide +kernel))
      (by decide)
  · refine packed
      (transfer verify symm row2166 _ ⟨700,by decide⟩ false (by decide +kernel))
      (transfer verify symm row1453 _ ⟨1901,by decide⟩ false (by decide +kernel))
      (transfer verify symm row39 _ ⟨617,by decide⟩ false (by decide +kernel))
      (transfer verify symm row259 _ ⟨449,by decide⟩ true (by decide +kernel))
      (transfer verify symm row259 _ ⟨1217,by decide⟩ false (by decide +kernel))
      (transfer verify symm row3365 _ ⟨5,by decide⟩ true (by decide +kernel))
      (transfer verify symm row3365 _ ⟨347,by decide⟩ false (by decide +kernel))
      (by decide)
  · refine packed
      (transfer verify symm row2166 _ ⟨700,by decide⟩ true (by decide +kernel))
      (transfer verify symm row259 _ ⟨1217,by decide⟩ false (by decide +kernel))
      (transfer verify symm row259 _ ⟨449,by decide⟩ false (by decide +kernel))
      (transfer verify symm row39 _ ⟨617,by decide⟩ true (by decide +kernel))
      (transfer verify symm row1453 _ ⟨1901,by decide⟩ false (by decide +kernel))
      (transfer verify symm row3365 _ ⟨5,by decide⟩ true (by decide +kernel))
      (transfer verify symm row3365 _ ⟨347,by decide⟩ true (by decide +kernel))
      (by decide)
  · refine packed
      (transfer verify symm row2166 _ ⟨777,by decide⟩ false (by decide +kernel))
      (transfer verify symm row1453 _ ⟨1768,by decide⟩ false (by decide +kernel))
      (transfer verify symm row39 _ ⟨449,by decide⟩ false (by decide +kernel))
      (transfer verify symm row259 _ ⟨617,by decide⟩ true (by decide +kernel))
      (transfer verify symm row259 _ ⟨1161,by decide⟩ false (by decide +kernel))
      (transfer verify symm row3365 _ ⟨5,by decide⟩ true (by decide +kernel))
      (transfer verify symm row3365 _ ⟨232,by decide⟩ false (by decide +kernel))
      (by decide)
  · refine packed
      (transfer verify symm row2166 _ ⟨777,by decide⟩ true (by decide +kernel))
      (transfer verify symm row259 _ ⟨1161,by decide⟩ false (by decide +kernel))
      (transfer verify symm row259 _ ⟨617,by decide⟩ false (by decide +kernel))
      (transfer verify symm row39 _ ⟨449,by decide⟩ true (by decide +kernel))
      (transfer verify symm row1453 _ ⟨1768,by decide⟩ false (by decide +kernel))
      (transfer verify symm row3365 _ ⟨5,by decide⟩ true (by decide +kernel))
      (transfer verify symm row3365 _ ⟨232,by decide⟩ true (by decide +kernel))
      (by decide)

theorem separation
    (steps : ∀ X, (Leader (bits 11) Gen X ∨ Leader (bits 11) Gen (opposite X)) →
      Loop.Global.Squares H X) :
    ∀ i j l, Loop.Separated H ((S).N i) ((S).P j l) :=
  corners11 steps endpoints

#print axioms endpoints
#print axioms separation
end FP.Table.Endpoint.Q11
