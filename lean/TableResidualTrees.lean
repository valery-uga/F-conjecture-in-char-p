import TableResidualEdge
import TableResidualHeights
/-! Four spanning trees certifying strict submodularity on every nontrivial split. -/
namespace FP.Table.Residual.Q13
open Uniform Uniform.Odd Ties Blocks FP.Table.Count Moves Lookup Final FP.Table.Prime Digits
open FP.Table.Count.P13 Endpoint
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local notation "V" => Label (ZMod 13)
local notation "E" => Odd.metric odd13 enough
local notation "T" => table13 (bits 13)
local notation "S" => system (ZMod 13)
local notation "H" => Metric.h E T

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000

theorem seed0 (sq : ∀ X, Loop.Global.Squares H X) : Atomic H (point 161761378) (point 71305) := by
  intro B hb eq
  have e128 := edge sq hb eq (point 71168) (some 0,true) (some 3,false) (by decide +kernel)
    (transfer verify sym row31728 _ ⟨496,by decide⟩ false (by decide +kernel))
    (transfer verify sym row31291 _ ⟨700,by decide⟩ true (by decide +kernel))
    (transfer verify sym row31291 _ ⟨2177,by decide⟩ true (by decide +kernel))
    (transfer verify sym row27100 _ ⟨3880,by decide⟩ true (by decide +kernel))
    (by decide)
  have e1024 := edge sq hb eq (point 70272) (some 0,true) (some 5,true) (by decide +kernel)
    (transfer verify sym row31728 _ ⟨482,by decide⟩ false (by decide +kernel))
    (transfer verify sym row31291 _ ⟨1034,by decide⟩ true (by decide +kernel))
    (transfer verify sym row31291 _ ⟨2177,by decide⟩ true (by decide +kernel))
    (transfer verify sym row27100 _ ⟨3880,by decide⟩ true (by decide +kernel))
    (by decide)
  have e8 := edge sq hb eq (point 71296) (some 0,true) (some 1,false) (by decide +kernel)
    (transfer verify sym row31291 _ ⟨2177,by decide⟩ true (by decide +kernel))
    (transfer verify sym row27100 _ ⟨3880,by decide⟩ true (by decide +kernel))
    (transfer verify sym row31285 _ ⟨2177,by decide⟩ true (by decide +kernel))
    (transfer verify sym row26549 _ ⟨2253,by decide⟩ true (by decide +kernel))
    (by decide)
  have e512 := edge sq hb eq (point 1152) (some 0,true) (some 4,false) (by decide +kernel)
    (transfer verify sym row15264 _ ⟨1516,by decide⟩ false (by decide +kernel))
    (transfer verify sym row15276 _ ⟨2899,by decide⟩ false (by decide +kernel))
    (transfer verify sym row29665 _ ⟨3709,by decide⟩ false (by decide +kernel))
    (transfer verify sym row29707 _ ⟨3709,by decide⟩ false (by decide +kernel))
    (by decide)
  have e4096 := edge sq hb eq (point 1152) (some 0,true) (some 6,true) (by decide +kernel)
    (transfer verify sym row15264 _ ⟨1516,by decide⟩ false (by decide +kernel))
    (transfer verify sym row15276 _ ⟨2899,by decide⟩ false (by decide +kernel))
    (transfer verify sym row29665 _ ⟨2105,by decide⟩ false (by decide +kernel))
    (transfer verify sym row29778 _ ⟨2105,by decide⟩ false (by decide +kernel))
    (by decide)
  have e65536 := edge sq hb eq (point 1152) (some 0,true) (some 8,true) (by decide +kernel)
    (transfer verify sym row15264 _ ⟨1516,by decide⟩ false (by decide +kernel))
    (transfer verify sym row15276 _ ⟨2899,by decide⟩ false (by decide +kernel))
    (transfer verify sym row30259 _ ⟨1366,by decide⟩ false (by decide +kernel))
    (transfer verify sym row29128 _ ⟨3405,by decide⟩ true (by decide +kernel))
    (by decide)
  have all : ∀ x : V, point 71305 x →
    x = (some 0,true) ∨ x = (some 3,false) ∨ x = (some 5,true) ∨ x = (some 1,false) ∨ x = (some 4,false) ∨ x = (some 6,true) ∨ x = (some 8,true) := by decide +kernel
  apply constancy hb (B (some 0,true))
  intro x hx
  rcases all x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rfl
  · exact e128.symm
  · exact e1024.symm
  · exact e8.symm
  · exact e512.symm
  · exact e4096.symm
  · exact e65536.symm

theorem seed1 (sq : ∀ X, Loop.Global.Squares H X) : Atomic H (point 106602768) (point 71305) := by
  intro B hb eq
  have e128 := edge sq hb eq (point 0) (some 0,true) (some 3,false) (by decide +kernel)
    (transfer verify sym row18431 _ ⟨1991,by decide⟩ false (by decide +kernel))
    (transfer verify sym row24915 _ ⟨995,by decide⟩ false (by decide +kernel))
    (transfer verify sym row24915 _ ⟨2239,by decide⟩ false (by decide +kernel))
    (transfer verify sym row30320 _ ⟨670,by decide⟩ false (by decide +kernel))
    (by decide)
  have e1024 := edge sq hb eq (point 0) (some 0,true) (some 5,true) (by decide +kernel)
    (transfer verify sym row18431 _ ⟨1991,by decide⟩ false (by decide +kernel))
    (transfer verify sym row24915 _ ⟨995,by decide⟩ false (by decide +kernel))
    (transfer verify sym row24915 _ ⟨1991,by decide⟩ false (by decide +kernel))
    (transfer verify sym row30320 _ ⟨657,by decide⟩ false (by decide +kernel))
    (by decide)
  have e8 := edge sq hb eq (point 70144) (some 0,true) (some 1,false) (by decide +kernel)
    (transfer verify sym row19944 _ ⟨2719,by decide⟩ false (by decide +kernel))
    (transfer verify sym row28001 _ ⟨995,by decide⟩ false (by decide +kernel))
    (transfer verify sym row29386 _ ⟨2575,by decide⟩ true (by decide +kernel))
    (transfer verify sym row29354 _ ⟨1192,by decide⟩ true (by decide +kernel))
    (by decide)
  have e512 := edge sq hb eq (point 69640) (some 0,true) (some 4,false) (by decide +kernel)
    (transfer verify sym row29904 _ ⟨3405,by decide⟩ false (by decide +kernel))
    (transfer verify sym row31372 _ ⟨4171,by decide⟩ true (by decide +kernel))
    (transfer verify sym row29386 _ ⟨2575,by decide⟩ true (by decide +kernel))
    (transfer verify sym row29354 _ ⟨1192,by decide⟩ true (by decide +kernel))
    (by decide)
  have e4096 := edge sq hb eq (point 66056) (some 0,true) (some 6,true) (by decide +kernel)
    (transfer verify sym row29902 _ ⟨3405,by decide⟩ false (by decide +kernel))
    (transfer verify sym row31372 _ ⟨1121,by decide⟩ true (by decide +kernel))
    (transfer verify sym row29386 _ ⟨2575,by decide⟩ true (by decide +kernel))
    (transfer verify sym row29354 _ ⟨1192,by decide⟩ true (by decide +kernel))
    (by decide)
  have e65536 := edge sq hb eq (point 4616) (some 0,true) (some 8,true) (by decide +kernel)
    (transfer verify sym row29068 _ ⟨3405,by decide⟩ false (by decide +kernel))
    (transfer verify sym row31427 _ ⟨1179,by decide⟩ true (by decide +kernel))
    (transfer verify sym row29386 _ ⟨2575,by decide⟩ true (by decide +kernel))
    (transfer verify sym row29354 _ ⟨1192,by decide⟩ true (by decide +kernel))
    (by decide)
  have all : ∀ x : V, point 71305 x →
    x = (some 0,true) ∨ x = (some 3,false) ∨ x = (some 5,true) ∨ x = (some 1,false) ∨ x = (some 4,false) ∨ x = (some 6,true) ∨ x = (some 8,true) := by decide +kernel
  apply constancy hb (B (some 0,true))
  intro x hx
  rcases all x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rfl
  · exact e128.symm
  · exact e1024.symm
  · exact e8.symm
  · exact e512.symm
  · exact e4096.symm
  · exact e65536.symm

theorem seed2 (sq : ∀ X, Loop.Global.Squares H X) : Atomic H (point 90865734) (point 71305) := by
  intro B hb eq
  have e8 := edge sq hb eq (point 71168) (some 0,true) (some 1,false) (by decide +kernel)
    (transfer verify sym row31728 _ ⟨340,by decide⟩ false (by decide +kernel))
    (transfer verify sym row31291 _ ⟨3581,by decide⟩ true (by decide +kernel))
    (transfer verify sym row31291 _ ⟨1929,by decide⟩ true (by decide +kernel))
    (transfer verify sym row27100 _ ⟨1929,by decide⟩ true (by decide +kernel))
    (by decide)
  have e65536 := edge sq hb eq (point 5640) (some 0,true) (some 8,true) (by decide +kernel)
    (transfer verify sym row31728 _ ⟨363,by decide⟩ false (by decide +kernel))
    (transfer verify sym row31291 _ ⟨1993,by decide⟩ true (by decide +kernel))
    (transfer verify sym row31291 _ ⟨1929,by decide⟩ true (by decide +kernel))
    (transfer verify sym row27100 _ ⟨1929,by decide⟩ true (by decide +kernel))
    (by decide)
  have e128 := edge sq hb eq (point 71168) (some 1,false) (some 3,false) (by decide +kernel)
    (transfer verify sym row31728 _ ⟨340,by decide⟩ false (by decide +kernel))
    (transfer verify sym row31291 _ ⟨1929,by decide⟩ true (by decide +kernel))
    (transfer verify sym row31291 _ ⟨1232,by decide⟩ true (by decide +kernel))
    (transfer verify sym row27100 _ ⟨1816,by decide⟩ true (by decide +kernel))
    (by decide)
  have e512 := edge sq hb eq (point 65672) (some 0,true) (some 4,false) (by decide +kernel)
    (transfer verify sym row18493 _ ⟨3518,by decide⟩ false (by decide +kernel))
    (transfer verify sym row14323 _ ⟨1834,by decide⟩ true (by decide +kernel))
    (transfer verify sym row24976 _ ⟨3518,by decide⟩ false (by decide +kernel))
    (transfer verify sym row14315 _ ⟨1834,by decide⟩ true (by decide +kernel))
    (by decide)
  have e1024 := edge sq hb eq (point 0) (some 4,false) (some 5,true) (by decide +kernel)
    (transfer verify sym row18431 _ ⟨3518,by decide⟩ false (by decide +kernel))
    (transfer verify sym row24915 _ ⟨1660,by decide⟩ false (by decide +kernel))
    (transfer verify sym row24915 _ ⟨1081,by decide⟩ false (by decide +kernel))
    (transfer verify sym row30320 _ ⟨757,by decide⟩ false (by decide +kernel))
    (by decide)
  have e4096 := edge sq hb eq (point 0) (some 4,false) (some 6,true) (by decide +kernel)
    (transfer verify sym row18431 _ ⟨3518,by decide⟩ false (by decide +kernel))
    (transfer verify sym row24915 _ ⟨1660,by decide⟩ false (by decide +kernel))
    (transfer verify sym row24915 _ ⟨1313,by decide⟩ false (by decide +kernel))
    (transfer verify sym row30320 _ ⟨649,by decide⟩ false (by decide +kernel))
    (by decide)
  have all : ∀ x : V, point 71305 x →
    x = (some 0,true) ∨ x = (some 1,false) ∨ x = (some 8,true) ∨ x = (some 3,false) ∨ x = (some 4,false) ∨ x = (some 5,true) ∨ x = (some 6,true) := by decide +kernel
  apply constancy hb (B (some 0,true))
  intro x hx
  rcases all x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rfl
  · exact e8.symm
  · exact e65536.symm
  · exact (e128.symm.trans e8.symm)
  · exact e512.symm
  · exact (e1024.symm.trans e512.symm)
  · exact (e4096.symm.trans e512.symm)

theorem seed3 (sq : ∀ X, Loop.Global.Squares H X) : Atomic H (point 161761378) (point 71309) := by
  intro B hb eq
  have e4 := edge sq hb eq (point 1152) (some 0,true) (some 1,true) (by decide +kernel)
    (transfer verify sym row15264 _ ⟨1516,by decide⟩ false (by decide +kernel))
    (transfer verify sym row15276 _ ⟨2899,by decide⟩ false (by decide +kernel))
    (transfer verify sym row29354 _ ⟨1192,by decide⟩ false (by decide +kernel))
    (transfer verify sym row29386 _ ⟨2575,by decide⟩ false (by decide +kernel))
    (by decide)
  have e8 := edge sq hb eq (point 1156) (some 0,true) (some 1,false) (by decide +kernel)
    (transfer verify sym row29354 _ ⟨1192,by decide⟩ false (by decide +kernel))
    (transfer verify sym row29386 _ ⟨2575,by decide⟩ false (by decide +kernel))
    (transfer verify sym row28001 _ ⟨995,by decide⟩ true (by decide +kernel))
    (transfer verify sym row19944 _ ⟨2719,by decide⟩ true (by decide +kernel))
    (by decide)
  have e512 := edge sq hb eq (point 1152) (some 0,true) (some 4,false) (by decide +kernel)
    (transfer verify sym row15264 _ ⟨1516,by decide⟩ false (by decide +kernel))
    (transfer verify sym row15276 _ ⟨2899,by decide⟩ false (by decide +kernel))
    (transfer verify sym row29665 _ ⟨3709,by decide⟩ false (by decide +kernel))
    (transfer verify sym row29707 _ ⟨3709,by decide⟩ false (by decide +kernel))
    (by decide)
  have e4096 := edge sq hb eq (point 1152) (some 0,true) (some 6,true) (by decide +kernel)
    (transfer verify sym row15264 _ ⟨1516,by decide⟩ false (by decide +kernel))
    (transfer verify sym row15276 _ ⟨2899,by decide⟩ false (by decide +kernel))
    (transfer verify sym row29665 _ ⟨2105,by decide⟩ false (by decide +kernel))
    (transfer verify sym row29778 _ ⟨2105,by decide⟩ false (by decide +kernel))
    (by decide)
  have e65536 := edge sq hb eq (point 1152) (some 0,true) (some 8,true) (by decide +kernel)
    (transfer verify sym row15264 _ ⟨1516,by decide⟩ false (by decide +kernel))
    (transfer verify sym row15276 _ ⟨2899,by decide⟩ false (by decide +kernel))
    (transfer verify sym row30259 _ ⟨1366,by decide⟩ false (by decide +kernel))
    (transfer verify sym row29128 _ ⟨3405,by decide⟩ true (by decide +kernel))
    (by decide)
  have e128 := edge sq hb eq (point 71168) (some 0,true) (some 3,false) (by decide +kernel)
    (transfer verify sym row31728 _ ⟨496,by decide⟩ false (by decide +kernel))
    (transfer verify sym row31291 _ ⟨700,by decide⟩ true (by decide +kernel))
    (transfer verify sym row31291 _ ⟨2177,by decide⟩ true (by decide +kernel))
    (transfer verify sym row27100 _ ⟨3880,by decide⟩ true (by decide +kernel))
    (by decide)
  have e1024 := edge sq hb eq (point 70272) (some 0,true) (some 5,true) (by decide +kernel)
    (transfer verify sym row31728 _ ⟨482,by decide⟩ false (by decide +kernel))
    (transfer verify sym row31291 _ ⟨1034,by decide⟩ true (by decide +kernel))
    (transfer verify sym row31291 _ ⟨2177,by decide⟩ true (by decide +kernel))
    (transfer verify sym row27100 _ ⟨3880,by decide⟩ true (by decide +kernel))
    (by decide)
  have all : ∀ x : V, point 71309 x →
    x = (some 0,true) ∨ x = (some 1,true) ∨ x = (some 1,false) ∨ x = (some 4,false) ∨ x = (some 6,true) ∨ x = (some 8,true) ∨ x = (some 3,false) ∨ x = (some 5,true) := by decide +kernel
  apply constancy hb (B (some 0,true))
  intro x hx
  rcases all x hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rfl
  · exact e4.symm
  · exact e8.symm
  · exact e512.symm
  · exact e4096.symm
  · exact e65536.symm
  · exact e128.symm
  · exact e1024.symm

#print axioms seed3
end FP.Table.Residual.Q13
