import TableSquaresPageData
import TableSquares13

/-! All elementary comparisons at the two low pairs, using four pages. -/
namespace FP.Table.Squares13
open Sq
set_option maxHeartbeats 30000000
set_option maxRecDepth 2048
set_option Elab.async false

private theorem a0 : check (planes.map (page 26 0)) 26 0 1 = 0 := by decide +kernel
private theorem a1 : check (planes.map (page 26 1)) 26 0 1 = 0 := by decide +kernel
private theorem a2 : check (planes.map (page 26 2)) 26 0 1 = 0 := by decide +kernel
private theorem a3 : check (planes.map (page 26 3)) 26 0 1 = 0 := by decide +kernel
private theorem b0 : check (planes.map (page 26 0)) 26 0 2 = 0 := by decide +kernel
private theorem b1 : check (planes.map (page 26 1)) 26 0 2 = 0 := by decide +kernel
private theorem b2 : check (planes.map (page 26 2)) 26 0 2 = 0 := by decide +kernel
private theorem b3 : check (planes.map (page 26 3)) 26 0 2 = 0 := by decide +kernel

theorem same (q : ℕ) (hq : q < 4) : check (planes.map (page 26 q)) 26 0 1 = 0 := by
  rcases show q=0 ∨ q=1 ∨ q=2 ∨ q=3 from by omega with rfl|rfl|rfl|rfl
  · exact a0
  · exact a1
  · exact a2
  · exact a3

theorem diff (q : ℕ) (hq : q < 4) : check (planes.map (page 26 q)) 26 0 2 = 0 := by
  rcases show q=0 ∨ q=1 ∨ q=2 ∨ q=3 from by omega with rfl|rfl|rfl|rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
end FP.Table.Squares13
