import ThreePairReduceArea
import ThreePairReduceGaps

/-! Exhaust the possible triples of the two cardinalities and the
overlap, prior to selecting any group images. -/
namespace FP.Three.PairCheck
open Descent
open scoped symmDiff

def firstDims := (List.range 28).filter fun x => decide (floorAt x < 3390984447)
def secondDims := (List.range 28).filter fun y => decide (floorAt y < 3968899572)

def possible (x y k : ℕ) : Bool :=
  let z := thirdSize x y k
  let px : ℤ := floorAt x
  let py : ℤ := nextAt x y
  decide (0 < k ∧ x+y-k ≤ 27 ∧ px + 2*py < W ∧ py ≤ hi y ∧
    137 + px + py + lo z < budget x y k ∧
    137 + px < roof y z (y-k) ∧ 137 + py < roof x z (x-k) ∧
    137 + lo z < roof x y k)

def shapes := firstDims.flatMap fun x => secondDims.flatMap fun y =>
  ((List.range (min x y)).filter (possible x y)).map (fun k => (x,y,k))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem shape_count : shapes.length = 449 := by decide +kernel

theorem shape_mem {i j : I} {Y : S}
    (a : Active table i) (b : Active table j) (o : ordered i j)
    (s : 3 * price i < W) (t : price i + 2 * price j < W)
    (g : ∃ f : G, act f (rep j) = Y)
    (u : beforeThird i j (rep i) Y)
    (v : beforeFlags i j (rep i) Y (table.h (rep i ∆ Y))) :
    (dim i,dim j,((rep i) ∩ Y).card) ∈ shapes := by
  obtain ⟨f,rfl⟩ := g
  have hy : 27 ∉ act f (rep j) := by simp [exterior_free]
  have cy : (act f (rep j)).card = dim j := act_card _ _
  obtain ⟨⟨ha,hb,hc,hd,hx⟩,hj,hz,hq⟩ :=
    numeric_bounds (T:=table) (exterior_free i) hy rfl cy u v
  have hi := floor_bound a
  have hy' := floor_bound b
  have upper := gap_bound a b o
  have low := (table.finite_envelope _ (finite_diff (exterior_free i) hy)).1
  rw [third_size,cy, show (rep i).card = dim i from rfl] at low
  have top : price j ≤ FP.Three.hi (dim j) := (envelope j).2
  refine List.mem_flatMap.mpr ⟨dim i,?_,List.mem_flatMap.mpr ⟨dim j,?_,
    List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨List.mem_range.mpr (lt_min hb hc),?_⟩,rfl⟩⟩⟩
  · apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr (dim_lt _),decide_eq_true (by unfold W at s; omega)⟩
  · apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr (dim_lt _),decide_eq_true (by unfold W at t; omega)⟩
  · simp only [possible,decide_eq_true_eq,roof_eq]
    exact ⟨ha,hd,by omega,by omega,by omega,by omega,by omega,by omega⟩

end FP.Three.PairCheck

