import BinaryDifferent
import BinarySame

/-! Proposition (asym:binfnef). Discharge all choices of minimizing
entries, including the sides of the ordinary entries. -/
namespace FP.BinF.Data
open Finset
variable {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β]
variable {A B C D : Finset α} {m : Data α β}

theorem Fault.two (p : m.Fault A B C D) (g : m.Graph)
    (x : m.PicksC (A ∪ B)) (y : m.PicksC (A ∪ C)) (t : m.PicksO (B ∪ C)) : False := by
  obtain ⟨Z,z⟩ := x
  obtain ⟨W,w⟩ := y
  by_cases e : Z = W
  · subst W; exact p.same g z w t
  by_cases f : Zᶜ = W
  · subst W; exact p.opposite g z w t
  exact p.different g z w t ⟨e,f⟩

set_option maxHeartbeats 2000000 in
/-- The full F-inequality for the retained minimum over the given blocks,
assuming the active-set graph lemma and the intersection bounds in Data. -/
theorem f_nef [DecidableEq β] (m : Data α β) (g : m.Graph) {A B C D : Finset α}
    (p : Part A B C D) :
    m.h A + m.h B + m.h C + m.h D ≤ m.h (A ∪ B) + m.h (A ∪ C) + m.h (B ∪ C) := by
  by_contra! h
  have f : m.Fault A B C D := ⟨p,h⟩
  have x := m.choose (A ∪ B)
  have y := m.choose (A ∪ C)
  have z := m.choose (B ∪ C)
  rw [p.opp] at x
  rw [p.swapBC.opp] at y
  rw [p.swapAB.swapBC.opp] at z
  rcases x with x|x|x <;> rcases y with y|y|y <;> rcases z with z|z|z
  · exact f.triangle g x y z
  · exact f.star g x y z
  · exact f.swapCD.swapBC.swapAB.one g (by rw [union_comm]; exact (by have t := m.picks_comp z; rw [p.swapAB.swapBC.opp] at t; exact t)) x y
  · exact f.swapAB.star g (by rw [union_comm]; exact x) z y
  · exact f.swapCD.triangle g x z y
  · exact f.swapAB.swapBC.swapAB.one g (by rw [union_comm]; exact z) (by rw [union_comm]; exact x) y
  · exact f.swapAB.swapCD.swapBC.swapAB.one g (by rw [union_comm]; exact (by have t := m.picks_comp y; rw [p.swapBC.opp] at t; exact t)) (by rw [union_comm]; exact x) z
  · exact f.swapBC.swapAB.one g (by rw [union_comm]; exact y) x z
  · exact f.swapBC.swapAB.two g (by rw [union_comm]; exact y) (by rw [union_comm]; exact z) x
  · exact f.swapBC.swapAB.star g (by rw [union_comm]; exact y) (by rw [union_comm]; exact z) x
  · exact f.swapBC.swapCD.triangle g y z x
  · exact f.swapAB.swapBC.one g z (by rw [union_comm]; exact y) x
  · exact f.swapAB.swapBC.swapCD.triangle g z y x
  · exact f.swapCD.swapBC.swapAB.star g (by rw [union_comm]; exact z) (by rw [union_comm]; exact y) (by rw [union_comm]; exact x)
  · exact f.swapCD.swapBC.one g (by have t := m.picks_comp z; rw [p.swapAB.swapBC.opp] at t; exact t) (by rw [union_comm]; exact y) (by rw [union_comm]; exact x)
  · exact f.swapBC.one g y (by rw [union_comm]; exact z) x
  · exact f.swapAB.swapCD.swapBC.one g (by have t := m.picks_comp y; rw [p.swapBC.opp] at t; exact t) (by rw [union_comm]; exact z) (by rw [union_comm]; exact x)
  · exact f.swapBC.swapCD.two g y (by have t := m.picks_comp z; rw [p.swapAB.swapBC.opp] at t; exact t) x
  · exact f.swapBC.swapAB.swapCD.swapBC.swapAB.one g (by rw [union_comm]; exact (by have t := m.picks_comp x; rw [p.opp] at t; exact t)) (by rw [union_comm]; exact y) (by rw [union_comm]; exact z)
  · exact f.swapAB.one g (by rw [union_comm]; exact x) y z
  · exact f.swapAB.two g (by rw [union_comm]; exact x) z y
  · exact f.one g x z y
  · exact f.swapBC.swapAB.swapCD.swapBC.one g (by have t := m.picks_comp x; rw [p.opp] at t; exact t) (by rw [union_comm]; exact z) (by rw [union_comm]; exact y)
  · exact f.swapCD.two g x (by have t := m.picks_comp z; rw [p.swapAB.swapBC.opp] at t; exact t) y
  · exact f.two g x y z
  · exact f.swapAB.swapCD.two g (by rw [union_comm]; exact x) (by have t := m.picks_comp y; rw [p.swapBC.opp] at t; exact t) z
  · exact f.three x y z

end FP.BinF.Data
