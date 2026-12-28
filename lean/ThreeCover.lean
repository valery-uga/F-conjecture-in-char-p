import ThreePop
import ThreeOrbit

/-!
The computed contributions give a lower bound for each orbit size. The
orbits are disjoint by minimality and distinctness. Their lower bounds
already sum to all 2²⁷ subsets of the finite labels.
-/
noncomputable section
namespace FP.Three
open Descent
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

theorem orbit_size (i : I) : contribution i.val ≤ (orbit i).card := by
  rw [contribution, ← tally_verified]
  have m := product_bound i
  have pos : 0 < bitsAt i.val (counts groupList) := by
    by_contra n
    rw [Nat.eq_zero_of_not_pos n, Nat.mul_zero] at m
    omega
  exact (Nat.div_le_iff_le_mul pos).mpr (by omega)

theorem disjoint_orbits : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint orbit := by
  intro i _ j _ ne
  refine Finset.disjoint_left.mpr ?_
  intro X hi hj
  obtain ⟨f, _, ef⟩ := Finset.mem_image.mp hi
  obtain ⟨g, _, eg⟩ := Finset.mem_image.mp hj
  exact ne (orbit_unique (ef.trans eg.symm))

def finiteLabels : S := Finset.univ.erase 27

private theorem find_row {α : Type} (U : Finset α) (f : α → Finset S) {X : S}
    (h : X ∈ U.biUnion f) : ∃ i, X ∈ f i := by
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
  exact ⟨i,hi⟩

private theorem cover_subset (U : Finset I) : U.biUnion orbit ⊆ finiteLabels.powerset := by
    intro X hx
    obtain ⟨i, hi⟩ := find_row U orbit (X := X) hx
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hi
    refine Finset.mem_powerset.mpr ?_
    intro x h
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    exact exterior_free _ ((act_star g _).mp h)

theorem orbit_cover : Finset.univ.biUnion orbit = finiteLabels.powerset := by
  apply Finset.eq_of_subset_of_card_le (cover_subset _)
  · rw [Finset.card_powerset, finiteLabels, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_biUnion disjoint_orbits]
    exact sum_contributions.trans (Finset.sum_le_sum (fun i _ => orbit_size i))

theorem covered (X : S) (a : (27 : V) ∉ X) : ∃ i, X ∈ orbit i := by
  have h : X ∈ finiteLabels.powerset := by
    apply Finset.mem_powerset.mpr
    intro i hi
    exact Finset.mem_erase.mpr ⟨fun e => a (e ▸ hi), Finset.mem_univ _⟩
  suffices ∀ U : Finset I, U.biUnion orbit = finiteLabels.powerset → ∃ i, X ∈ orbit i from
    this _ orbit_cover
  intro U eq
  rw [← eq] at h
  exact find_row U orbit (X := X) h

def orbitIndex (X : S) : I :=
  if a : (27 : V) ∉ X then Classical.choose (covered X a) else 0

theorem unique_index (i : I) (g : G) : orbitIndex (act g (rep i)) = i := by
  have free : (27 : V) ∉ act g (rep i) := by simp [exterior_free]
  rw [orbitIndex, dif_pos free]
  obtain ⟨k,_,e⟩ := Finset.mem_image.mp (Classical.choose_spec (covered _ free))
  exact orbit_unique e

/-- A complete uncompressed lookup. It requires no oracle or representative
choice beyond the imported table. The compressed C++ keys are unnecessary. -/
def table : Lookup where
  shift := fun _ => 0
  id := orbitIndex
  assigned i g := by
    change orbitIndex (act one (act g (rep i))) = i
    rw [act_one, unique_index]
  covered X a := by
    obtain ⟨i,h⟩ := covered X a
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨i,g,rfl⟩

end FP.Three
