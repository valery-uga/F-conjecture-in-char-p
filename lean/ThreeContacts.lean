import ThreeOrbit

/-!
The row 59,911 (numbering from zero) has precisely the mask of the
negative block at z = 23. The signed translations recover all 54 blocks.
-/
noncomputable section
namespace FP.Three

open Descent Rank.Cubic

def z₀ : F := ⟨2,1,2⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check_block : ∀ x : F,
    ((3974005 : ℕ).testBit (encode x).val = true ↔ (z₀ - x)^13 = -1) := by decide +kernel

theorem block_rep : rep 59911 = (block z₀ (-1)).map labels := by
  unfold rep
  rw [block_entry.1]
  ext i
  rcases cases_label i with rfl | ⟨x,rfl⟩
  · have right : (27 : V) ∉ (block z₀ (-1)).map labels := by
      intro m
      obtain ⟨x, _, e⟩ := Finset.mem_map.mp m
      exact encode_ne x e
    simp [unpack,right]
  · have lt : (encode x).val < 27 := by
      have e : (encode x).val ≠ 27 := fun hv => encode_ne x (Fin.ext hv)
      have b : (encode x).val < 28 := (encode x).isLt
      omega
    rw [unpack, Finset.mem_filter]
    change _ ↔ labels x ∈ _
    rw [Finset.mem_map', mem_block]
    simpa only [Finset.mem_univ, true_and, lt] using check_block x

theorem block_action (z : F) (a : Fˣ) :
    act (a,z - (a : F)*z₀,0) ((block z₀ (-1)).map labels) =
      (block z (-(a : F)^13)).map labels := by
  let g : G := (a,z - (a : F)*z₀,0)
  have linear_eq (x : F) : linear g x = (a : F)*x + (z - (a : F)*z₀) := by simp [linear,g]
  have mem (x : F) : x ∈ block z₀ (-1) ↔ linear g x ∈ block z (-(a : F)^13) := by
    rw [mem_block, mem_block, linear_eq,
      show z - ((a : F) * x + (z - (a : F)*z₀)) = (a : F)*(z₀-x) by ring, mul_pow]
    have e : -((a : F)^13) = (a : F)^13 * -1 := by ring
    rw [e, mul_right_inj' (pow_ne_zero _ a.ne_zero)]
  change act g _ = _
  ext i
  obtain ⟨i, rfl⟩ := (perm g).surjective i
  rw [mem_act, Equiv.symm_apply_apply]
  rcases cases_label i with rfl | ⟨x,rfl⟩
  · have star (X : Finset F) : (27 : V) ∉ X.map labels := by
      intro m
      obtain ⟨x, _, e⟩ := Finset.mem_map.mp m
      exact encode_ne x e
    simp [star]
  · rw [perm_encode]
    change labels x ∈ _ ↔ labels (linear g x) ∈ _
    rw [Finset.mem_map', Finset.mem_map', mem]

theorem block_price (T : Lookup) (z b : F) (s : b = 1 ∨ b = -1) :
    T.h ((block z b).map labels) = 2633951730 := by
  obtain ⟨a, rfl⟩ : ∃ a : Fˣ, b = -((a : F)^13) := by
    rcases s with rfl | rfl
    · refine ⟨-1, ?_⟩
      rw [Units.val_neg, Units.val_one]; ring
    · exact ⟨1, by simp⟩
  rw [← block_action, ← block_rep, T.invariant, T.price_rep, block_entry.2]

theorem singleton_price (T : Lookup) (i : V) : T.h {i} = w i := by
  rcases cases_label i with rfl | ⟨x,rfl⟩
  · have e : rep 64199 = ({27} : S)ᶜ := by
      unfold rep
      rw [star_entry.1]
      ext j
      rw [unpack, Finset.mem_filter, Finset.mem_compl, Finset.mem_singleton]
      exact (by decide +kernel :
        ∀ j : V, (j ∈ Finset.univ ∧ j.val < 27 ∧ (134217727 : ℕ).testBit j.val) ↔ j ≠ 27) j
    rw [← T.symmetry, ← e, T.price_rep, star_entry.2]
    rfl
  · have e : rep 1 = {encode 0} := by
      unfold rep
      rw [singleton_entry.1]
      ext j
      rw [unpack, Finset.mem_filter, Finset.mem_singleton]
      exact (by decide +kernel :
        ∀ j : V, (j ∈ Finset.univ ∧ j.val < 27 ∧ (1 : ℕ).testBit j.val) ↔ j = encode 0) j
    have a : act (translate x) (rep 1) = {encode x} := by
      rw [e, act, Finset.map_singleton]
      change ({perm (translate x) (encode 0)} : S) = _
      rw [perm_encode, translate_linear, zero_add]
    rw [← a, T.invariant, T.price_rep, singleton_entry.2, w, if_neg (encode_ne _)]

end FP.Three
