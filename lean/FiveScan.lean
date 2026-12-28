import FivePruning
import FiveOrder

/-! Packed verification of the actual file order and the filters
for the remaining pair and triple witness tests. -/
namespace FP.Five
open FP.Five.Order

theorem ordered_start : ordered rows.1 24 := by decide +kernel
theorem ordered_rest : ordered rows.2 (480070-24) := by decide +kernel

theorem offset_order {x n : ℕ} (h : ordered x n) {i j : ℕ} (ij : i ≤ j) (hj : j<n) :
    offset x i ≤ offset x j := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero ij]
  | succ j ih =>
    by_cases t : i = j+1
    · rw [t]
    exact le_trans (ih (by omega) (by omega)) (sound h hj)

theorem early_radius (i : I) (hi : i.val < 24) :
    radius i = 14029 + (offset rows.1 i.val : ℤ) := by
  simp [radius,lane,offset,digit,hi]

theorem late_radius (i : I) (hi : 24 ≤ i.val) :
    radius i = 15086 + (offset rows.2 (i.val - 24) : ℤ) := by
  simp [radius,lane,offset,digit,not_lt.mpr hi]

theorem radius_order (i j : I) (ij : i ≤ j) : radius i ≤ radius j := by
  have p : i.val ≤ j.val := ij
  by_cases h : j.val < 24
  · rw [early_radius i (by omega),early_radius j h]
    have := offset_order ordered_start p h
    omega
  by_cases g : i.val < 24
  · rw [early_radius i g]
    have := offset_order ordered_start (i := i.val) (j := 23) (by omega) (by decide)
    have e : offset rows.1 23 = 24 := by decide +kernel
    have := later j (by omega)
    omega
  rw [late_radius i (by omega),late_radius j (by omega)]
  have := offset_order ordered_rest (i := i.val - 24) (j := j.val - 24)
    (by omega) (by have := j.isLt; omega)
  omega

theorem radius_range (i : I) : 14029 ≤ radius i ∧ radius i ≤ 28098 := by
  refine ⟨lower i,?_⟩
  have hi : i ≤ (480069 : I) := by
    change i.val ≤ 480069
    have := i.isLt
    omega
  exact (radius_order i _ hi).trans_eq final_row.2

/-- The smallest possible radius in a band. A scanner may use any
larger lower bound up to the radius of the candidate it is testing. -/
def bandFloor (i : I) := ((radius i - 1) / 1081) * 1081 + 1

theorem band_le (i : I) : bandFloor i ≤ radius i := by unfold bandFloor; omega

def Within (x y : ℕ) (r : ℤ) : Prop :=
  r < 56212 ∧ units (x ^^^ y) ≤ (56211-r)/1081 ∧
    deltaKey x y ≤ ((56211-r)/1081)/2

/-- All preconditions of the band/key scan made explicit. The two finite
witness checks still concern the whole surviving range, including ties. -/
structure Scan : Prop where
  pairs : ∀ (i j : I), i ≤ j → 2*radius i < 56212 → radius i + radius j < 56212 →
    ∀ (q : G) (b : Bool),
    let x := rep i
    let y := flip b (word j q)
    Within x y (radius i + bandFloor j) →
    radius i + radius j + rawWeight (x ^^^ y) < 56212 →
    ∃ k l, rawPrice (x &&& y) k + rawPrice (x ||| y) l ≤ radius i + radius j
  triples : ∀ (i j k : I), i ≤ j → j ≤ k → radius i + 2*radius j < 56212 →
    radius i + radius j + radius k < 56212 → ∀ (q r : G) (b : Bool),
    let x := rep i
    let y := word j q
    let z := flip b (word k r)
    let t := radius i + radius j + radius k + rawWeight (x ^^^ y ^^^ z)
    Within (x ^^^ y) z (radius i + radius j + bandFloor k) →
    t < 56212 →
    ∃ a d e f, rawPrice (x &&& y) a + rawPrice (x &&& reverse y) d +
      rawPrice (y &&& reverse x) e + rawPrice (x ||| y) f ≤ t

theorem scan_sound (s : Scan) : RawTests := by
  constructor
  · intro i j ij q b x y h
    have n : 0 ≤ rawWeight (x ^^^ y) := by
      rw [raw_dist]; exact dist_nonneg _ _
    have := radius_order i j ij
    exact s.pairs i j ij (by omega) (by omega) q b
      (budget x y (add_le_add le_rfl (band_le j)) h) h
  · intro i j k ij jk q r b x y z t h
    have n : 0 ≤ rawWeight (x ^^^ y ^^^ z) := by
      rw [raw_dist]; exact dist_nonneg _ _
    have := radius_order j k jk
    unfold t at h
    exact s.triples i j k ij jk (by omega) (by omega) q r b
      (budget (x ^^^ y) z (add_le_add le_rfl (band_le k)) h) h

theorem five (s : Scan) :
    cost.Sides ∧
    (∑ b : L, h (block b)) +
    12 * (∑ z : Fin 26, if 2*z.val ∉ deleted ∧ 2*z.val+1 ∉ deleted then h (zeroPair z) else 0) -
    (∑ v : V, h {v} * if single v then 13 else 25) = -96 :=
  ⟨checked_criterion (scan_sound s),degree⟩

end FP.Five
