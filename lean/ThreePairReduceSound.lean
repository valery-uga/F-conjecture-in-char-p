import ThreePairReduceChecked
import ThreePairReduceDistinct

/-!
The 7,820 distinct ordered mask pairs have maximum loss exactly 137.
There is no enumeration-completeness premise in the results of this file.
-/
namespace FP.Three.PairCheck
open Descent Net
open scoped symmDiff

theorem ordered_rows : orderedRows (pairY ++ pairX) 7820 := by decide +kernel

def candidate (i : Fin 7820) := (picture pairX i.val, picture pairY i.val)

theorem injective : Function.Injective candidate :=
  distinct (by decide +kernel : pairX.length = 27) (by decide +kernel) ordered_rows

def rows := Finset.univ.image candidate

theorem count : rows.card = 7820 := by
  rw [rows,Finset.card_image_of_injective _ injective,Finset.card_univ,Fintype.card_fin]

theorem fails_iff (p : ℕ) (i : Fin 7820) :
    (violations costs p 7820).testBit i.val ↔
    136 + (if p.testBit i.val then 1 else 0) <
      loss table.h (candidate i).1 (candidate i).2 := by
  have hi : i.val < 64200 := by omega
  rw [test_violations, and_iff_left i.isLt,flags_eq,sides_eq _ _ _ hi]
  have h0 := price_at 0 (by decide) i hi
  have h1 := price_at 1 (by decide) i hi
  have h2 := price_at 2 (by decide) i hi
  have h3 := price_at 3 (by decide) i hi
  have h4 := price_at 4 (by decide) i hi
  have h5 := price_at 5 (by decide) i hi
  have h6 := price_at 6 (by decide) i hi
  change _ = table.h (picture pairX i) at h0
  change _ = table.h (picture pairY i) at h1
  change _ = table.h (picture (combine pairX pairY fun a b => a ^^^ b) i) at h2
  change _ = table.h (picture (combine pairX pairY fun a b => a &&& b) i) at h3
  change _ = table.h (picture (combine pairX pairY fun a b => a ^^^ (a &&& b)) i) at h4
  change _ = table.h (picture (combine pairX pairY fun a b => b ^^^ (a &&& b)) i) at h5
  change _ = table.h (picture (combine pairX pairY fun a b => a ||| b) i) at h6
  rw [pic_diff] at h2
  rw [pic_both] at h3
  rw [pic_left] at h4
  rw [pic_right] at h5
  rw [pic_union] at h6
  simp only [loss,candidate,← h0,← h1,← h2,← h3,← h4,← h5,← h6]
  split <;> omega

theorem candidate_bound (i : Fin 7820) :
    loss table.h (candidate i).1 (candidate i).2 ≤ 137 := by
  have hi : i.val < 64200 := by omega
  have v : Net.valid.testBit i.val := by
    rw [Net.valid,Nat.testBit_two_pow_sub_one,decide_eq_true hi]
  have h := fails_iff Net.valid i
  rw [tested,Nat.zero_testBit,v,if_pos rfl] at h
  exact le_of_not_gt (fun e => Bool.false_ne_true (h.mpr e))

theorem bound {X Y : S} (h : (X,Y) ∈ rows) : loss table.h X Y ≤ 137 := by
  obtain ⟨i,_,eq⟩ := Finset.mem_image.mp h
  simpa only [eq] using candidate_bound i

theorem attained : ∃ X Y, (X,Y) ∈ rows ∧ loss table.h X Y = 137 := by
  have ex : ∃ i, (violations costs 0 7820).testBit i = true := by
    by_contra! h
    apply sharp
    apply Nat.eq_of_testBit_eq
    intro i
    simp [h i]
  obtain ⟨i,hit⟩ := ex
  let j : Fin 7820 := ⟨i,((test_violations _ _ _ _).mp hit).2⟩
  have lt := (fails_iff 0 j).mp hit
  rw [Nat.zero_testBit,if_neg Bool.false_ne_true] at lt
  refine ⟨(candidate j).1,(candidate j).2,Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩,?_⟩
  have le := candidate_bound j
  omega

#print axioms bound
#print axioms count
#print axioms attained
end FP.Three.PairCheck

