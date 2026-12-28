import SevenLogic
import SevenEnumeration

/-!
# A kernel-checked proof of the remaining finite input of §7

A two-bit color at each finite label indicates A, B, C, or none of these.
The check treats all assignments, including degenerate ones. Permuting
A,B,C lets us sort their high masks. The remaining nine positions are
checked simultaneously as 4^9 ten-bit lanes of natural numbers. No result
of the external Python run is assumed.

SevenPacked proves the arithmetic of the lanes. SevenTiles defines
the packed table and the checks. SevenColumns and SevenTable show
that its entry at each of the 65,536 masks equals g + 43. The shift
by 43 makes all eight affine expressions in the maximum nonnegative.
SevenExpansion recovers a lookup in each lane. SevenTest compares the
sum of four entries with the sum of three entries plus 43 or plus 61,
since 61 = 43 + 18. SevenLogic identifies the resulting inequalities
with (7.1) and proves the reduction to the chosen order.

SevenDriver, the SevenBatch files and SevenEnumeration perform the
finite computation using kernel reduction. This file assembles the
semantic proof and the computation.
-/
namespace FP.Seven.Packed

/-- At each branch, one of the four possible colors extends the prefix. -/
theorem run_lane (f : Coloring) {t a b c : ℕ} (h : run t a b c = true) :
    run 0 (2^t*a + codeOf f A t) (2^t*b + codeOf f B t)
      (2^t*c + codeOf f C t) = true := by
  induction t generalizing a b c with
  | zero => simpa only [codeOf,pow_zero,one_mul,add_zero] using h
  | succ t ih =>
    rw [run] at h
    simp only [Bool.and_eq_true] at h
    have next :
        run t (2*a + (A (f t).val).toNat) (2*b + (B (f t).val).toNat)
          (2*c + (C (f t).val).toNat) = true := by
      have hv : (f t).val = 0 ∨ (f t).val = 1 ∨ (f t).val = 2 ∨ (f t).val = 3 := by omega
      rcases hv with e | e | e | e <;> rw [e]
      · exact h.1.1.1
      · exact h.1.1.2
      · exact h.1.2
      · exact h.2
    have hn := ih next
    rw [codeOf,codeOf,codeOf,pow_succ]
    simpa only [mul_add,← mul_assoc,add_assoc] using hn

theorem run_sound (h : run 7 0 0 0 = true) : Exhaustive := by
  intro f hab hbc
  have h0 := run_lane (upper f) h
  simp only [mul_zero,zero_add] at h0
  change run 0 (high f A) (high f B) (high f C) = true at h0
  rw [run,if_neg (not_or.mpr ⟨not_lt_of_ge hab,not_lt_of_ge hbc⟩)] at h0
  exact h0

end FP.Seven.Packed

namespace FP.Seven
open Packed

theorem finiteCheck : FiniteCheck :=
  finite_of_checks (run_sound enumeration)

/-- All four-partitions have nonnegative degree. -/
theorem certified_F_curves {I J K L : Marked} (t : Partition I J K L) :
    0 ≤ fDegree I J K L := all_F_curves finiteCheck t

/-- The bound checked in §7.2, with no hypotheses on an auxiliary table. -/
theorem certified_margins {I J K : Sub} (t : Triple I J K) :
    0 ≤ margin I J K ∧ margin I J K ≤ 18 := inequality finiteCheck t

#print axioms finiteCheck
#print axioms certified_F_curves
#print axioms certified_margins

end FP.Seven
