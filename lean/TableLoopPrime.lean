import TablePrime
import TableLoopGlobal

/-!
# Reduced hypotheses for the two concrete correction tables

The two theorems return precisely the loop arguments in TablePrime.
The reductions, including the orbit transfer for the elementary
squares, are proved. The numerical hypotheses remain external.
-/
namespace FP.Table.Prime
open Moves Final Digits Loop.Global

section
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem loops11 (red : Reduced (bits 11) (system (ZMod 11))
    (Odd.metric odd11 (by rw [order11];decide)) (table11 (bits 11))) :
    System.Tests (bits 11) (system (ZMod 11))
      (Odd.metric odd11 (by rw [order11];decide)) (table11 (bits 11)) :=
  tests _ _ _ _ (Moves.symmetry _ _
    (Lookup.invariant _ Gen 36 coeff11 (by decide) lo11 hi11)) red
end

section
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem loops13 (red : Reduced (bits 13) (system (ZMod 13))
    (Odd.metric odd13 (by rw [order13];decide)) (table13 (bits 13))) :
    System.Tests (bits 13) (system (ZMod 13))
      (Odd.metric odd13 (by rw [order13];decide)) (table13 (bits 13)) :=
  tests _ _ _ _ (Moves.symmetry _ _
    (Lookup.invariant _ Gen 18 coeff13 (by decide) lo13 hi13)) red
end

#print axioms loops11
#print axioms loops13
end FP.Table.Prime
