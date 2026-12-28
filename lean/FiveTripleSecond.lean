import FiveTripleMatrixProof
import FiveTripleMatrixRows
import FiveTripleSpecial

/-! Close every triple with all three centre indices in [0,43).
The three batches following the first 24 rows have different sizes
because the exceptional first pairs only need a two-row interval. -/
namespace FP.Five.Test.Triple.Matrix
open FP.Five.Verify

theorem coverage (p : Raw.CoverageFrom 43) : Raw.Coverage := by
  apply Packed.coverage
  intro i j k ij jk low h q r fq fr b x y z a d e w t u cross xy xz yz
  by_cases large : 43 ≤ k.val
  · exact p i j k ij jk large h q r fq fr b u cross xy xz yz
  have v : i.val ≤ j.val := ij
  have l : j.val ≤ k.val := jk
  have cut {start n : ℕ} (lo : start ≤ k.val) (hi : k.val < start+n)
      (th : ∀ g s, Batch.template (table start n) start n g s)
      (rs : ∀ i : Fin (start+n), row start n i.val)
      (no : ¬ special start i.val j.val) : False := by
    have g := rs ⟨i.val,by omega⟩ ⟨j.val,by omega⟩ v no
    exact excluded i j k (by omega) (by omega) lo hi q r b (th r b) g cross xy xz yz
  by_cases small : k.val < 33
  · exact (cut (n:=9) low small template1 rows1 (by simp [special])).elim
  by_cases lower : k.val < 35
  · by_cases s : special 33 i.val j.val
    · exact selected i j k q r b (by omega) lower s
    · exact (cut (start:=33) (n:=2) (by omega) lower template2 rows2 s).elim
  exact (cut (start:=35) (n:=8) (by omega) (by omega) template3 rows3 (by simp [special])).elim

end FP.Five.Test.Triple.Matrix
