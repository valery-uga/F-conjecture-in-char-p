import SampleGraph
import BinaryF

/-! End of §A. The sample, heights and contacts are constructed explicitly.
The last theorem uses only the hypotheses on the finite field. -/
namespace FP.Sample
open Finset FP.Asymptotic

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {T R : Finset (Point F)}

theorem f_nef (g : Good T R) (hT : 8 ≤ T.card) (A B C D : Face T)
    (p : BinF.Part A B C D) : 0 ≤ Intersection.fDegree (height g hT) A B C D := by
  have hp : 0 < T.card := by omega
  have hf := BinF.Data.f_nef (data g hp) (graph g hp) p
  have he : (A ∪ D)ᶜ = B ∪ C := p.swapCD.swapBC.opp
  rw [Intersection.fDegree,← symmetric g hT (A ∪ D),he,sub_nonneg]
  exact hf

/-- The projection selected in the supplement, for any sufficiently large
odd finite field. The height is symmetric, clears denominators with 10^4 n,
is nonnegative on all F-curves, and has strictly negative contact degree. -/
theorem supplement (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hq : 140000000 ≤ Fintype.card F) :
    ∃ (T R : Finset (Point F)) (g : Good T R) (hT : 8 ≤ T.card),
      NonliftingSigns T ∧ T.card = m (Fintype.card F) ∧
      Fintype.card (Marks T) = 2*m (Fintype.card F) ∧
      (∀ Y, Binary.Cleared (2*T.card) (height g hT Y)) ∧
      Intersection.liftedDegree (height g hT) (contacts T) ((Fintype.card F/2:ℕ):ℚ) < 0 ∧
      (∀ A B C D, BinF.Part A B C D → 0 ≤ Intersection.fDegree (height g hT) A B C D) := by
  obtain ⟨T,R,g,ht,hs,hm,hn,hc,hd⟩ := selection F hF hq
  exact ⟨T,R,g,ht,hs,hm,hn,hc,hd,f_nef g ht⟩

end FP.Sample
