import compiled.FivePair
import compiled.FiveTriple
import FiveRealization

/-! Conclusion for the explicit characteristic-five example with 40 marks.
The only compiler-assisted evaluations are FivePairRun and FiveSweepRun.
The intersection hypotheses are the same as in FiveRealization. -/
namespace FP.Five.Compiled
open Numerical

theorem reduced : Test.Reduced := reduced_of_pairs pairs

theorem buckets : Buckets := Test.buckets reduced

theorem sides : cost.Sides := (five_checked buckets).1

theorem f_nef (A B C D : Set V)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (hd : D = (A ∪ B ∪ C)ᶜ) :
    h A + h B + h C + h D ≤ h (A ∪ B) + h (A ∪ C) + h (B ∪ C) :=
  cost.four_flags sides A B C D ab ac bc hd

theorem characteristic_five {X : Space} {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (A : IntersectionFacts X F) (hF : ringChar F ≠ 2) (ho : Fintype.card F = 25) :
    X.AtDegree (-96) :=
  FP.Five.characteristic_five A hF ho buckets

end FP.Five.Compiled
