import FiveTripleSecond
import FiveVerifyProved

/-! The remaining pair tests can exclude any certified set of rows. -/
namespace FP.Five.Test.Triple

def Certified (P : I → I → Prop) : Prop :=
  ∀ (i j : I), i ≤ j → P i j → ∀ (q : G) (b : Bool),
    let x := rep i
    let y := flip b (word j q)
    ∃ k l, rawPrice (x &&& y) k + rawPrice (x ||| y) l ≤ radius i + radius j

def Remaining (P : I → I → Prop) : Prop :=
  ∀ (i j : I), i ≤ j → ¬ P i j → i.val < 191196 ∨ j.val < 395589 →
    ∀ (q : G), First j q → ∀ (b : Bool),
    let x := rep i
    let y := flip b (word j q)
    Hit i (flip b x) j q (56211-radius i) →
    HardPair (set x) (set y) (radius i) (radius j) →
    radius i + radius j < twoBound (set x) (set y) (radius i) (radius j) →
    ∃ k l, rawPrice (x &&& y) k + rawPrice (x ||| y) l ≤ radius i + radius j

theorem merge {P : I → I → Prop} (a : Certified P) (b : Remaining P) : PairScan := by
  intro i j ij h q f e x y u v w
  by_cases t : P i j
  · exact a i j ij t q e
  · exact b i j ij t h q f e u v w

def Region (i j : I) :=
  i.val = 0 ∨ i.val = 26 ∨ i.val = 28 ∨ i.val < 72 ∧ j.val < 216

theorem region : Certified Region :=
  FP.Five.Verify.All.proved

theorem combined (p : Remaining Region) (c : Raw.CoverageFrom 43) : Reduced :=
  Book.sufficient (merge region p) (Raw.covers (Matrix.coverage c))

end FP.Five.Test.Triple
