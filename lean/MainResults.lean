import TableResidualOne13
import ThreeSquareFinite
import ThreePairReduceCovered
import FiveTripleCombined
import TableRemaining
import SmallPositive
import PairedMapPrime
import TableCount
import TableEndpoint11
import TableEndpoint13
import OddDegrees
import AllPrimes
import BaseChange

/-!
Numerical conclusions of the manuscript. SmallChecks and PrimeTests
are the remaining computational hypotheses. The geometric rules apply
to arbitrary symmetric heights, before choosing a divisor.
-/
namespace FP
open Numerical

namespace Paper

structure SmallGeometry (M : ℕ → ℕ → Space) where
  two : Two.SurfaceFacts (M 2 33)
  three : Three.IntersectionFacts (M 3 28)
  five : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K], ringChar K = 5 →
    Fintype.card K = 25 → Five.Family (M 5 40) K
  seven : Seven.Geometry.SurfaceFacts (M 7 17)

structure SmallChecks : Prop where
  pairs : Three.Pairs Three.table
  scan : Five.Test.Reduced

/-- It suffices to supply the two coverage checks and the remaining
portion of the characteristic-five pair scan. -/
theorem SmallChecks.ofCoverage (a : Three.PairCoverage)
    (b : Five.Test.Triple.Remaining Five.Test.Triple.Region)
    (c : Five.Test.Triple.Raw.CoverageFrom 43) : SmallChecks :=
  ⟨a.toPairs Three.squares_verified, Five.Test.Triple.combined b c⟩

theorem from_five {M : ℕ → ℕ → Space} (g : SmallGeometry M) (s : Five.Test.Reduced) :
    (M 5 40).AtDegree (-96) := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let K := GaloisField 5 2
  let : Fintype K := Fintype.ofFinite _
  have h : Fintype.card K = 25 := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 5 2 (by decide)]
    decide
  have e : ringChar K = 5 := ringChar.eq K 5
  exact Five.characteristic_five (Five.geometric (g.five K e h) (by omega)) (by omega) h (Five.Test.buckets s)

theorem theorem_1_1 {M : ℕ → ℕ → Space} (g : SmallGeometry M) (c : SmallChecks) :
    (M 2 33).AtDegree (-2) ∧ (M 3 28).AtDegree (-4248000) ∧
    (M 5 40).AtDegree (-96) ∧ (M 7 17).AtDegree (-1) :=
  ⟨Two.two (Two.geometric g.two), Three.at_degree g.three Three.squares_verified c.pairs,
   from_five g c.scan, Seven.Geometry.seven (Seven.Geometry.geometric g.seven)⟩

open Uniform.Odd

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "q" => Fintype.card F

open Table.Prime Table.Lookup Table.Moves Table.Final
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- The largest digit actually occurs in each of the two tables. -/
theorem maxima : Table.Digits.coeff11 3267 = 12 ∧ Table.Digits.coeff13 13078 = 6 :=
  by decide +kernel

/-- Remaining inputs for the two prime fields. All data, codes and
corrections here are the specific ones of §8.4. -/
structure PrimeTests : Prop where
  cases11 : Table.Residual.Ordinary11
  cases13 : Table.Residual.Ordinary13

theorem theorem_1_2 {X : Space} (g : PairedMap.SurfaceFacts X F)
    (hF : ringChar F ≠ 2) (hq : 11 ≤ q) (s : PrimeTests) :
    X.AtDegree (-2*((q:ℚ)+1)) := by
  rcases oddOrders (FiniteField.isPrimePow_card F)
      (FiniteField.odd_card_of_char_ne_two hF) hq with u|w|t
  · exact Uniform.Incidence.paired_large g.intersections hF (by omega)
  · exact Uniform.Incidence.paired_large g.intersections hF (by omega)
  · rcases t with e|e
    · exact Table.Odd.atDegree (Uniform.Incidence.realization g.intersections hF)
        (PairedMap.Transport.result (ZMod.ringEquivOfPrime F (by decide : Nat.Prime 13) e).symm
          (Table.Count.P13.result (loops13 ⟨Table.Residual.assemble13 s.cases13 Table.Residual.One13.all,
            Table.Endpoint.Q13.separation (fun X _ => Table.Squares13.squares X)⟩)))
    · exact Table.Odd.atDegree (Uniform.Incidence.realization g.intersections hF)
        (PairedMap.Transport.result (ZMod.ringEquivOfPrime F (by decide : Nat.Prime 11) e).symm
          (Table.Count.P11.result (loops11 ⟨Table.Residual.assemble11 s.cases11,
            Table.Endpoint.Q11.separation (fun X _ => Table.Squares11.squares X)⟩)))

/-- Geometric version on an arbitrary presentation of the field, with
exactly the same residual finite hypotheses as the numerical version. -/
theorem odd_map {K : Type} [Field K] [IsAlgClosed K]
    {X : Space} {g : PairedMap.SurfaceFacts X F} {ι : F →+* K}
    (R : PairedMap.MapFacts g.intersections ι) (hF : ringChar F ≠ 2)
    (hq : 11 ≤ q) (s : PrimeTests) : PairedMap.Conclusion R :=
  PairedMap.theorem_1_2_prime R hF hq
    (loops11 ⟨Table.Residual.assemble11 s.cases11,
            Table.Endpoint.Q11.separation (fun X _ => Table.Squares11.squares X)⟩)
    (loops13 ⟨Table.Residual.assemble13 s.cases13 Table.Residual.One13.all,
            Table.Endpoint.Q13.separation (fun X _ => Table.Squares13.squares X)⟩)

theorem prime_degree {X : Space} {p : ℕ} [Fact p.Prime] (hp : 11 ≤ p)
    (g : PairedMap.SurfaceFacts X (ZMod p)) (s : PrimeTests) :
    X.AtDegree (-2*((p:ℚ)+1)) := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ringChar.eq (ZMod p) p]; omega
  simpa only [ZMod.card] using theorem_1_2 g hF (by rwa [ZMod.card]) s

theorem corollary_1_3 {M : ℕ → ℕ → Space} (g : SmallGeometry M) (c : SmallChecks)
    (paired : ∀ (p : ℕ) [Fact p.Prime], 11 ≤ p →
      PairedMap.SurfaceFacts (M p (2*(p+1))) (ZMod p))
    (check : PrimeTests) :
    Bound M 2 33 ∧ Bound M 3 28 ∧ Bound M 5 40 ∧ Bound M 7 17 ∧
    ∀ p : ℕ, p.Prime → 11 ≤ p → Bound M p (2*(p+1)) := by
  obtain ⟨a,b,d,e⟩ := theorem_1_1 g c
  refine corollary M a b d e ?_
  intro p pp hp
  let _ : Fact p.Prime := ⟨pp⟩
  exact prime_degree hp (paired p hp) check

/-- The same numerical conclusion holds without any of the large finite
searches if one allows more marks at four primes. These are just the
individual split and surface rules in the corresponding characteristics. -/
structure BasicGeometry (M : ℕ → ℕ → Space) where
  two : Two.SurfaceFacts (M 2 33)
  seven : Seven.Geometry.SurfaceFacts (M 7 17)
  paired : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F],
    ringChar F = p → p ≠ 2 → 17 ≤ Fintype.card F →
    PairedMap.SurfaceFacts (M p (2 * (Fintype.card F + 1))) F

noncomputable def rules {M : ℕ → ℕ → Space} (g : BasicGeometry M) : GeometricRules M where
  two := Two.geometric g.two
  seven := Seven.Geometry.geometric g.seven
  paired := fun p _ K _ _ _ e h t => (g.paired p K e h t).intersections

theorem failure {M : ℕ → ℕ → Space} (g : BasicGeometry M) (p : ℕ) (hp : p.Prime) :
    Fails M p (certifiedSize p) ∧ Bound M p (certifiedSize p) :=
  allPrimes M (rules g) p hp

theorem failure_above {M : ℕ → ℕ → Space} (g : BasicGeometry M) (p : ℕ) (hp : p.Prime)
    (forget : ∀ n, 4 ≤ n → (M p n).Forget (M p (n+1)))
    {n : ℕ} (h : certifiedSize p ≤ n) : Fails M p n :=
  everyLargerSize M (rules g) p hp forget h

#print axioms odd_map
#print axioms failure
#print axioms failure_above
#print axioms corollary_1_3

end Paper
end FP
