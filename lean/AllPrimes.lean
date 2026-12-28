import TwoRealization
import SevenGeometry
import IncidenceContacts
import Mathlib.FieldTheory.Finite.GaloisField

/-! Failure in every positive characteristic, without any external
enumeration hypothesis. At four primes the witnesses here have more marks
than the record examples of the manuscript. -/
namespace FP.Paper
open Numerical

def extensionDegree (p : ℕ) := if p = 3 then 3 else if p < 17 then 2 else 1

def certifiedSize (p : ℕ) :=
  if p = 2 then 33 else if p = 7 then 17 else 2*(p ^ extensionDegree p + 1)

theorem sizes :
    certifiedSize 2 = 33 ∧ certifiedSize 3 = 56 ∧ certifiedSize 5 = 52 ∧
    certifiedSize 7 = 17 ∧ certifiedSize 11 = 244 ∧ certifiedSize 13 = 340 := by decide

theorem largeSize {p : ℕ} (hp : 17 ≤ p) : certifiedSize p = 2*(p+1) := by
  simp [certifiedSize,extensionDegree,show p ≠ 2 by omega,show p ≠ 7 by omega,
    show p ≠ 3 by omega, Nat.not_lt.mpr hp]

variable (M : ℕ → ℕ → Space)

/-- Intersection rules are taken over the algebraic closure in each
characteristic, with the sections defined over the indicated subfields. -/
structure GeometricRules where
  two : Two.IntersectionFacts (M 2 33)
  seven : Seven.Geometry.IntersectionFacts (M 7 17)
  paired : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F],
    ringChar F = p → p ≠ 2 → 17 ≤ Fintype.card F →
    Uniform.Incidence.IntersectionFacts (M p (2 * (Fintype.card F + 1))) F

theorem extensionWitness (g : GeometricRules M) {p k : ℕ} (hp : Nat.Prime p)
    (hne : p ≠ 2) (hk : k ≠ 0) (h : 17 ≤ p^k) :
    (M p (2*(p^k + 1))).AtDegree (-2*((↑(p^k) : ℚ)+1)) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p k
  let : Fintype K := Fintype.ofFinite _
  have e : ringChar K = p := ringChar.eq K p
  have c : Fintype.card K = p^k := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p k hk]
  have lower : 17 ≤ Fintype.card K := c.symm ▸ h
  have w := Uniform.Incidence.paired_large (g.paired p K e hne lower) (by omega) lower
  rwa [c] at w

theorem allWitnesses (g : GeometricRules M) (p : ℕ) (hp : Nat.Prime p) :
    4 ≤ certifiedSize p ∧ ∃ t : ℚ, t < 0 ∧ (M p (certifiedSize p)).AtDegree t := by
  by_cases h2 : p = 2
  · subst p
    exact ⟨by decide, -2, by decide, Two.two g.two⟩
  by_cases h7 : p = 7
  · subst p
    exact ⟨by decide, -1, by decide, Seven.Geometry.seven g.seven⟩
  have h : 17 ≤ p^extensionDegree p := by
    have := hp.two_le
    by_cases h3 : p = 3
    · subst p
      decide
    by_cases h4 : p = 4
    · subst p
      exact False.elim ((by decide : ¬ Nat.Prime 4) hp)
    simp only [extensionDegree,if_neg h3]
    split
    · exact le_trans (by decide : 17 ≤ 5^2) (Nat.pow_le_pow_left (by omega) _)
    · rw [pow_one]
      omega
  have hk : extensionDegree p ≠ 0 := by unfold extensionDegree; split_ifs <;> decide
  rw [certifiedSize,if_neg h2,if_neg h7]
  refine ⟨by omega, _, ?_, extensionWitness M g hp h2 hk h⟩
  linarith [Nat.cast_nonneg (α := ℚ) (p^extensionDegree p)]

theorem allPrimes (g : GeometricRules M) (p : ℕ) (hp : Nat.Prime p) :
    Fails M p (certifiedSize p) ∧ Bound M p (certifiedSize p) := by
  obtain ⟨h,t,ht,w⟩ := allWitnesses M g p hp
  exact ⟨⟨h, (M p _).fails w ht⟩,bound M h w ht⟩

theorem more {p n : ℕ} (forget : ∀ m, n ≤ m → (M p m).Forget (M p (m+1)))
    {t : ℚ} (w : (M p n).AtDegree t) {m : ℕ} (hm : n ≤ m) :
    (M p m).AtDegree t := by
  induction hm with
  | refl => exact w
  | step h ih => exact Space.moreMarks _ _ (forget _ h) ih

theorem everyLargerSize (g : GeometricRules M) (p : ℕ) (hp : p.Prime)
    (forget : ∀ n, 4 ≤ n → (M p n).Forget (M p (n+1)))
    {n : ℕ} (h : certifiedSize p ≤ n) : Fails M p n := by
  obtain ⟨hn,t,ht,w⟩ := allWitnesses M g p hp
  exact ⟨hn.trans h, (M p n).fails (more M (fun m hm => forget m (hn.trans hm)) w h) ht⟩

#print axioms allPrimes
#print axioms everyLargerSize
end FP.Paper
