import PairedMapPrime

/-! Integral coefficients and negative degrees of both exceptional tables.
These statements use no representative inequality tests. -/
namespace FP.Table.Prime
open Numerical Blocks Final Digits Lookup
variable {X : Space} {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "q" => Fintype.card F

theorem integral_degree (G : PairedMap.SurfaceFacts X F) (hF : ringChar F ≠ 2)
    (hq : 7 ≤ q) (t : Metric.Correction (Label F)) (ht : Odd.Entries t) :
    let h := (Odd.metric hF hq).divisor t
    Surface.Sym h ∧ (∀ S, ∃ n : ℤ, h S = (n:ℚ)) ∧
    X.degree (G.system.divisor h) G.curve = -2*((q:ℚ)+1) := by
  let e := Odd.metric hF hq
  have sym := e.divisor_symm t
  exact ⟨PairedMap.sym sym,e.integral t,((Uniform.Incidence.realization
    G.intersections hF).curve _ sym).trans (Odd.degree hF hq t ht)⟩

section
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
theorem entries11 : Odd.Entries (table11 (bits 11)) := by
  have e := five (bits 11) odd11 initial coeff11 first11 3365 block11 Count.P11.blockRank
  exact ⟨Lookup.small (bits 11) coeff11 odd11 e,block_lookup (bits 11) coeff11 e⟩

theorem degree11 (G : PairedMap.SurfaceFacts X (ZMod 11)) :
    let h := (Odd.metric odd11 (by rw [order11];decide)).divisor (table11 (bits 11))
    Surface.Sym h ∧ (∀ S, ∃ n : ℤ, h S = (n:ℚ)) ∧
    X.degree (G.system.divisor h) G.curve = -24 := by
  have a := integral_degree G odd11 (by rw [order11];decide) _ entries11
  have b : -2*((Fintype.card (ZMod 11) : ℚ)+1) = -24 := by rw [order11]; norm_num
  exact ⟨a.1,a.2.1,a.2.2.trans b⟩

#print axioms degree11
end

section
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
theorem entries13 : Odd.Entries (table13 (bits 13)) := by
  have e := five (bits 13) odd13 initial coeff13 first13 31726 block13 Count.P13.blockRank
  exact ⟨Lookup.small (bits 13) coeff13 odd13 e,block_lookup (bits 13) coeff13 e⟩

theorem degree13 (G : PairedMap.SurfaceFacts X (ZMod 13)) :
    let h := (Odd.metric odd13 (by rw [order13];decide)).divisor (table13 (bits 13))
    Surface.Sym h ∧ (∀ S, ∃ n : ℤ, h S = (n:ℚ)) ∧
    X.degree (G.system.divisor h) G.curve = -28 := by
  have a := integral_degree G odd13 (by rw [order13];decide) _ entries13
  have b : -2*((Fintype.card (ZMod 13) : ℚ)+1) = -28 := by rw [order13]; norm_num
  exact ⟨a.1,a.2.1,a.2.2.trans b⟩

#print axioms degree13
end
end FP.Table.Prime
