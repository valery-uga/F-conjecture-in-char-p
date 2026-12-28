import Asymptotic
import Numerical

/-! The implications below display the remaining geometric and combinatorial
inputs. They do not assert that the computational premises were checked in Lean. -/
namespace FP.Conclusions
open Numerical Asymptotic Finset

theorem odd_construction (X : Space) {q : ℕ} (pp : IsPrimePow q)
    (odd : q % 2 = 1) (lo : 11 ≤ q)
    (uniform : (q > 25 ∨ q = 19 ∨ q = 23) → X.AtDegree (-2*((q:ℚ)+1)))
    (weighted : (q = 25 ∨ q = 17) → X.AtDegree (-2*((q:ℚ)+1)))
    (tables : (q = 13 ∨ q = 11) → X.AtDegree (-2*((q:ℚ)+1))) :
    ¬ X.FConjecture := by
  apply X.fails (t := -2*((q:ℚ)+1))
  · rcases oddOrders pp odd lo with u|w|t
    · exact uniform u
    · exact weighted w
    · exact tables t
  · linarith [Nat.cast_nonneg (α := ℚ) q]

/-- The contact data include the F-nefness requirement on the height.
There is no hypothesis on the sign of the degree. -/
structure ContactData (X : Space) (q r : ℕ) where
  D : X.Divisor
  curve : X.Curve
  nefOnF : X.FNef D
  index : Type
  contacts : Finset index
  blocks : Finset index
  loss : index → ℝ
  formula : (X.degree D curve : ℝ) = 2*((q:ℝ)-1) + ∑ i ∈ contacts, loss i
  subset : blocks ⊆ contacts
  number : 2*r ≤ blocks.card
  ordinary : ∀ i ∈ contacts, loss i ≤ 0
  center : ∀ i ∈ blocks, loss i ≤ 1-θ-2

theorem log_bound (M : ℕ → ℕ → Space) {α ι Z : Type} [DecidableEq α]
    {p : ℕ} (large : 140000000 ≤ (p:ℝ))
    {S : Finset α} {G : Finset ι} {I : ℕ → Finset ι} {E : ι → Finset (Finset α)}
    (tests : Tests S p G I E) (eligible : Finset α → Finset Z)
    (size : ∀ T ∈ S.powersetCard (m p), (eligible T).card + m p = p+1)
    (drop : ι → Z)
    (realize : ∀ T ∈ S.powersetCard (m p), ∀ R ⊆ eligible T,
      (∀ i ∈ G, T ∉ E i) →
      (∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∀ i ∈ I j, drop i ∈ R → T ∉ E i) →
      ContactData (M p (2*m p)) p R.card) :
    Bound M p (2*m p) ∧
      |2 * (m p : ℝ) - 4 / β^2 * Real.log p| ≤ 4 / β^2 * Real.log 420 + 2 := by
  obtain ⟨T, ht, R, hr, sign, good, _, neg⟩ := selection_and_degree large tests eligible size drop
  let data := realize T ht R hr sign good
  have lt := neg data.contacts data.blocks data.loss data.subset data.number data.ordinary data.center
  rw [← data.formula] at lt
  have hq := m_eight large
  exact ⟨bound M (by omega) ⟨data.D, data.curve, data.nefOnF, rfl⟩
    (by exact_mod_cast lt), log_remainder large⟩


/-- In §8.4 the maximum correction on any one split is M/3. Only the
equal-cost partitions require looking up the actual corrections. -/
theorem table_comparison (M cp cf gp gf : ℤ) (positive : 0 < M)
    (costs : cf ≤ cp) (pair_cap : gp ≤ M) (flag_min : 0 ≤ gf)
    (equal_tests : cf = cp → gp ≤ gf) :
    M*cf-gf ≤ M*cp-gp := by
  rcases costs.eq_or_lt with same|strict
  · rw [same]
    exact sub_le_sub_left (equal_tests same) _
  have step := mul_le_mul_of_nonneg_left (show cf+1 ≤ cp by omega) positive.le
  rw [mul_add, mul_one] at step
  omega

/-- The expression in case (d) of the §8.4 enumeration. -/
def occupancy (k : ℕ) := 3^k-2^k
def differentChecks (k : ℕ) :=
  4*(occupancy k ^ 2 + occupancy (k-1) * occupancy (k+1))

theorem table_counts : differentChecks 6 = 3506696 ∧ differentChecks 7 = 33729224 := by
  decide

end FP.Conclusions

