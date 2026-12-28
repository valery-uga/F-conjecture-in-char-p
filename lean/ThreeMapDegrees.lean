import ThreeMapSurface

/-! Compute the Ψ and boundary degrees of the §5 curve from the ordinary
node and section self-intersection rules on a stable marked surface. -/
noncomputable section
namespace FP.Three
open Descent Finset Numerical

def boundary (A : S) : Height := fun B => if B = A ∨ Bᶜ = A then 1 else 0
def psi (i : V) : Height := fun B => -boundary {i} B

theorem boundary_symmetric (A B : S) : boundary A Bᶜ = boundary A B := by
  simp only [boundary,compl_compl,or_comm]

theorem psi_symmetric (i : V) (B : S) : psi i Bᶜ = psi i B := by
  rw [psi,psi,boundary_symmetric]

/-- Standard geometric rules. The indexing of each split uses the side
omitting the distinguished mark. The two cotangent rules use the initial
self-intersections d and −d, and the unit decrease at each blow-up.
All the surface rules apply to arbitrary degree and arbitrary polynomials
satisfying the chart and stability conditions. -/
structure IntersectionFacts (M : Space) where
  divisor : Height → M.Divisor
  family : ∀ (d : ℕ) (f : Sections), StableSurface d f → M.Curve
  flags : ∀ F, M.IsF F → ∃ A B C : S,
    Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
    A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧ (A ∪ B ∪ C)ᶜ.Nonempty ∧
    ∀ g : Height, (∀ T, g Tᶜ = g T) →
      M.degree (divisor g) F =
        ((g (A ∪ B) + g (A ∪ C) + g (B ∪ C) - g A - g B - g C - g (A ∪ B ∪ C)ᶜ : ℤ) : ℚ)
  linear : ∀ (g : Height), (∀ T, g Tᶜ = g T) → ∀ γ,
    M.degree (divisor g) γ =
      (∑ A ∈ splits, M.degree (divisor (boundary A)) γ * (g A : ℚ)) -
      (∑ i, M.degree (divisor (psi i)) γ * (g {i} : ℚ))
  node : ∀ d f (h : StableSurface d f), ∀ A ∈ splits,
    M.degree (divisor (boundary A)) (family d f h) =
      ∑ p ∈ centers f, if marked f p = A then 1 else 0
  finite : ∀ d f (h : StableSurface d f), ∀ i,
    M.degree (divisor (psi (labels i))) (family d f h) =
      (∑ p ∈ centers f, if labels i ∈ marked f p then 1 else 0) - d
  star : ∀ d f (h : StableSurface d f), M.degree (divisor (psi 27)) (family d f h) = d

variable {M : Space} (G : IntersectionFacts M)

def curve : M.Curve := G.family 12 sections (stable simple)

theorem in_splits (a : K × Bool) : marked sections (point a) ∈ splits := by
  apply (stable simple).split
  rw [all_centers]
  exact mem_image_of_mem _ (mem_univ a)

theorem delta_block (a : K × Bool) :
    M.degree (G.divisor (boundary (marked sections (point a)))) (curve G) = 1 := by
  rw [curve,G.node _ _ _ _ (in_splits a),all_centers,sum_image point_injective.injOn]
  have eq (b : K × Bool) : marked sections (point b) = marked sections (point a) ↔ b = a :=
    marked_injective.eq_iff
  simp only [eq,Fintype.sum_ite_eq']

theorem delta_other (A : S) (ha : A ∈ splits) (h : ∀ a, marked sections (point a) ≠ A) :
    M.degree (G.divisor (boundary A)) (curve G) = 0 := by
  rw [curve,G.node _ _ _ _ ha,all_centers,sum_image point_injective.injOn]
  simp [h]

theorem finite_psi (i : K) : M.degree (G.divisor (psi (labels i))) (curve G) = 14 := by
  rw [curve,G.finite]
  have h := congrArg (Int.cast : ℤ → ℚ) (degree_count i)
  push_cast at h
  rw [h]
  norm_num

theorem star_psi : M.degree (G.divisor (psi 27)) (curve G) = 12 := by
  rw [curve,G.star]
  norm_num

theorem all_psi (i : V) :
    M.degree (G.divisor (psi i)) (curve G) = (((if i = 27 then 12 else 14) : ℤ) : ℚ) := by
  rcases cases_label i with rfl|⟨i,rfl⟩
  · simp [star_psi]
  · rw [if_neg (encode_ne i)]
    norm_num
    exact finite_psi G i

theorem boundary_sum (g : Height) :
    (∑ A ∈ splits, M.degree (G.divisor (boundary A)) (curve G) * (g A : ℚ)) =
    ∑ p ∈ centers sections, (g (marked sections p) : ℚ) := by
  calc
    _ = ∑ A ∈ splits, (∑ p ∈ centers sections, if marked sections p = A then (1 : ℚ) else 0) *
        (g A : ℚ) := by
      apply sum_congr rfl
      intro A hA
      rw [curve,G.node _ _ _ _ hA]
    _ = _ := by
      simp only [sum_mul,ite_mul,one_mul,zero_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      rw [Finset.sum_ite_eq,if_pos ((stable simple).split p hp)]

theorem enumerate (pairs : Fin 54 ≃ K × Bool) (g : Height) :
    (∑ p ∈ centers sections, (g (marked sections p) : ℚ)) =
      ((∑ t, g (indexedBlock labels pairs t) : ℤ) : ℚ) := by
  rw [all_centers,sum_image point_injective.injOn,Int.cast_sum]
  symm
  apply Fintype.sum_equiv pairs
  intro t
  rw [marked_point]
  rfl

/-- These are exactly the two intersection formulas used in the descent
argument, now obtained for the explicit 27 sections and their infinity mark. -/
def realization (pairs : Fin 54 ≃ K × Bool) : Intersections M (indexedBlock labels pairs) where
  D := G.divisor
  f := curve G
  exterior t := by
    have h := no_star sections (point (pairs t))
    rw [marked_point] at h
    exact h
  flags := G.flags
  contacts g hs := by
    rw [G.linear g hs,boundary_sum,enumerate pairs,Int.cast_sub,Int.cast_sum]
    simp only [all_psi,Int.cast_sum,Int.cast_mul]

#print axioms realization
end FP.Three
