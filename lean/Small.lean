import Centers
import Seven
import Intersection
import Numerical

/-! Numerical specializations for §§4, 6 and 7. Data of a realization include
a divisor and a curve, the standard F-degree formula and its contact pairing.
The finite tests are explicit arguments to the theorems. -/
namespace FP.Small
open Numerical Centers

variable {α β : Type} [Fintype α] {X : Space} {c : Cost α β}

structure CenterPairing (X : Space) (c : Cost α β) where
  D : X.Divisor
  curve : X.Curve
  fFormula : ∀ F, X.IsF F → ∃ A B C D' : Set α,
    Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ D' = (A ∪ B ∪ C)ᶜ ∧
    X.degree D F = ((c.h (A ∪ B) + c.h (A ∪ C) + c.h (B ∪ C) -
      (c.h A + c.h B + c.h C + c.h D') : ℤ) : ℚ)

theorem on_centers (data : CenterPairing X c) (sides : c.Sides) :
    X.FNef data.D := by
  intro F hf
  obtain ⟨A,B,C,D,ab,ac,bc,hd,hf'⟩ := data.fFormula F hf
  rw [hf']
  exact_mod_cast sub_nonneg.mpr (c.four_flags sides A B C D ab ac bc hd)

/-- The table and contact inputs are kept explicit, including the star term. -/
theorem two (data : CenterPairing X c)
    (size : Fintype.card α = 33) (units : ∀ i, c.w i = 1)
    (pairs : c.PairTest) (test : c.CutoffTest 33)
    (blocks : Fin 32 → Set α) (groups : Fin 8 → Set α) (star : α)
    (b : ∀ i, c.h (blocks i) = 6) (g : ∀ i, c.h (groups i) = 4)
    (single : ∀ i, c.h {i} = 1)
    (contacts : X.degree data.D data.curve =
      ((∑ i, c.h (blocks i)) + 2*(∑ i, c.h (groups i)) -
       8*((∑ i, c.h {i})-c.h {star}) - 2*c.h {star} : ℤ)) :
    X.AtDegree (-2) := by
  refine ⟨data.D, data.curve, on_centers data (c.unit33 size units pairs test), ?_⟩
  rw [contacts]
  norm_num [b,g,single,size,Finset.sum_const]

theorem five (data : CenterPairing X c) (idx : β → ℕ)
    (pairs : c.PairTest) (triples : c.TripleTest idx)
    (blocks : Fin 48 → Set α) (remaining : Fin 4 → Set α)
    (full : Fin 14 → Set α) (partners : Fin 28 → α) (single : Fin 12 → α)
    (b : ∀ i, c.h (blocks i) = 14053) (r : ∀ i, c.h (remaining i) = 14029)
    (p : ∀ i, c.h (full i) = 2*1081) (s : ∀ i, c.h {single i} = 2*1081)
    (t : ∀ i, c.h {partners i} = 1081)
    (contacts : X.degree data.D data.curve =
      ((∑ i, c.h (blocks i)) + (∑ i, c.h (remaining i)) + 12*(∑ i, c.h (full i)) -
        25*(∑ i, c.h {partners i}) - 13*(∑ i, c.h {single i}) : ℤ)) :
    X.AtDegree (-96) := by
  refine ⟨data.D, data.curve, on_centers data (c.weighted pairs idx triples), ?_⟩
  rw [contacts]
  norm_num [b,r,p,s,t,Finset.sum_const]

open Seven in
theorem seven (test : FiniteCheck) (D : X.Divisor) (f : X.Curve)
    (flags : ∀ F, X.IsF F → ∃ I J K L, Partition I J K L ∧
      X.degree D F = (fDegree I J K L : ℚ))
    (contacts : X.degree D f =
      (3 * g Finset.univ - (∑ i, g (block i)) - 3 * (∑ j, g (pair j)) : ℤ)) :
    X.AtDegree (-1) := by
  refine ⟨D, f, ?_, ?_⟩
  · intro F hf
    obtain ⟨I,J,K,L,hp,eq⟩ := flags F hf
    rw [eq]
    exact_mod_cast all_F_curves test hp
  · rw [contacts, pullback_degree]
    norm_num

end FP.Small

