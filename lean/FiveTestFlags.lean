import FiveTestBounds
import Mathlib.Data.Finset.Lattice.Fold

/-! A flag can be tested against either orientation of a block,
either of the two centers, or a constant. Combining the two pair
inequalities gives a sharper bound for the triple scan. -/
namespace FP.Five.Test
open Centers Finset
variable {x y : Set V} {a b r : ℤ}

noncomputable def near (s t : Set V) := min (dist s t) (dist s tᶜ)
noncomputable def cheap (x y : Set V) (a b : ℤ) (s : Set V) :=
  min (min (wt s) (wt sᶜ))
    (min (min (a + near s x) (b + near s y))
      (univ.inf' Finset.univ_nonempty (fun i : L => 14053 + near s (block i))))

theorem to_near (s : Set V) (hx : h x ≤ a) : h s ≤ a + near s x := by
  have m := lip s x
  have n := lip s xᶜ
  rw [symm] at n
  unfold near
  omega

theorem to_cheap (hx : h x ≤ a) (hy : h y ≤ b) (s : Set V) :
    h s ≤ cheap x y a b s := by
  refine le_min (le_min (cap _) ((symm s).symm.le.trans (cap _)))
    (le_min (le_min (to_near s hx) (to_near s hy)) ?_)
  apply Finset.le_inf'
  intro i _
  exact to_near s ((block_value i).trans_le (light_blocks i).1)

noncomputable def twoBound (x y : Set V) (a b : ℤ) :=
  cheap x y a b (x ∩ y) + cheap x y a b (x ∪ y)ᶜ

theorem to_two (hx : h x ≤ a) (hy : h y ≤ b) :
    h (x ∩ y) + h (x ∪ y) ≤ twoBound x y a b := by
  exact add_le_add (to_cheap hx hy _) ((symm _).symm.le.trans (to_cheap hx hy _))

noncomputable def fourBound (x y : Set V) (a b : ℤ) :=
  min (a+b) (twoBound x y a b) +
  min (a+b) (cheap x y a b (x \ y) + cheap x y a b (y \ x))

theorem to_four (hx : h x ≤ a) (hy : h y ≤ b)
    (p : h (x ∩ y) + h (x ∪ y) ≤ a+b)
    (q : h (x ∩ yᶜ) + h (x ∪ yᶜ) ≤ a+b) :
    flags h x y ≤ fourBound x y a b := by
  have f : x ∩ yᶜ = x \ y := rfl
  have g : x ∪ yᶜ = (y \ x)ᶜ := by ext; simp; tauto
  rw [f,g,symm] at q
  have a₀ := le_min p (to_two hx hy)
  have b₀ := le_min q (add_le_add (to_cheap hx hy (x \ y)) (to_cheap hx hy (y \ x)))
  unfold flags fourBound
  omega

theorem bad_nonempty (v : Bad h x y) : x \ y ≠ ∅ := by
  intro e
  have t := Set.sdiff_eq_empty.mp e
  have z := cap ∅
  simp only [wt,weight,Set.notMem_empty,if_false,sum_const_zero] at z
  unfold Bad flags diff at v
  rw [e,Set.empty_union,Set.inter_eq_self_of_subset_left t,Set.union_eq_self_of_subset_left t] at v
  omega

def HardTriple (x y : Set V) (a b r : ℤ) : Prop :=
  x ∩ y ≠ ∅ ∧ x \ y ≠ ∅ ∧ y \ x ≠ ∅ ∧ (x ∪ y)ᶜ ≠ ∅ ∧
  r < dist x y ∧ r < 56212 - dist x y ∧ a+b+r < fourBound x y a b

theorem hard_triple (hx : h x ≤ a) (hy : h y ≤ b) (hd : h (diff x y) ≤ r)
    (p : h (x ∩ y) + h (x ∪ y) ≤ a+b)
    (q : h (x ∩ yᶜ) + h (x ∪ yᶜ) ≤ a+b)
    (bad : a+b+r < flags h x y) : HardTriple x y a b r := by
  have v : Bad h x y := by unfold Bad; omega
  have g := bad_nonempty (cost.flip v)
  have u : xᶜ \ y = (x ∪ y)ᶜ := by ext; simp
  rw [u] at g
  have i := bad_nonempty (cost.swap (cost.flip (cost.swap v)))
  have w : x \ yᶜ = x ∩ y := by ext; simp
  rw [w] at i
  refine ⟨i,bad_nonempty v,bad_nonempty (cost.swap v),g,?_,?_,bad.trans_le (to_four hx hy p q)⟩
  · have := cap (x \ y)
    have := cap (y \ x)
    have := (diff_size x y).1
    unfold flags at bad
    omega
  · have e₁ : x ∩ yᶜ = x \ y := rfl
    have e₂ : x ∪ yᶜ = (y \ x)ᶜ := by ext; simp; tauto
    rw [e₁,e₂,symm] at q
    have := pair_budget x y
    unfold flags at bad
    omega

end FP.Five.Test
