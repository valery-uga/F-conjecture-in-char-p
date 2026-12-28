import TableResidualEdge
/-! Transport and classification of the intervals on which strictness is needed. -/
namespace FP.Table.Residual
open Uniform Uniform.Odd Ties Loop.Global
variable {α : Type} {h : Mask α → ℤ} {A R : Mask α}

theorem pull {σ : Perm α} (hm : ∀ X, h (move σ X) = h X)
    (ok : Atomic h (move σ A) (move σ R)) : Atomic h A R := by
  intro B hb he
  have eq : additive h (move σ A) (move σ R) (move σ B) := by
    change h (move σ (join A R)) + h (move σ A) =
      h (move σ (join A B)) + h (move σ (join A (minus R B)))
    rw [hm,hm,hm,hm]
    exact he
  rcases ok (move σ B) (move_sub σ hb) eq with he|he
  · exact Or.inl ((undo σ B).symm.trans (congrArg (move σ.symm) he))
  exact Or.inr ((undo σ B).symm.trans ((congrArg (move σ.symm) he).trans (undo σ R)))

def other (A R : Mask α) := opposite (join A R)
theorem reversed (sym : ∀ X, h (opposite X) = h X) (ha : Apart A R)
    (ok : Atomic h (other A R) R) : Atomic h A R := by
  intro B hb eq
  apply ok _ hb
  have hs : join (other A R) R = opposite A := by
    funext i
    exact (show ∀ a r : Bool, (a → r → False) → (!(a || r) || r) = !a by decide) _ _ (ha i)
  have h₁ : join (other A R) B = opposite (join A (minus R B)) := by
    funext i
    exact (show ∀ a b r : Bool, (a → r → False) → (b → r) →
      (!(a || r) || b) = !(a || (r && !b)) by decide) _ _ _ (ha i) (hb i)
  have h₂ : join (other A R) (minus R B) = opposite (join A B) := by
    funext i
    exact (show ∀ a b r : Bool, (a → r → False) → (b → r) →
      (!(a || r) || (r && !b)) = !(a || b) by decide) _ _ _ (ha i) (hb i)
  unfold additive at *
  rw [hs,h₁,h₂,other,sym,sym,sym,sym]
  omega

variable [Fintype α]

def Free (Z W R : Mask α) := minus (minus W Z) R

theorem choices {X Z W : Mask α} {l u : ℕ}
    (hs : sub A X) (hr : minus X A = R)
    (ha : countLabels (minus Z A) ≤ l) (hx : countLabels (minus X W) ≤ u)
    (he : countLabels (meet R Z) = l) (hf : countLabels (minus R W) = u)
    (unique : ∀ x y, Free Z W R x → Free Z W R y → x = y) :
    A = minus Z R ∨ A = minus W R := by
  subst R
  have hh := restricted (A:=A) (X:=X) (Z:=Z) (W:=W)
  have h₁ := strict_mono hh.1 (ha.trans_eq he.symm)
  have h₂ := strict_mono hh.2 (hx.trans_eq hf.symm)
  have pt (i : α) := And.intro (congrFun h₁ i) (congrFun h₂ i)
  have law : ∀ a x z w : Bool, (a → x) →
      (((x && !a) && z) = (z && !a) ∧ ((x && !a) && !w) = (x && !w)) →
      (a ≠ (z && !(x && !a)) → ((w && !z) && !(x && !a)) ∧ a) ∧
      (a ≠ (w && !(x && !a)) → ((w && !z) && !(x && !a)) ∧ ¬a) := by decide +kernel
  by_cases h : A = minus Z (minus X A)
  · exact Or.inl h
  right
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hl := (law (A i) (X i) (Z i) (W i) (hs i) (pt i)).1 hi
  funext j
  by_contra hj
  have hk := (law (A j) (X j) (Z j) (W j) (hs j) (pt j)).2 hj
  exact hk.2 (unique i j hl.1 hk.1 ▸ hl.2)

omit [Fintype α] in
theorem apart_diff {X : Mask α} (hr : minus X A = R) : Apart A R := by
  subst R
  intro i hi
  simp [minus,hi]

end FP.Table.Residual
