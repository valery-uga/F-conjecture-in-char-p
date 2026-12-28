import TableResidual11
/-! A mixed strict square prevents an additive split of the cube.
A spanning tree of strict interactions rules out every split. -/
namespace FP.Table.Residual
open Uniform Ties Loop.Global
variable {α : Type} [Fintype α] [DecidableEq α] {h : Mask α → ℤ}

def add (U : Mask α) (x : α) : Mask α := fun i => U i || decide (i = x)
def additive (h : Mask α → ℤ) (A R B : Mask α) :=
  h (join A R) + h A = h (join A B) + h (join A (minus R B))
def Atomic (h : Mask α → ℤ) (A R : Mask α) :=
  ∀ B, sub B R → additive h A R B → B = (fun _ => false) ∨ B = R

theorem restriction (sq : ∀ X, Squares h X)
    {A R B : Mask α} (hb : sub B R) (eq : additive h A R B) (S : Mask α) (hs : sub S R) :
    h (join A S) + h A = h (join A (meet S B)) + h (join A (minus S B)) := by
  have he (T : Mask α) (ht : sub T R) : join T (minus R T) = R := by
    funext i
    exact (show ∀ t r : Bool, (t → r) → (t || (r && !t)) = r by decide) _ _ (ht i)
  have step := increments h sq A B (minus R B) (meet S B) (minus S B)
    (by intro i;cases h₁ : B i <;> simp [minus,h₁])
    (fun i hi => ((Bool.and_eq_true _ _).mp hi).2)
    (fun i hi => (Bool.and_eq_true _ _).mpr ⟨hs i ((Bool.and_eq_true _ _).mp hi).1,
       ((Bool.and_eq_true _ _).mp hi).2⟩)
    (by rw [he B hb];exact eq)
  have ht : join (meet S B) (minus S B) = S := by
    funext i
    cases h₁ : S i <;> cases h₂ : B i <;> simp [meet,minus,join,h₁,h₂]
  rwa [ht] at step

def Edge (R S : Mask α) (x y : α) := ∀ i, S i = true ∨ i=x ∨ i=y → R i = true
instance (R S : Mask α) (x y : α) : Decidable (Edge R S x y) := by unfold Edge; infer_instance

theorem edge (sq : ∀ X, Squares h X) {A R B : Mask α}
    (hb : sub B R) (eq : additive h A R B) (S : Mask α) (x y : α)
    (valid : Edge R S x y)
    {a b c d : ℤ}
    (ha : h (join A S) = a) (hx : h (join A (add S x)) = b)
    (hy : h (join A (add S y)) = c) (hd : h (join A (add (add S x) y)) = d)
    (strict : a+d < b+c) : B x = B y := by
  have cut := restriction sq hb eq
  have p := cut S (fun i hi => valid i (.inl hi))
  have q := cut (add S x) (by intro i; simp [add];exact fun hi => valid i (hi.imp_right Or.inl))
  have r := cut (add S y) (by intro i; simp [add];exact fun hi => valid i (hi.imp_right Or.inr))
  have s := cut (add (add S x) y) (by intro i; simp [add,or_assoc];exact valid i)
  have proje (T : Mask α) (z : α) : meet (add T z) B =
      if B z then add (meet T B) z else meet T B := by
    funext i
    by_cases hi : i = z <;> cases he : B z <;> simp [meet,add,he,hi]
  have projn (T : Mask α) (z : α) : minus (add T z) B =
      if B z then minus T B else add (minus T B) z := by
    funext i
    by_cases hi : i = z <;> cases he : B z <;> simp [minus,add,he,hi]
  cases he : B x <;> cases hf : B y <;> first
    | rfl
    | simp only [proje,projn,he,hf,Bool.false_eq_true,↓reduceIte] at q r s; omega

omit [DecidableEq α] [Fintype α] in
theorem constancy {R B : Mask α} (hb : sub B R) (b : Bool) (h : ∀ x, R x → B x = b) :
    B = (fun _ => false) ∨ B = R := by
  cases b
  · left;funext x
    cases hh : B x
    · rfl
    · exact hh.symm.trans (h x (hb x hh))
  · right;funext x
    cases hx : R x <;> cases hy : B x <;> first
      | rfl
      | exact (hb x hy).symm.trans hx
      | exact hy.symm.trans (h x hx)

end FP.Table.Residual
