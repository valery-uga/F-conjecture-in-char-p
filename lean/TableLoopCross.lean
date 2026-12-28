import TableOrbit

/-!
# A smaller test for the different-direction family in §8.4

For P=Z\W, Q=W\Z and R=Z∩W, it suffices to test additivity across
P and Q on the two cubes based at ∅ and R. Each cube has 2^(2k)
entries. These are sufficient equations, not hypotheses on the signs
of the original F-inequalities.
-/
namespace FP.Table.Loop
open Uniform Ties

variable {α : Type} (h : Mask α → ℤ)

def Separated (Z W : Mask α) :=
  ∀ U, sub U (minus Z W) → ∀ V, sub V (minus W Z) →
    h (join U V) = h U + h V ∧
    h (join (meet Z W) (join U V)) + h (meet Z W) =
      h (join (meet Z W) U) + h (join (meet Z W) V)

private theorem bits : ∀ z w x y : Bool, (x → (z != w)) → (y → ((z != w) && !x)) →
    let ab := z != x
    let ac := w != y
    let ad := !(((z != w) && !x) != y)
    let a := ab && ac && ad
    let b := ab && !a
    let c := ac && !a
    let d := ad && !a
    let u := a && (z && !w)
    let v := a && (w && !z)
    (b → (z && !w)) ∧ (c → (w && !z)) ∧
    a = ((z && w) || (u || v)) ∧
    (a || b) = ((z && w) || ((u || b) || v)) ∧
    (a || c) = ((z && w) || (u || (v || c))) ∧
    (a || d) = !(b || c) ∧ d = !((z && w) || ((u || b) || (v || c))) := by
  decide +kernel

theorem cross (sym : ∀ I, h (opposite I) = h I)
    {Z W : Mask α} (sep : Separated h Z W) : CrossLoop h Z W := by
  intro X hx Y hy
  let R := meet Z W
  let ab := toggle Z X
  let ac := toggle W Y
  let ad := opposite (toggle (minus (toggle Z W) X) Y)
  let A := meet (meet ab ac) ad
  let B := minus ab A
  let C := minus ac A
  let D := minus ad A
  let U := meet A (minus Z W)
  let V := meet A (minus W Z)
  change Live A → Live B → Live C → Live D → check h A B C D
  intro _ _ _ _
  have pt (i : α) := bits (Z i) (W i) (X i) (Y i) (hx i) (hy i)
  have hb : sub B (minus Z W) := fun i => (pt i).1
  have hc : sub C (minus W Z) := fun i => (pt i).2.1
  have hu : sub U (minus Z W) := fun i hi => (Bool.and_eq_true _ _).mp hi |>.2
  have hv : sub V (minus W Z) := fun i hi => (Bool.and_eq_true _ _).mp hi |>.2
  have hub : sub (join U B) (minus Z W) := fun i hi =>
    ((Bool.or_eq_true _ _).mp hi).elim (hu i) (hb i)
  have hvc : sub (join V C) (minus W Z) := fun i hi =>
    ((Bool.or_eq_true _ _).mp hi).elim (hv i) (hc i)
  have ea : A = join R (join U V) := funext fun i => (pt i).2.2.1
  have eb : join A B = join R (join (join U B) V) := funext fun i => (pt i).2.2.2.1
  have ec : join A C = join R (join U (join V C)) := funext fun i => (pt i).2.2.2.2.1
  have ed : join A D = opposite (join B C) := funext fun i => (pt i).2.2.2.2.2.1
  have ef : D = opposite (join R (join (join U B) (join V C))) :=
    funext fun i => (pt i).2.2.2.2.2.2
  rw [check,eb,ec,ed,sym,(sep _ hb _ hc).1,ef,sym,ea]
  exact le_of_eq (by
    have e₁ := (sep _ hu _ hv).2
    have e₂ := (sep _ hub _ hv).2
    have e₃ := (sep _ hu _ hvc).2
    have e₄ := (sep _ hub _ hvc).2
    unfold R
    omega)

end FP.Table.Loop
