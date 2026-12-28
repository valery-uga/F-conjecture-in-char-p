import TableLoopGlobal

/-!
# Two corner equalities imply the different-direction test

For a submodular function the submodularity gap of two disjoint
increments over a fixed base is nonnegative and increases as either
increment grows. Therefore for each pair of centers, the largest pair
of increments suffices on each of the two cubes.
-/
namespace FP.Table.Loop.Global
open Uniform Ties
variable {α : Type} [Fintype α] [DecidableEq α]
variable (h : Mask α → ℤ)

def Endpoints (Z W : Mask α) :=
  let P := minus Z W
  let Q := minus W Z
  let R := meet Z W
  h (join P Q) = h P + h Q ∧
    h (join R (join P Q)) + h R = h (join R P) + h (join R Q)

private theorem bits : ∀ r p q u v : Bool, (p && q) = false → (u → p) → (v → q) →
    ((r || u) || (r || v)) = (r || (u || v)) ∧
    ((r || u) && (r || v)) = r ∧
    ((r || p) || (r || (u || v))) = (r || (p || v)) ∧
    ((r || p) && (r || (u || v))) = (r || u) ∧
    ((r || (p || v)) || (r || q)) = (r || (p || q)) ∧
    ((r || (p || v)) && (r || q)) = (r || v) := by
  decide +kernel

theorem increments (sq : ∀ X, Squares h X) (R P Q U V : Mask α)
    (dis : ∀ x, (P x && Q x) = false) (hu : sub U P) (hv : sub V Q)
    (top : h (join R (join P Q)) + h R = h (join R P) + h (join R Q)) :
    h (join R (join U V)) + h R = h (join R U) + h (join R V) := by
  have pt (x) := bits (R x) _ _ _ _ (dis x) (hu x) (hv x)
  have a := two_parts h sq (join R U) (join R V)
  have b := two_parts h sq (join R P) (join R (join U V))
  have c := two_parts h sq (join R (join P V)) (join R Q)
  rw [show join (join R U) (join R V) = join R (join U V) from funext fun x => (pt x).1,
    show meet (join R U) (join R V) = R from funext fun x => (pt x).2.1] at a
  rw [show join (join R P) (join R (join U V)) = join R (join P V)
       from funext fun x => (pt x).2.2.1,
    show meet (join R P) (join R (join U V)) = join R U
       from funext fun x => (pt x).2.2.2.1] at b
  rw [show join (join R (join P V)) (join R Q) = join R (join P Q)
       from funext fun x => (pt x).2.2.2.2.1,
    show meet (join R (join P V)) (join R Q) = join R V
       from funext fun x => (pt x).2.2.2.2.2] at c
  omega

theorem separated (sq : ∀ X, Squares h X) (h0 : h (fun _ => false) = 0)
    {Z W : Mask α} (top : Endpoints h Z W) : Separated h Z W := by
  intro U hu V hv
  have dis (x : α) : (minus Z W x && minus W Z x) = false := by
    cases hz : Z x <;> cases hw : W x <;> simp [minus,hz,hw]
  have zero (X : Mask α) : join (fun _ => false) X = X := by
    funext x
    simp [join]
  refine ⟨?_,increments h sq _ _ _ _ _ dis hu hv top.2⟩
  have he := increments h sq (fun _ => false) _ _ _ _ dis hu hv
    (by simpa only [zero,h0,add_zero] using top.1)
  simpa only [zero,h0,add_zero] using he

theorem corners {o : Packing α} {s : System α} {e : Metric α}
    {t : Metric.Correction α} (sym : s.Symmetry e t)
    (steps : ∀ X, (Leader o s.G X ∨ Leader o s.G (opposite X)) → Squares (e.h t) X)
    (h0 : e.h t (fun _ => false) = 0)
    (top : ∀ i j l, Endpoints (e.h t) (s.N i) (s.P j l)) :
    ∀ i j l, Separated (e.h t) (s.N i) (s.P j l) :=
  fun i j l => separated _ (squares_global sym steps) h0 (top i j l)

#print axioms corners
end FP.Table.Loop.Global
