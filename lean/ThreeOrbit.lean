import ThreeGroup

/-!
A key is a translated finite mask. Using any deterministic translation
to compute a key is safe. The proof needs precisely assignment consistency
and reachability of every key used. In verify.cpp these are checked by
expanding all group images and scanning the compressed table.
-/
noncomputable section
namespace FP.Three

open Descent Rank.Cubic
open scoped symmDiff

def key (shift : S → F) (X : S) := act (translate (shift X)) X

structure Lookup where
  shift : S → F
  id : S → I
  assigned : ∀ i g, id (key shift (act g (rep i))) = i
  covered : ∀ X, (27 : V) ∉ X → ∃ i g, key shift X = key shift (act g (rep i))

def finiteSide (X : S) : S := if (27 : V) ∈ X then Xᶜ else X

@[simp] theorem finiteSide_omits (X : S) : (27 : V) ∉ finiteSide X := by
  unfold finiteSide
  split <;> simp_all

theorem finiteSide_eq {X : S} (a : (27 : V) ∉ X) : finiteSide X = X := if_neg a

theorem finiteSide_compl (X : S) : finiteSide Xᶜ = finiteSide X := by
  by_cases a : (27 : V) ∈ X <;> simp [finiteSide,a]

theorem finiteSide_act (g : G) (X : S) : finiteSide (act g X) = act g (finiteSide X) := by
  by_cases a : (27 : V) ∈ X <;> simp [finiteSide,a,act_compl]

namespace Lookup
variable (T : Lookup)

def index (X : S) : I := T.id (key T.shift (finiteSide X))
def h (X : S) : ℤ := price (T.index X)

theorem index_act_rep (g : G) (i : I) : T.index (act g (rep i)) = i := by
  rw [index, finiteSide_act, finiteSide_eq (exterior_free i), T.assigned]

theorem index_rep (i : I) : T.index (rep i) = i := by simpa only [act_one] using T.index_act_rep one i

theorem price_rep (i : I) : T.h (rep i) = price i := by rw [h, index_rep]

theorem representation (X : S) : ∃ g, act g (rep (T.index X)) = finiteSide X := by
  obtain ⟨i,g,e⟩ := T.covered _ (finiteSide_omits X)
  have ix : T.index X = i := by rw [index, e, T.assigned]
  rw [ix]
  let a := T.shift (finiteSide X)
  let b := T.shift (act g (rep i))
  obtain ⟨j, hj⟩ := act_mul (translate b) g
  obtain ⟨k, hk⟩ := act_mul (translate (-a)) j
  refine ⟨k, ?_⟩
  rw [hk, hj]
  change act (translate (-a)) (key T.shift (act g (rep i))) = _
  rw [← e]
  exact untranslate a _

theorem invariant (g : G) (X : S) : T.h (act g X) = T.h X := by
  obtain ⟨j, hj⟩ := T.representation X
  obtain ⟨k,hk⟩ := act_mul g j
  unfold h
  congr 1
  rw [index, finiteSide_act, ← hj, ← hk, T.assigned]

theorem symmetry (X : S) : T.h Xᶜ = T.h X := by simp only [h, index, finiteSide_compl]

theorem mass_finite (X : S) (a : (27 : V) ∉ X) : mass X = X.card * 373573210 := by
  have e : mass X = ∑ _i ∈ X, (373573210 : ℤ) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    exact if_neg (show i ≠ 27 from fun eq => a (eq ▸ hi))
  rw [e, Finset.sum_const, nsmul_eq_mul]

theorem mass_pair (X : S) : mass Xᶜ + mass X = Descent.W := by
  rw [← mass_univ]
  exact Finset.sum_sdiff (Finset.subset_univ X)

theorem bounds (X : S) : 0 ≤ T.h X ∧ T.h X ≤ mass X := by
  obtain ⟨g,hg⟩ := T.representation X
  have size : (rep (T.index X)).card = (finiteSide X).card := by rw [← hg, act_card]
  have e := price_bounds (T.index X)
  rw [size, ← mass_finite _ (finiteSide_omits X)] at e
  unfold h
  by_cases a : (27 : V) ∈ X
  · rw [finiteSide, if_pos a] at e
    have := mass_pair X
    omega
  · rw [finiteSide_eq a] at e
    omega

theorem finite_envelope (X : S) (a : (27 : V) ∉ X) :
    lo X.card ≤ T.h X ∧ T.h X ≤ hi X.card := by
  obtain ⟨g, hg⟩ := T.representation X
  rw [finiteSide_eq a] at hg
  have size := congrArg Finset.card hg
  rw [act_card] at size
  simpa only [size,h] using envelope (T.index X)

theorem center_act (X : S) (g : G) : Center T.h (act g X) ↔ Center T.h X := by
  constructor
  · intro h i
    have e := h (perm g i)
    rwa [← act_toggle, T.invariant, T.invariant, act_weight] at e
  · intro h i
    obtain ⟨j, rfl⟩ := (perm g).surjective i
    rw [← act_toggle, T.invariant, T.invariant, act_weight]
    exact h j

theorem center_compl (X : S) : Center T.h Xᶜ ↔ Center T.h X := by
  have eq (i : V) : toggle Xᶜ i = (toggle X i)ᶜ := by
    ext j; simp [toggle, Finset.mem_symmDiff]; tauto
  simp only [Center, eq, T.symmetry]

theorem loss_act (X Y : S) (g : G) : loss T.h (act g X) (act g Y) = loss T.h X Y := by
  have e : act g X ∆ act g Y = act g (X ∆ Y) := by
    ext; simp [Finset.mem_symmDiff, mem_act]
  unfold loss
  rw [e, show act g X ∩ act g Y = act g (X ∩ Y) from (Finset.map_inter X Y).symm,
    show act g X \ act g Y = act g (X \ Y) from (Finset.map_sdiff X Y).symm,
    show act g Y \ act g X = act g (Y \ X) from (Finset.map_sdiff Y X).symm,
    show act g X ∪ act g Y = act g (X ∪ Y) from (Finset.map_union X Y).symm]
  simp only [T.invariant]

theorem loss_compl (X Y : S) : loss T.h Xᶜ Y = loss T.h X Y := by
  unfold loss
  rw [show Xᶜ ∩ Y = Y \ X by ext; simp [and_comm],
      show Xᶜ \ Y = (X ∪ Y)ᶜ by ext; simp,
      show Y \ Xᶜ = X ∩ Y by ext; simp [and_comm],
      show Xᶜ ∪ Y = (X \ Y)ᶜ by ext; simp; tauto,
      show (Xᶜ ∆ Y) = (X ∆ Y)ᶜ by ext; simp [Finset.mem_symmDiff]; tauto,
      T.symmetry, T.symmetry, T.symmetry, T.symmetry]
  ring

end Lookup
end FP.Three
