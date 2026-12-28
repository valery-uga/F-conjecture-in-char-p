import ThreeOrbit

/-!
The two elementary-square loops in error_bound. Finite pairs of removed
labels and mixed pairs involving the exterior label have different base
sizes. Complementing a square changes k to 26−k.
-/
noncomputable section
namespace FP.Three
open Descent
open scoped symmDiff

def sigma (k : ℕ) : ℤ := (([0,0,1,2,1,4,8,6,11,22,21,36,15,11,15,36,21,22,11,6,8,
  4,1,2,1,0,0] : List ℕ)[k]?.getD 0 : ℕ)

theorem sigma_nonneg (k : ℕ) : 0 ≤ sigma k := Int.natCast_nonneg _

theorem sigma_total : (∑ i ∈ Finset.range 27, sigma i) = 265 := by
  decide +kernel

theorem sigma_sym (k : ℕ) (hk : k ≤ 26) : sigma (26-k) = sigma k :=
  (by decide +kernel : ∀ i : Fin 27, sigma (26-i.val) = sigma i.val) ⟨k,by omega⟩

def face (h : Height) (X : S) (i j : V) :=
  h X + h ((X.erase i).erase j) - h (X.erase i) - h (X.erase j)

def other (X : S) := (insert (27 : V) X)ᶜ

/-- Residual finite tests on the imported representatives. The star
direction in the third test is written using the 27-bit complement. -/
structure Tests (T : Lookup) : Prop where
  lip : ∀ r i, price r ≤ T.h (toggle (rep r) i) + w i + 11
  finite : ∀ r i j, i ∈ rep r → j ∈ rep r → i < j →
    face T.h (rep r) i j ≤ sigma ((rep r).card-2)
  mixed : ∀ r i, i ∈ rep r →
    T.h ((rep r).erase i) + T.h (other (rep r)) - price r -
      T.h (other ((rep r).erase i)) ≤ sigma ((rep r).card-1)

/-- The smaller certificate used by the joint marginal estimate. -/
structure SquareTests (T : Lookup) : Prop where
  finite : ∀ r i j, i ∈ rep r → j ∈ rep r → i < j →
    face T.h (rep r) i j ≤ sigma ((rep r).card-2)
  mixed : ∀ r i, i ∈ rep r →
    T.h ((rep r).erase i) + T.h (other (rep r)) - price r -
      T.h (other ((rep r).erase i)) ≤ sigma ((rep r).card-1)

theorem Tests.squareTests {T : Lookup} (C : Tests T) : SquareTests T :=
  ⟨C.finite, C.mixed⟩

theorem face_swap (h : Height) (X : S) (i j : V) : face h X i j = face h X j i := by
  unfold face
  rw [Finset.erase_right_comm]
  ring

namespace Tests
variable {T : Lookup} (C : Tests T)
include C

theorem all_toggle (X : S) (i : V) : T.h X ≤ T.h (toggle X i) + w i + 11 := by
  have translate (Y : S) (hy : (27 : V) ∉ Y) :
      T.h Y ≤ T.h (toggle Y i) + w i + 11 := by
    obtain ⟨g, hg⟩ := T.representation Y
    rw [finiteSide_eq hy] at hg
    obtain ⟨j,rfl⟩ := (perm g).surjective i
    rw [← hg, T.invariant, ← act_toggle, T.invariant, act_weight, T.price_rep]
    exact C.lip _ _
  by_cases e : (27 : V) ∈ X
  · have m := translate Xᶜ (by simp [e])
    have eq : toggle Xᶜ i = (toggle X i)ᶜ := by
      ext; simp [toggle, Finset.mem_symmDiff]; tauto
    rwa [eq, T.symmetry, T.symmetry] at m
  · exact translate X e

theorem lipschitz (i : V) (A : S) (hi : i ∉ A) :
    delta T.h i A ≤ w i + 11 := by
  have h := C.all_toggle (insert i A) i
  rw [show toggle (insert i A) i = A by
    ext x
    by_cases e : x = i
    · subst x; simp [toggle, Finset.mem_symmDiff, hi]
    · simp [toggle, Finset.mem_symmDiff, e]] at h
  unfold delta
  omega

end Tests

namespace SquareTests
variable {T : Lookup} (C : SquareTests T)
include C

theorem finite_rep (r : I) (i j : V) (hi : i ∈ rep r) (hj : j ∈ rep r) (ne : i ≠ j) :
    face T.h (rep r) i j ≤ sigma ((rep r).card-2) := by
  rcases lt_or_gt_of_ne ne with e | e
  · exact C.finite r i j hi hj e
  · rw [face_swap]
    exact C.finite r j i hj hi e

theorem mixed_rep (r : I) (i : V) (hi : i ∈ rep r) :
    face T.h (insert 27 (rep r)) i 27 ≤ sigma ((rep r).card-1) := by
  have ne : i ≠ 27 := by rintro rfl; exact exterior_free _ hi
  have free := exterior_free r
  have er : (27 : V) ∉ (rep r).erase i := by simp [free]
  have h := C.mixed r i hi
  rw [other, other, T.symmetry, T.symmetry, ← T.price_rep] at h
  unfold face
  rw [Finset.erase_insert_of_ne ne.symm, Finset.erase_insert er, Finset.erase_insert free]
  omega

omit C in
theorem face_act (T : Lookup) (g : G) (X : S) (i j : V) :
    face T.h (act g X) (perm g i) (perm g j) = face T.h X i j := by
  have erase (x : V) (Y : S) : (act g Y).erase (perm g x) = act g (Y.erase x) :=
    (Finset.map_erase _ _ _).symm
  unfold face
  rw [erase, erase, erase]
  simp only [T.invariant]

theorem finite_face (X : S) (i j : V) (hi : i ∈ X) (hj : j ∈ X) (ne : i ≠ j)
    (free : (27 : V) ∉ X) : face T.h X i j ≤ sigma (X.card-2) := by
  obtain ⟨g, hg⟩ := T.representation X
  rw [finiteSide_eq free] at hg
  obtain ⟨a,rfl⟩ := (perm g).surjective i
  obtain ⟨b,rfl⟩ := (perm g).surjective j
  rw [← hg, mem_act, Equiv.symm_apply_apply] at hi hj
  rw [← hg, face_act, act_card]
  exact C.finite_rep _ a b hi hj (fun e => ne (congrArg _ e))

theorem mixed_face (X : S) (i : V) (hi : i ∈ X)
    (free : (27 : V) ∉ X) : face T.h (insert 27 X) i 27 ≤ sigma (X.card-1) := by
  obtain ⟨g,hg⟩ := T.representation X
  rw [finiteSide_eq free] at hg
  obtain ⟨a,rfl⟩ := (perm g).surjective i
  rw [← hg, mem_act, Equiv.symm_apply_apply] at hi
  have insert_eq : insert 27 (act g (rep (T.index X))) = act g (insert 27 (rep (T.index X))) := by
    unfold act
    rw [Finset.map_insert, Equiv.toEmbedding_apply, perm_star]
  have eq := face_act T g (insert 27 (rep (T.index X))) a 27
  rw [perm_star] at eq
  rw [← hg, insert_eq, eq, act_card]
  exact C.mixed_rep _ a hi

omit C in
theorem face_delta (T : Lookup) (A : S) (i j : V)
    (hi : i ∉ A) (hj : j ∉ A) (ne : i ≠ j) :
    delta T.h i (insert j A) - delta T.h i A = face T.h (insert i (insert j A)) i j := by
  unfold face delta
  rw [Finset.erase_insert (by simp [ne, hi]), Finset.erase_insert hj,
    Finset.erase_insert_of_ne ne, Finset.erase_insert hj]
  ring

omit C in
theorem face_dual (T : Lookup) (A : S) (i j : V) :
    delta T.h i (insert j A) - delta T.h i A = face T.h Aᶜ i j := by
  have eq (Y : S) (x : V) : Yᶜ.erase x = (insert x Y)ᶜ := by
    ext z; simp [Finset.mem_erase]
  unfold face delta
  rw [eq, eq, eq, Finset.insert_comm j i, T.symmetry, T.symmetry, T.symmetry, T.symmetry]
  ring

set_option maxHeartbeats 800000 in
theorem squares (i j : V) (A : S) (hi : i ∉ A) (hj : j ∉ A) (ne : i ≠ j) :
    delta T.h i (insert j A) - delta T.h i A ≤ sigma A.card := by
  by_cases e : (27 : V) ∈ A
  · rw [face_dual T A i j]
    have h := C.finite_face Aᶜ i j (by simpa) (by simpa) ne (by simp [e])
    have le := Finset.card_le_univ (insert i (insert j A))
    rw [Finset.card_insert_of_notMem (by simp [ne,hi]), Finset.card_insert_of_notMem hj,
      Fintype.card_fin] at le
    rw [Finset.card_compl, Fintype.card_fin, show 28-A.card-2 = 26-A.card by omega,
      sigma_sym A.card (by omega)] at h
    exact h
  rw [face_delta T A i j hi hj ne]
  by_cases a : i = 27
  · subst i
    rw [face_swap]
    have h := C.mixed_face (insert j A) j (by simp) (by simp [e, ne])
    rwa [Finset.card_insert_of_notMem hj, Nat.add_sub_cancel] at h
  by_cases b : j = 27
  · subst j
    rw [Finset.insert_comm]
    have h := C.mixed_face (insert i A) i (by simp) (by simp [e, Ne.symm a])
    rwa [Finset.card_insert_of_notMem hi, Nat.add_sub_cancel] at h
  have h := C.finite_face (insert i (insert j A)) i j (by simp) (by simp) ne
    (by simp [e, Ne.symm a, Ne.symm b])
  rw [Finset.card_insert_of_notMem (by simp [ne,hi]), Finset.card_insert_of_notMem hj,
    show A.card+1+1-2 = A.card by omega] at h
  exact h

end SquareTests

namespace Tests
variable {T : Lookup} (C : Tests T)
include C

theorem finite_rep (r : I) (i j : V) (hi : i ∈ rep r) (hj : j ∈ rep r) (ne : i ≠ j) :
    face T.h (rep r) i j ≤ sigma ((rep r).card-2) :=
  SquareTests.finite_rep C.squareTests r i j hi hj ne

theorem mixed_rep (r : I) (i : V) (hi : i ∈ rep r) :
    face T.h (insert 27 (rep r)) i 27 ≤ sigma ((rep r).card-1) :=
  SquareTests.mixed_rep C.squareTests r i hi

omit C in
theorem face_act (T : Lookup) (g : G) (X : S) (i j : V) :
    face T.h (act g X) (perm g i) (perm g j) = face T.h X i j :=
  SquareTests.face_act T g X i j

theorem finite_face (X : S) (i j : V) (hi : i ∈ X) (hj : j ∈ X) (ne : i ≠ j)
    (free : (27 : V) ∉ X) : face T.h X i j ≤ sigma (X.card-2) :=
  SquareTests.finite_face C.squareTests X i j hi hj ne free

theorem mixed_face (X : S) (i : V) (hi : i ∈ X)
    (free : (27 : V) ∉ X) : face T.h (insert 27 X) i 27 ≤ sigma (X.card-1) :=
  SquareTests.mixed_face C.squareTests X i hi free

omit C in
theorem face_delta (T : Lookup) (A : S) (i j : V)
    (hi : i ∉ A) (hj : j ∉ A) (ne : i ≠ j) :
    delta T.h i (insert j A) - delta T.h i A = face T.h (insert i (insert j A)) i j :=
  SquareTests.face_delta T A i j hi hj ne

omit C in
theorem face_dual (T : Lookup) (A : S) (i j : V) :
    delta T.h i (insert j A) - delta T.h i A = face T.h Aᶜ i j :=
  SquareTests.face_dual T A i j

theorem squares (i j : V) (A : S) (hi : i ∉ A) (hj : j ∉ A) (ne : i ≠ j) :
    delta T.h i (insert j A) - delta T.h i A ≤ sigma A.card :=
  SquareTests.squares C.squareTests i j A hi hj ne

end Tests
end FP.Three
