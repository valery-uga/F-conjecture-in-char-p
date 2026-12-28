import ThreePlanes
import ThreeSorted

/-!
The 2,106 packed comparisons establish minimality of all representatives
under the full semilinear group. Strict sorting then gives uniqueness of
a row in each represented orbit.
-/
noncomputable section
namespace FP.Three

open Descent Rank.Cubic
def mulCode (g : G) := (encode g.1.val).val
def addCode (g : G) := (encode g.2.1).val
def expCode (g : G) := g.2.2.val

theorem encsmall (x : F) : (encode x).val < 27 := by
  have ne : (encode x).val ≠ 27 := fun e => encode_ne x (Fin.ext e)
  have lt : (encode x).val < 28 := (encode x).isLt
  omega

theorem min_for_group (g : G) : gt 27 (mulCode g) (addCode g) (expCode g) = 0 := by
  have t : minimal (expCode g) := by
    have he : expCode g < 3 := g.2.2.isLt
    rcases (show expCode g = 0 ∨ expCode g = 1 ∨ expCode g = 2 by omega) with e | e | e
    · rw [e, affine]
    · rw [e, cubed]
    · rw [e, ninth]
  have a : 0 < mulCode g := by
    apply Nat.pos_of_ne_zero
    intro e
    have q : encode g.1.val = encode 0 := Fin.ext e
    exact g.1.ne_zero (labels.injective q)
  have b : mulCode g < 27 := encsmall _
  have h := List.all_eq_true.mp t (mulCode g - 1) (List.mem_range.mpr (by omega))
  have h' := beq_iff_eq.mp (List.all_eq_true.mp h (addCode g) (List.mem_range.mpr (encsmall _)))
  rwa [Nat.sub_add_cancel a] at h'

theorem action_eq (g : G) (x : F) :
    action (mulCode g) (addCode g) (expCode g) (encode x).val = (perm g (encode x)).val := by
  rw [perm_encode, action, mulCode, addCode, expCode, frob_check, mul_check, add_check, linear]

theorem membership (i : I) (x : F) :
    encode x ∈ rep i ↔ (repMask i).testBit (encode x).val := by
  simp [rep, unpack, encsmall]

theorem paired_bits {i j : I} {g : G} (e : act g (rep i) = rep j)
    (n : ℕ) (hn : n < 27) :
    (plane (action (mulCode g) (addCode g) (expCode g) n)).testBit j.val =
      (repMask i).testBit n := by
  have ne : (⟨n, by omega⟩ : V) ≠ 27 := fun q => by
    have : n = 27 := congrArg Fin.val q
    omega
  let x := decode ⟨n,by omega⟩
  have hx : (encode x).val = n := congrArg Fin.val (encode_decode _ ne)
  rw [← hx, action_eq, perm_encode, plane_eq _ _ (encsmall _)]
  apply Bool.eq_iff_iff.mpr
  rw [← membership, ← membership, ← perm_encode, ← e, mem_act, Equiv.symm_apply_apply]

private theorem low_split (x n : ℕ) :
    x % 2^(n+1) = x % 2^n + (if x.testBit n then 2^n else 0) := by
  rw [pow_succ]
  have v := Nat.mod_add_div (x % (2^n*2)) (2^n)
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), Nat.mod_mul_right_div_self] at v
  rw [← v, Nat.testBit_eq_decide_div_mod_eq]
  have a : x / 2^n % 2 = 0 ∨ x / 2^n % 2 = 1 := by omega
  rcases a with e | e <;> simp [e]

private theorem compare_low {i j : I} {g : G} (e : act g (rep i) = rep j)
    (n : ℕ) (hn : n ≤ 27)
    (h : (gt n (mulCode g) (addCode g) (expCode g)).testBit j.val = false) :
    repMask j % 2^n ≤ repMask i % 2^n := by
  induction n with
  | zero => rw [pow_zero, Nat.mod_one, Nat.mod_one]
  | succ n ih =>
    rw [gt, gtBit, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
      Nat.testBit_and, Nat.testBit_xor, plane_eq j n hn, paired_bits e n hn] at h
    rw [low_split, low_split]
    have l : repMask j % 2^n < 2^n := Nat.mod_lt _ (by positivity)
    cases a : (repMask j).testBit n <;> cases b : (repMask i).testBit n
    · simp [a,b] at h ⊢
      exact ih (by omega) h
    · simp
      omega
    · simp [a,b] at h
    · simp [a,b] at h ⊢
      exact ih (by omega) h

theorem minimal_rep {i j : I} {g : G} (e : act g (rep i) = rep j) :
    repMask j ≤ repMask i := by
  have h := compare_low e 27 le_rfl (by rw [min_for_group]; simp)
  have small (r : I) : repMask r < 2^27 := Nat.mod_lt _ (by decide)
  rwa [Nat.mod_eq_of_lt (small i), Nat.mod_eq_of_lt (small j)] at h

theorem exists_inv (g : G) : ∃ u, ∀ X, act u (act g X) = X := by
  have iter (n : ℕ) : ∃ u : G, ∀ X, act u X = X.map ((perm g)^n).toEmbedding := by
    induction n with
    | zero =>
      refine ⟨one, fun X => ?_⟩
      rw [pow_zero,act_one]
      ext x
      rw [Finset.mem_map_equiv]
      rfl
    | succ n ih =>
      obtain ⟨h,hh⟩ := ih
      obtain ⟨u, hu⟩ := act_mul h g
      refine ⟨u, fun X => ?_⟩
      rw [hu,hh,pow_succ]
      ext x
      rw [Finset.mem_map_equiv, Finset.mem_map_equiv, mem_act]
      rfl
  obtain ⟨u, hu⟩ := iter (orderOf (perm g)-1)
  have inv : (perm g)^(orderOf (perm g)-1) * perm g = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one]
  refine ⟨u, fun X => ?_⟩
  rw [hu]
  ext x
  rw [Finset.mem_map_equiv, mem_act]
  change ((perm g)^(orderOf (perm g)-1) * perm g).symm x ∈ X ↔ x ∈ X
  rw [inv]
  rfl

theorem orbit_unique {i j : I} {f g : G} (e : act f (rep i) = act g (rep j)) : i = j := by
  have le {i j : I} {f g : G} (h : act f (rep i) = act g (rep j)) :
      repMask i ≤ repMask j := by
    obtain ⟨u, hu⟩ := exists_inv f
    obtain ⟨v, hv⟩ := act_mul u g
    exact minimal_rep (g := v) (by rw [hv, ← h, hu])
  exact masks_injective (le_antisymm (le e) (le e.symm))

end FP.Three
