import ThreeCanonical
import ThreeStabCalc

/-!
Every bit in a word fixedRows records equality to the corresponding
group image. The bit planes of counts thus give the size of the stabilizer.
For covering the table it suffices to prove the upper bound on each size.
-/
noncomputable section
namespace FP.Three
open Descent Rank.Cubic

theorem count_bits (i a : ℕ) (u : List ℕ) :
    bitsAt i (addOne a u) = bitsAt i u + if a.testBit i then 1 else 0 := by
  have bit (v : ℕ) : (v >>> i) % 2 = if v.testBit i then 1 else 0 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
    split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega
  induction u generalizing a with
  | nil =>
    rw [addOne]
    split
    · subst a; simp [bitsAt]
    · simp only [bitsAt, bit, mul_zero, zero_add, add_zero]
  | cons b bs ih =>
    rw [addOne]
    split
    · subst a; simp
    · rw [bitsAt, bitsAt, ih, bit, bit, Nat.testBit_xor, Nat.testBit_and]
      cases b.testBit i <;> cases a.testBit i <;> simp <;> omega

theorem component_count (i : ℕ) (l : List Triple) :
    bitsAt i (counts l) = (l.filter (fun t => (fixedRows t).testBit i)).length := by
  rw [← List.countP_eq_length_filter]
  induction l with
  | nil => rfl
  | cons a l ih =>
    change bitsAt i (addOne (fixedRows a) (counts l)) = _
    rw [count_bits, ih, List.countP_cons]

def triple (g : G) : Triple := (mulCode g, addCode g, expCode g)

theorem triple_inj : Function.Injective triple := by
  intro g h e
  have x : encode g.1.val = encode h.1.val := Fin.ext (congrArg Prod.fst e)
  have y : encode g.2.1 = encode h.2.1 := Fin.ext (congrArg (fun t : Triple => t.2.1) e)
  exact Prod.ext (Units.ext (labels.injective x)) (Prod.ext (labels.injective y)
    (Fin.ext (congrArg (fun t : Triple => t.2.2) e)))

theorem triple_mem (g : G) : triple g ∈ groupList := by
  have a : 0 < mulCode g := by
    apply Nat.pos_of_ne_zero
    intro e
    have q : encode g.1.val = encode 0 := Fin.ext e
    exact g.1.ne_zero (labels.injective q)
  have b : mulCode g < 27 := encsmall _
  refine List.mem_flatMap.mpr ⟨expCode g,List.mem_range.mpr g.2.2.isLt,?_⟩
  refine List.mem_flatMap.mpr ⟨mulCode g - 1,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_map.mpr ⟨addCode g,List.mem_range.mpr (encsmall _),?_⟩
  rw [Nat.sub_add_cancel a]
  rfl

theorem fixes (g : G) {i : I} (h : act g (rep i) = rep i) :
    (fixedRows (triple g)).testBit i.val := by
  have d (n : ℕ) (hn : n ≤ 27) : (differences n (triple g)).testBit i.val = false := by
    induction n with
    | zero => simp [differences]
    | succ n ih =>
      rw [differences, Nat.testBit_or, Nat.testBit_xor, ih (by omega), plane_eq i n hn]
      change ((_ ^^ (plane (action (mulCode g) (addCode g) (expCode g) n)).testBit i.val)
        || false) = false
      rw [paired_bits h n hn]
      simp
  rw [fixedRows, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true i.isLt,
    d 27 le_rfl]
  rfl

def stab (i : I) := Finset.univ.filter fun g : G => act g (rep i) = rep i

theorem stabilizer_upper (i : I) : (stab i).card ≤ bitsAt i.val (counts groupList) := by
  rw [component_count]
  refine le_trans ?_ (List.toFinset_card_le _)
  apply Finset.card_le_card_of_injOn triple _ triple_inj.injOn
  intro g hg
  exact List.mem_toFinset.mpr (List.mem_filter.mpr
    ⟨triple_mem g, fixes g (Finset.mem_filter.mp hg).2⟩)

private theorem powers_distinct :
    ∀ m n : Fin 3, (⟨0,1,0⟩ : F)^(3^m.val) = (⟨0,1,0⟩ : F)^(3^n.val) → m=n :=
  by decide +kernel

theorem act_faithful : Function.Injective act := by
  intro f g e
  have lin (x : F) : linear f x = linear g x := by
    have s := congrFun e {encode x}
    simp only [act, Finset.map_singleton, Finset.singleton_inj, Equiv.toEmbedding_apply,
      perm_encode] at s
    exact labels.injective s
  have b : f.2.1 = g.2.1 := by
    have m := lin 0
    simpa [linear, zero_pow (show 3^f.2.2.val ≠ 0 from by positivity),
      zero_pow (show 3^g.2.2.val ≠ 0 from by positivity)] using m
  have a : f.1 = g.1 := by
    apply Units.ext
    simpa [linear,b] using lin 1
  have p : f.2.2 = g.2.2 := by
    apply powers_distinct
    have s := lin ⟨0,1,0⟩
    rw [linear, linear, a, b] at s
    exact mul_left_cancel₀ g.1.ne_zero (add_right_cancel s)
  exact Prod.ext a (Prod.ext b p)

def orbit (i : I) := Finset.univ.image (fun g : G => act g (rep i))

theorem fiber_size (i : I) (Y : S) (y : Y ∈ orbit i) :
    (Finset.univ.filter (fun g : G => act g (rep i) = Y)).card ≤ (stab i).card := by
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp y
  obtain ⟨u, inv⟩ := exists_inv g
  choose φ comp using act_mul u
  have inj : Function.Injective φ := by
    intro a b h
    apply act_faithful
    funext X
    apply Finset.map_injective (perm u).toEmbedding
    change act u (act a X) = act u (act b X)
    rw [← comp, ← comp, h]
  refine Finset.card_le_card_of_injOn φ ?_ inj.injOn
  intro a ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [comp, (Finset.mem_filter.mp ha).2, inv]⟩

theorem product_bound (i : I) :
    2106 ≤ (orbit i).card * bitsAt i.val (counts groupList) := by
  have m : Set.MapsTo (fun g => act g (rep i)) (Finset.univ : Finset G) (orbit i) :=
    fun _ h => Finset.mem_image_of_mem _ h
  have e := Finset.card_eq_sum_card_fiberwise m
  rw [Finset.card_univ, group_count] at e
  rw [e]
  calc
    _ ≤ ∑ _Y ∈ orbit i, bitsAt i.val (counts groupList) := by
      exact Finset.sum_le_sum fun Y y => (fiber_size i Y y).trans (stabilizer_upper i)
    _ = _ := by simp [Finset.sum_const]

end FP.Three
