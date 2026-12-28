import ThreeSquareEdges
/-! Convert a machine-checked sheet for a pair of labels to its
mathematical elementary-square inequality. -/
namespace FP.Three.Net
open Descent Rank.Cubic

set_option exponentiation.threshold 65000 in
private theorem double_bound (k : ℕ) (h : valid.testBit k) : k < 64200 := by
  exact of_decide_eq_true ((Nat.testBit_two_pow_sub_one 64200 k).symm.trans h)

theorem two_output {n m : ℕ} {u : Wires} (ok : twoOK n m u) (i : I) :
    ∃ j : I, (∀ a : Wires, bitsAt i.val (a.map (route (steps u))) = bitsAt j.val a) ∧
    ∃ g : G, act g (rep j) = picture (removeTwo n m) i.val := by
  rw [twoOK, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at ok
  have v : valid.testBit i.val := by
    rw [valid, Nat.testBit_two_pow_sub_one, decide_eq_true i.isLt]
  have e := congrArg (fun a : ℕ => a.testBit i.val) ok.1
  rw [Nat.testBit_and,v,Bool.and_true] at e
  obtain ⟨k,hk,src⟩ := route_row (steps u) valid i.val e
  let j : I := ⟨k,double_bound k hk⟩
  refine ⟨j,bitsAt_route src,?_⟩
  obtain ⟨g,hg⟩ := act_chain (generators.zip (u.drop 78)) (removeTwo n m) i.val
    (fun t ht => (List.of_mem_zip ht).1)
  rw [← ok.2] at hg
  have mask : picture ((List.range 27).map (fun t => route (steps u) (plane t))) i.val =
      rep j := by
    ext x
    rcases cases_label x with rfl|⟨a,rfl⟩
    · simp [exterior_free]
    · rw [pic_encode, get, List.getElem?_eq_getElem (by simp [encsmall]),
        Option.getD_some,List.getElem_map,List.getElem_range,src,membership]
      exact Bool.eq_iff_iff.mp (plane_eq j _ (encsmall _))
  rw [mask] at hg
  exact ⟨g,hg⟩

theorem picture_two (r : I) (x y : V) (hx : x ∈ rep r) (hy : y ∈ rep r) :
    picture (removeTwo x.val y.val) r.val = ((rep r).erase x).erase y := by
  have px : (plane x.val).testBit r.val :=
    (plane_eq r x.val (Finset.mem_filter.mp hx).2.1).trans (Finset.mem_filter.mp hx).2.2
  have py : (plane y.val).testBit r.val :=
    (plane_eq r y.val (Finset.mem_filter.mp hy).2.1).trans (Finset.mem_filter.mp hy).2.2
  ext z
  rcases cases_label z with rfl|⟨a,rfl⟩
  · simp [exterior_free]
  · rw [pic_encode, removeTwo, get, List.getElem?_eq_getElem (by simp [encsmall]),
      Option.getD_some,List.getElem_map,List.getElem_range, Finset.mem_erase,
      Finset.mem_erase,membership]
    split
    · rename_i e
      rcases e with ex|ey
      · simp [Fin.ext ex]
      · simp [Fin.ext ey]
    · rename_i e
      have nx : encode a ≠ x := fun eq => e (.inl (congrArg Fin.val eq))
      have ny : encode a ≠ y := fun eq => e (.inr (congrArg Fin.val eq))
      simp [nx,ny,Nat.testBit_and,px,py,plane_eq r _ (encsmall _)]

theorem edge_price (r : I) {x : V} (mem : x ∈ rep r) {u : Wires} (ok : mixedCheck x.val u) :
    (bitsAt r.val (edgeValues u) : ℤ) = table.h ((rep r).erase x) := by
  rw [mixedCheck,Bool.and_eq_true] at ok
  obtain ⟨j,eq,g,hg⟩ := orbit_output ok.1 r
  rw [clear_one r x (Finset.mem_filter.mp mem).2.1] at hg
  rw [edgeValues,eq,price_eq,← hg,table.invariant,table.price_rep]

theorem double_price (r : I) {x y : V} (hx : x ∈ rep r) (hy : y ∈ rep r)
    {u : Wires} (ok : twoOK x.val y.val u) :
    (bitsAt r.val (edgeValues u) : ℤ) = table.h (((rep r).erase x).erase y) := by
  obtain ⟨j,eq,g,hg⟩ := two_output ok r
  rw [picture_two r x y hx hy] at hg
  rw [edgeValues,eq,price_eq,← hg,table.invariant,table.price_rep]

theorem finite_of_check (r : I) {x y : V} (hx : x ∈ rep r) (hy : y ∈ rep r)
    {a b u : Wires} (s : mixedCheck x.val a) (t : mixedCheck y.val b)
    (ok : finiteCheck x.val y.val a b u) :
    face table.h (rep r) x y ≤ sigma ((rep r).card-2) := by
  rw [finiteCheck,Bool.and_eq_true,beq_iff_eq] at ok
  have px : (plane x.val).testBit r.val :=
    (plane_eq r x.val (Finset.mem_filter.mp hx).2.1).trans (Finset.mem_filter.mp hx).2.2
  have py : (plane y.val).testBit r.val :=
    (plane_eq r y.val (Finset.mem_filter.mp hy).2.1).trans (Finset.mem_filter.mp hy).2.2
  have fail := congrArg (fun v : ℕ => v.testBit r.val) ok.2
  rw [Nat.testBit_and,Nat.testBit_and,px,py,Bool.and_true,Bool.and_true,
    Nat.zero_testBit] at fail
  have le : bitsAt r.val (add cols (edgeValues u) 0) ≤
      bitsAt r.val (add (add (edgeValues a) (edgeValues b) 0) (margins 2) 0) := by
    by_contra! h
    exact Bool.false_ne_true (fail.symm.trans ((cmp_eq _ _ _ _).mpr (.inl h)))
  rw [add_eq,add_eq,add_eq,margins_eq,Nat.zero_testBit,if_neg Bool.false_ne_true] at le
  have v := price_eq r
  have p := edge_price r hx s
  have q := edge_price r hy t
  have w := double_price r hx hy ok.1
  have nn := sigma_nonneg ((rep r).card-2)
  rw [face,table.price_rep]
  omega

end FP.Three.Net
