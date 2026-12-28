import ThreeSquareBits
/-!
A gate selects a bit independently in every lane. Tracing one valid output
back through all gates supplies one and the same input row for every
column, regardless of how the routing hints were obtained.
-/
namespace FP.Three.Net
open Descent Rank.Cubic
open scoped symmDiff

theorem select_eq (p y x i : ℕ) : (select p y x).testBit i =
    if p.testBit i then y.testBit i else x.testBit i := by
  simp only [select,Nat.testBit_xor,Nat.testBit_and]
  cases p.testBit i <;> cases y.testBit i <;> cases x.testBit i <;> rfl

theorem pass_row (s : Step) (a i : ℕ) (h : (pass s a).testBit i) :
    ∃ j, a.testBit j ∧ ∀ v, (pass s v).testBit i = v.testBit j := by
  rw [pass,select_eq,select_eq] at h
  by_cases hi : s.2.2.testBit i
  · rw [if_pos hi, Nat.testBit_shiftLeft, Bool.and_eq_true] at h
    refine ⟨i-s.1,h.2,fun v => ?_⟩
    rw [pass,select_eq,if_pos hi,Nat.testBit_shiftLeft,h.1,Bool.true_and]
  · rw [if_neg hi] at h
    by_cases lo : s.2.1.testBit i
    · rw [if_pos lo,Nat.testBit_shiftRight] at h
      refine ⟨s.1+i,h,fun v => ?_⟩
      rw [pass,select_eq,if_neg hi,select_eq,if_pos lo,Nat.testBit_shiftRight]
    · rw [if_neg lo] at h
      refine ⟨i,h,fun v => ?_⟩
      rw [pass,select_eq,if_neg hi,select_eq,if_neg lo]

theorem route_row (s : List Step) (a i : ℕ) (h : (route s a).testBit i) :
    ∃ j, a.testBit j ∧ ∀ v, (route s v).testBit i = v.testBit j := by
  induction s generalizing a with
  | nil => exact ⟨i,h,fun _ => rfl⟩
  | cons t s ih =>
    obtain ⟨j,p,b⟩ := ih (pass t a) h
    obtain ⟨k,hk,e⟩ := pass_row t _ _ p
    exact ⟨k,hk,fun v => (b (pass t v)).trans (e v)⟩

theorem bitsAt_route {s : List Step} {i j : ℕ}
    (e : ∀ v, (route s v).testBit i = v.testBit j) (u : Wires) :
    bitsAt i (u.map (route s)) = bitsAt j u := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.map_cons,bitsAt,bitsAt,ih,bit0,bit0,e]

def picture (u : Wires) (r : ℕ) : S :=
  Finset.univ.filter fun i => i.val < 27 ∧ (get u i.val).testBit r
@[simp] theorem pic_encode (u : Wires) (r : ℕ) (x : F) :
    encode x ∈ picture u r ↔ (get u (encode x).val).testBit r := by
  simp [picture,encsmall]
@[simp] theorem pic_free (u : Wires) (r : ℕ) : (27 : V) ∉ picture u r := by
  simp [picture]

theorem generators_valid (t : Triple) (ht : t ∈ generators) : ∃ g, triple g = t := by
  have row : t.1 ≠ 0 ∧ t.1 < 27 ∧ t.2.1 < 27 ∧ t.2.2 < 3 :=
    of_decide_eq_true (List.all_eq_true.mp (by decide +kernel : generators.all (fun u => decide
      (u.1 ≠ 0 ∧ u.1 < 27 ∧ u.2.1 < 27 ∧ u.2.2 < 3))) t ht)
  let a : V := ⟨t.1,by omega⟩
  let b : V := ⟨t.2.1,by omega⟩
  have ea : (encode (decode a)).val = t.1 := congrArg Fin.val (encode_decode a (by
    intro h; have : t.1 = 27 := congrArg Fin.val h; omega))
  have eb : (encode (decode b)).val = t.2.1 := congrArg Fin.val (encode_decode b (by
    intro h; have : t.2.1 = 27 := congrArg Fin.val h; omega))
  have nz : decode a ≠ 0 := by
    intro e
    rw [e] at ea
    exact row.1 ea.symm
  let g : G := (Units.mk0 _ nz, decode b, ⟨t.2.2,row.2.2.2⟩)
  exact ⟨g,Prod.ext ea (Prod.ext eb rfl)⟩

theorem act_relabel (g : G) (p : ℕ) (u : Wires) (r : ℕ) :
    ∃ k : G, act k (picture (relabel (triple g) p u) r) = picture u r := by
  have mem (x : F) : encode x ∈ picture (relabel (triple g) p u) r ↔
      (if p.testBit r then perm g (encode x) else encode x) ∈ picture u r := by
    rw [pic_encode, relabel, get, List.getElem?_eq_getElem (by simp [encsmall]),
      Option.getD_some,List.getElem_map,List.getElem_range, select_eq]
    change (if p.testBit r then (get u (action (mulCode g) (addCode g) (expCode g)
      (encode x).val)).testBit r else (get u (encode x).val).testBit r) = true ↔ _
    rw [action_eq]
    split <;> simp
  by_cases yes : p.testBit r
  · refine ⟨g, ?_⟩
    ext i
    obtain ⟨j,rfl⟩ := (perm g).surjective i
    rw [mem_act, Equiv.symm_apply_apply]
    rcases cases_label j with rfl|⟨x,rfl⟩
    · simp
    · simpa only [if_pos yes] using mem x
  · refine ⟨one, ?_⟩
    rw [act_one]
    ext i
    rcases cases_label i with rfl|⟨x,rfl⟩
    · simp
    · simpa only [if_neg yes] using mem x

theorem act_chain (ts : List (Triple × ℕ)) (u : Wires) (r : ℕ)
    (ok : ∀ t ∈ ts, t.1 ∈ generators) :
    ∃ k : G, act k (picture (relabelAll ts u) r) = picture u r := by
  induction ts generalizing u with
  | nil => exact ⟨one,act_one _⟩
  | cons t ts ih =>
    obtain ⟨g,e⟩ := generators_valid t.1 (ok t (by simp))
    obtain ⟨l,h⟩ := ih (relabel t.1 t.2 u) (fun a ha => ok a (by simp [ha]))
    obtain ⟨f,k⟩ := act_relabel g t.2 u r
    rw [e] at k
    obtain ⟨j,hj⟩ := act_mul f l
    exact ⟨j, (hj _).trans ((congrArg (act f) h).trans k)⟩

set_option exponentiation.threshold 65000 in
private theorem bound (k : ℕ) (h : valid.testBit k) : k < 64200 := by
  exact of_decide_eq_true ((Nat.testBit_two_pow_sub_one 64200 k).symm.trans h)

theorem orbit_output {n : ℕ} {u : Wires} (ok : routeOK n u) (i : I) :
    ∃ j : I, (∀ a : Wires, bitsAt i.val (a.map (route (steps u))) = bitsAt j.val a) ∧
    ∃ g : G, act g (rep j) = picture (clear n) i.val := by
  rw [routeOK, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at ok
  have v : valid.testBit i.val := by
    rw [valid, Nat.testBit_two_pow_sub_one, decide_eq_true i.isLt]
  have e := congrArg (fun a : ℕ => a.testBit i.val) ok.1
  rw [Nat.testBit_and,v,Bool.and_true] at e
  obtain ⟨k,hk,src⟩ := route_row (steps u) valid i.val e
  let j : I := ⟨k,bound k hk⟩
  refine ⟨j,bitsAt_route src,?_⟩
  obtain ⟨g,hg⟩ := act_chain (generators.zip (u.drop 78)) (clear n) i.val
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

end FP.Three.Net
