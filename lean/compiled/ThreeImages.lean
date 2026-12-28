import compiled.ThreeInputs

/-!
Match the three finite-mask chunks used by the executable check to
the semilinear action already proved for the characteristic-three table.
-/
namespace FP.Three.Fast
open Descent Rank.Cubic

theorem spread_iff (f : Data) (shift x n r : ℕ) :
    (spread f shift x n).testBit r ↔
      ∃ j < n, x.testBit j ∧ value f (shift+j) = r := by
  induction n with
  | zero => simp [spread]
  | succ n ih =>
    rw [spread,Nat.testBit_or,Bool.or_eq_true,ih]
    have right : (if x.testBit n then 1 <<< value f (shift+n) else (0 : ℕ)).testBit r ↔
        x.testBit n ∧ value f (shift+n) = r := by
      cases x.testBit n <;> simp [Nat.shiftLeft_eq,Nat.testBit_two_pow]
    rw [right]
    constructor
    · rintro (⟨j,hj,h⟩|h)
      · exact ⟨j,by omega,h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨j,hj,h⟩
      by_cases e : j=n
      · subst j; exact .inr h
      · exact .inl ⟨j,by omega,h⟩

theorem slice (f : Data) (s x r : ℕ) :
    (value (planeMap f s) ((x >>> s)%512)).testBit r ↔
      ∃ j, s ≤ j ∧ j < s+9 ∧ x.testBit j ∧ value f j = r := by
  have small : (x >>> s)%512 < 512 := Nat.mod_lt _ (by decide)
  rw [planeMap, value, Array.getElem?_eq_getElem (by simp [small]), Option.getD_some,
    Array.getElem_ofFn]
  change (spread f s ((x >>> s)%512) 9).testBit r ↔ _
  rw [spread_iff]
  constructor
  · rintro ⟨j,hj,b,e⟩
    rw [show 512 = 2^9 by decide,Nat.testBit_mod_two_pow, decide_eq_true hj,
      Bool.true_and,Nat.testBit_shiftRight] at b
    exact ⟨s+j,by omega,by omega,b,e⟩
  · rintro ⟨j,hj,hj',b,e⟩
    refine ⟨j-s,by omega,?_,by rwa [Nat.add_sub_of_le hj]⟩
    rw [show 512 = 2^9 by decide,Nat.testBit_mod_two_pow,
      decide_eq_true (show j-s<9 by omega), Bool.true_and,Nat.testBit_shiftRight,
      Nat.add_sub_of_le hj,b]

theorem image_iff (f : Data) (x r : ℕ) :
    (image (makeGrid f) x).testBit r ↔
      ∃ j < 27, x.testBit j ∧ value f j = r := by
  have a := slice f 0 x r
  rw [Nat.shiftRight_zero] at a
  simp only [image,makeGrid,Nat.testBit_or,Bool.or_eq_true,a,slice]
  constructor
  · rintro ((⟨j,_,hj,h⟩|⟨j,_,hj,h⟩)|⟨j,_,hj,h⟩) <;> exact ⟨j,by omega,h⟩
  · rintro ⟨j,hj,h⟩
    by_cases b : j<9
    · exact .inl (.inl ⟨j,by omega,by omega,h⟩)
    by_cases c : j<18
    · exact .inl (.inr ⟨j,by omega,by omega,h⟩)
    exact .inr ⟨j,by omega,by omega,h⟩

theorem map_at (g : G) (x : V) (hx : x.val < 27) :
    value (fieldMap (triple g)) x.val = (perm g x).val := by
  have ne : x ≠ 27 := fun e => by subst x; exact (by decide : ¬(27 : V).val < 27) hx
  obtain ⟨a,rfl⟩ := (cases_label x).resolve_left ne
  rw [value,fieldMap,Array.getElem?_eq_getElem (by simp [hx]), Option.getD_some,
    Array.getElem_ofFn]
  exact action_eq g a

def grid (g : G) := makeGrid (fieldMap (triple g))

theorem image_eq (g : G) (i : I) :
    unpack (image (grid g) (repMask i)) = act g (rep i) := by
  ext y
  rw [unpack,Finset.mem_filter, and_iff_right (Finset.mem_univ _),grid,image_iff,
    act,Finset.mem_map]
  constructor
  · rintro ⟨_,j,hj,b,e⟩
    let x : V := ⟨j,by omega⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,b⟩,
      Fin.ext ((map_at g x hj).symm.trans e)⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨h,b⟩ := (Finset.mem_filter.mp hx).2
    have ne : x ≠ 27 := fun e => exterior_free _ (e ▸ hx)
    have npe : perm g x ≠ 27 := fun e =>
      ne ((perm g).injective (e.trans (perm_star g).symm))
    have small : (perm g x).val < 27 := by
      have : (perm g x).val ≠ 27 := fun e => npe (Fin.ext e)
      omega
    exact ⟨small, x.val,h,b,map_at g x h⟩

theorem group_all {t : Triple} (ht : t ∈ groupList) : ∃ g, triple g = t := by
  obtain ⟨m,hm,tm⟩ := List.mem_flatMap.mp ht
  obtain ⟨a,ha,ta⟩ := List.mem_flatMap.mp tm
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ta
  rw [List.mem_range] at hm ha hb
  let x : V := ⟨a+1,by omega⟩
  let y : V := ⟨b,by omega⟩
  have ea : (encode (decode x)).val = a+1 :=
    congrArg Fin.val (encode_decode x (fun e => by have : a+1=27 := congrArg Fin.val e; omega))
  have eb : (encode (decode y)).val = b :=
    congrArg Fin.val (encode_decode y (fun e => by have : b=27 := congrArg Fin.val e; omega))
  have nz : decode x ≠ 0 := by
    intro e
    rw [e] at ea
    exact Nat.succ_ne_zero a ea.symm
  let g : G := (Units.mk0 _ nz,decode y,⟨m,hm⟩)
  exact ⟨g,Prod.ext ea (Prod.ext eb rfl)⟩

def grids := maps.map makeGrid

theorem grids_iff (t : Grid) : t ∈ grids ↔ ∃ g, grid g = t := by
  rw [grids,maps,Array.mem_map]
  constructor
  · rintro ⟨f,h,rfl⟩
    obtain ⟨u,hu,rfl⟩ := Array.mem_map.mp h
    obtain ⟨g,rfl⟩ := group_all (List.mem_toArray.mp hu)
    exact ⟨g,rfl⟩
  · rintro ⟨g,rfl⟩
    exact ⟨_,Array.mem_map.mpr ⟨_,List.mem_toArray.mpr (triple_mem g),rfl⟩,rfl⟩

end FP.Three.Fast
