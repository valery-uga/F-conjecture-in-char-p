import TableCountOrder

/-! The stabilizer of each representative, computed across all rows. -/
namespace FP.Table.Count
open Uniform Moves Ties FP.Table.Prime Finset

theorem carry (w i : ℕ) (u : List ℕ) :
    readBits i (addOne w u) = readBits i u + if w.testBit i then 1 else 0 := by
  induction u generalizing w with
  | nil =>
    rw [addOne]
    split
    · subst w; simp [readBits]
    · simp only [readBits,mul_zero,zero_add,add_zero]
  | cons a u ih =>
    rw [addOne]
    split
    · subst w;simp
    rw [readBits,readBits,ih,Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases w.testBit i <;> simp <;> omega

def toggled {α : Type} (b : Bool) (X : Mask α) : Mask α := if b then opposite X else X

namespace Data
variable {d : Data} {p : ℕ} [Fact p.Prime]
local notation "V" => Blocks.Label (ZMod p)
abbrev Index (d : Data) := Fin d.num × Bool

variable (v : d.Verified p)
noncomputable def act (j : Index d) (X : Mask V) := toggled j.2 (move (perm v j.1).symm X)

include v

theorem act_plane (j : Fin d.num) (b : Bool) (i : Fin d.rows) (x : V) :
    act v (j,b) (rep d i) x =
      (if b then d.negImage j (pos x) else d.image j (pos x)).testBit i := by
  cases b
  · rw [if_neg (by decide),image,name v j]
    rfl
  · rw [if_pos rfl,negImage,image,name v j,Nat.testBit_xor,full,Nat.testBit_two_pow_sub_one,
      decide_eq_true i.isLt]
    simp [act,toggled,opposite,move,rep]

theorem fixed_of_act (j : Fin d.num) (b : Bool) (i : Fin d.rows)
    (h : act v (j,b) (rep d i) = rep d i) : (d.fixed j b).testBit i := by
  have step (n : ℕ) (hn : n ≤ d.n) : (d.diff j b n).testBit i = false := by
    induction n with
    | zero => simp [diff]
    | succ n ih =>
      rw [diff,Nat.testBit_or,Nat.testBit_xor,ih (by omega)]
      obtain ⟨x,rfl⟩ := pos_onto n (p := p) (by rw [←v.len];omega)
      rw [←act_plane v j b i x,h]
      simp [rep]
  rw [fixed,full,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true i.isLt,
    step _ le_rfl]
  rfl

omit v [Fact p.Prime] in
theorem partial_counts (U : List ℕ) (i : ℕ) :
    readBits i (d.counts U []) =
      (U.map (fun j => (if (d.fixed j false).testBit i then 1 else 0) +
        (if (d.fixed j true).testBit i then 1 else 0))).sum := by
  induction U with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    change readBits i (d.update a (d.counts l [])) = _
    rw [update,carry,carry,ih]
    omega

open scoped Classical
noncomputable def stab (i : Fin d.rows) := univ.filter (fun j : Index d =>
  act v j (rep d i) = rep d i)

theorem stabilizer_upper (i : Fin d.rows) : (stab v i).card ≤ readBits i d.tally := by
  have cert := v.cert.2
  rw [←List.range_eq_range'] at cert
  rw [←cert,partial_counts,←List.sum_toFinset _ List.nodup_range,List.toFinset_range,
    stab,card_filter,Fintype.sum_prod_type]
  let f (j : ℕ) := (if (d.fixed j false).testBit i then 1 else 0 : ℕ) +
        (if (d.fixed j true).testBit i then 1 else 0)
  rw [← Fin.sum_univ_eq_sum_range f]
  apply sum_le_sum
  intro j _
  rw [Fintype.sum_bool,add_comm]
  have hh (b : Bool) : (if act v (j,b) (rep d i) = rep d i then 1 else 0 : ℕ) ≤
      if (d.fixed j b).testBit i then 1 else 0 := by
    split
    · rename_i h;rw [if_pos (fixed_of_act v j b i h)]
    · exact Nat.zero_le _
  exact Nat.add_le_add (hh false) (hh true)

theorem act_closure (j k : Index d) :
    ∃ l : Index d, (perm v l.1) = (perm v k.1).trans (perm v j.1) ∧
      l.2 = (j.2 != k.2) ∧ ∀ X, act v l X = act v k (act v j X) := by
  obtain ⟨l,hl⟩ := closed v k.1 j.1
  refine ⟨(l,j.2 != k.2),hl,rfl,?_⟩
  intro X
  simp only [act,hl]
  cases j.2 <;> cases k.2 <;>
    simp only [toggled,Bool.false_eq_true,↓reduceIte,move_opposite,Metric.double] <;>
    rfl

theorem act_inverse (j : Index d) : ∃ k : Index d, ∀ X, act v k (act v j X) = X := by
  obtain ⟨k,hk⟩ := full_group v (inverse_word (word v j.1))
  refine ⟨(k,j.2),?_⟩
  intro X
  simp only [act,hk,Equiv.symm_symm]
  cases j.2 <;> simp [toggled,move,opposite,Function.comp_def]
  exact Metric.double X

noncomputable def orbit (i : Fin d.rows) := univ.image (fun j : Index d => act v j (rep d i))

theorem fiber_size (i : Fin d.rows) (Y : Mask V) (hy : Y ∈ orbit v i) :
    (univ.filter (fun j : Index d => act v j (rep d i) = Y)).card ≤ (stab v i).card := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  obtain ⟨u,hu⟩ := act_inverse v j
  choose f hf using fun k => act_closure v k u
  have hi : Function.Injective f := by
    intro a b he
    apply Prod.ext
    · apply perm_inj v
      apply Equiv.ext
      intro x
      obtain ⟨z,rfl⟩ := (perm v u.1).surjective x
      have ht := (hf a).1.symm.trans ((congrArg (fun l => perm v l.1) he).trans (hf b).1)
      exact DFunLike.congr_fun ht z
    · have h := (hf a).2.1.symm.trans ((congrArg Prod.snd he).trans (hf b).2.1)
      cases hx : a.2 <;> cases hy : b.2 <;> cases hz : u.2 <;> simp [hx,hy,hz] at h ⊢
  apply card_le_card_of_injOn f _ hi.injOn
  intro k hk
  exact mem_filter.mpr ⟨mem_univ _,by rw [(hf k).2.2,(mem_filter.mp hk).2,hu]⟩

theorem product_bound (i : Fin d.rows) :
    d.num*2 ≤ (orbit v i).card * readBits i d.tally := by
  have h : Set.MapsTo (fun j => act v j (rep d i)) (univ : Finset (Index d)) (orbit v i) :=
    fun _ h => mem_image_of_mem _ h
  have he := card_eq_sum_card_fiberwise h
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at he
  rw [he]
  calc
    _ ≤ ∑ _Y ∈ orbit v i, readBits i d.tally :=
      sum_le_sum (fun Y hY => (fiber_size v i Y hY).trans (stabilizer_upper v i))
    _ = _ := by simp
end Data
end FP.Table.Count
