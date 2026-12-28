import TableCountFixed
import TableCountPop

/-! The packed population certificate supplies a lower bound on each
orbit size. Equality of the total with 2ⁿ proves exhaustive coverage. -/
namespace FP.Table.Count.Data
open Uniform Ties Moves Lookup FP.Table.Prime Finset
variable {d : Data} {p : ℕ} [Fact p.Prime]
local notation "V" => Blocks.Label (ZMod p)
variable (v : d.Verified p)
include v

theorem orbit_size (i : Fin d.rows) : d.contribution i ≤ (orbit v i).card := by
  have h := product_bound v i
  have hp : 0 < readBits i d.tally := by
    by_contra hn
    rw [show readBits i d.tally = 0 by omega,mul_zero] at h
    have := v.pos_num
    omega
  exact (Nat.div_le_iff_le_mul hp).mpr (by omega)

theorem orbit_first (i : Fin d.rows) {X : Mask V} (h : X ∈ orbit v i) :
    first (bits p) Gen X = d.value i := by
  obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp h
  have he := ((is_leader _ _ _).mp (minimal v i)).trans (rep_code v i)
  have h' := first_move (bits p) Gen (rep d i) (inverse_word (word v j))
  cases b
  · exact h'.trans he
  · exact (first_opposite _ _ _).trans (h'.trans he)

theorem disjoint_orbits : (↑(univ : Finset (Fin d.rows)) : Set (Fin d.rows)).PairwiseDisjoint
    (orbit v) := by
  intro i _ j _ ne
  refine disjoint_left.mpr ?_
  intro X hi hj
  exact ne ((sorted d v.strict).injective ((orbit_first v i hi).symm.trans (orbit_first v j hj)))

theorem covered (hn : d.rows ≤ 32000) (hs : d.sizes.Nodup)
    (hc : d.certifiedSum = 2^d.n) :
    univ.biUnion (orbit v) = univ := by
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_univ,Fintype.card_fun,Fintype.card_bool,Blocks.label_card,ZMod.card,←v.len,
    card_biUnion (disjoint_orbits v)]
  exact (d.sum_contributions hn hs hc).trans (sum_le_sum (fun i _ => orbit_size v i))

theorem representative (hn : d.rows ≤ 32000) (hs : d.sizes.Nodup)
    (hc : d.certifiedSum = 2^d.n) (X : Mask V) (h : Leader (bits p) Gen X) :
    ∃ i, rep d i = X := by
  have hx : X ∈ univ.biUnion (orbit v) := by rw [covered v hn hs hc];exact mem_univ _
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  exact ⟨i,(bits p).unique ((rep_code v i).trans
    ((orbit_first v i hi).symm.trans ((is_leader _ _ _).mp h)))⟩

/-- A strictly increasing list of representatives has the prescribed
number of entries before any one of its elements. -/
theorem exact_count (hn : d.rows ≤ 32000) (hs : d.sizes.Nodup) (hc : d.certifiedSum = 2^d.n)
    (i : ℕ) (hi : i < d.rows) (m : ℕ) (hm : d.value i = m) :
    (before (bits p) Gen m).card = i := by
  classical
  let cast : Fin i → Fin d.rows := fun j => ⟨j.val,j.isLt.trans hi⟩
  let Y : Fin i → Mask V := fun j => rep d (cast j)
  have he (X : Mask V) : X ∈ before (bits p) Gen m ↔ Leader (bits p) Gen X ∧
      (bits p).code X < m := by simp [before]
  have val (j : Fin i) : (bits p).code (Y j) = d.value (cast j) := rep_code v _
  have inj : Function.Injective Y := by
    intro j k h
    have eq := (val j).symm.trans ((congrArg (bits p).code h).trans (val k))
    exact Fin.ext (congrArg (@Fin.val d.rows) ((sorted d v.strict).injective eq))
  have eq : before (bits p) Gen m = univ.image Y := by
    ext X
    rw [he,mem_image]
    constructor
    · rintro ⟨hl,lt⟩
      obtain ⟨k,rfl⟩ := representative v hn hs hc _ hl
      rw [rep_code v,←hm] at lt
      have hk : k < (⟨i,hi⟩ : Fin d.rows) := (sorted d v.strict).lt_iff_lt.mp lt
      exact ⟨⟨k.val,hk⟩,mem_univ _,rfl⟩
    · rintro ⟨j,_,rfl⟩
      rw [val,←hm]
      exact ⟨minimal v _,(sorted d v.strict) (show cast j < (⟨i,hi⟩ : Fin d.rows) from j.isLt)⟩
  rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

end FP.Table.Count.Data
