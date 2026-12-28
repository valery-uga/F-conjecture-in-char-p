import TableCount

/-! The orbit counts are exactly the lengths of the digit strings.
Every index is reached by a distinct representative. -/
namespace FP.Table.Count
open Uniform Ties Moves Lookup FP.Table.Prime Final Finset

variable {p : ℕ} [Fact p.Prime]
local notation "V" => Blocks.Label (ZMod p)
variable {d : Data} (v : d.Verified p)
  (hn : d.rows ≤ 32000) (hs : d.sizes.Nodup) (hc : d.certifiedSum = 2^d.n)

open scoped Classical
noncomputable def leaders (p : ℕ) [Fact p.Prime] :=
  univ.filter (Leader (bits p) Gen)

include v hn hs hc in
theorem total : (leaders p).card = d.rows := by
  let Y : Fin d.rows → Mask V := Data.rep d
  have inj : Function.Injective Y := by
    intro i j he
    exact (Data.sorted d v.strict).injective ((Data.rep_code v i).symm.trans
      ((congrArg (bits p).code he).trans (Data.rep_code v j)))
  have eq : leaders p = univ.image Y := by
    ext X
    rw [leaders,mem_filter,and_iff_right (mem_univ _),mem_image]
    constructor
    · intro hl
      obtain ⟨i,rfl⟩ := Data.representative v hn hs hc X hl
      exact ⟨i,mem_univ _,rfl⟩
    · rintro ⟨i,_,rfl⟩
      exact Data.minimal v _
  rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

include v hn hs hc in
theorem attained (i : ℕ) (hi : i < d.rows) :
    ∃ X, Leader (bits p) Gen X ∧ rank (bits p) Gen X = i := by
  let j : Fin d.rows := ⟨i,hi⟩
  have hl := Data.minimal v j
  refine ⟨Data.rep d j,hl,?_⟩
  rw [rank_leader _ _ _ hl,Data.rep_code v]
  exact Data.exact_count v hn hs hc i hi _ rfl

namespace P11
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
theorem orbits : (leaders 11).card = 3412 :=
  total verify (by decide) (by decide +kernel) mass

theorem maximum : ∃ X, (table11 (bits 11)).g X = 12 := by
  obtain ⟨X,_,hr⟩ := attained verify (by decide) (by decide +kernel) mass 3267 (by decide)
  refine ⟨X,?_⟩
  change Digits.coeff11 (rank (bits 11) Gen X) = 12
  rw [hr]
  decide +kernel
end P11

namespace P13
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
theorem orbits : (leaders 13).card = 31882 :=
  total verify (by decide) (by decide +kernel) mass

theorem maximum : ∃ X, (table13 (bits 13)).g X = 6 := by
  obtain ⟨X,_,hr⟩ := attained verify (by decide) (by decide +kernel) mass 13078 (by decide)
  refine ⟨X,?_⟩
  change Digits.coeff13 (rank (bits 13) Gen X) = 6
  rw [hr]
  decide +kernel
end P13
end FP.Table.Count
