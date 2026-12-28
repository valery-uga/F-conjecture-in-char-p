import LogBound
import ProjectLiftSigns

/-! Sorting the actual recorded contacts (including all multiplicities)
before applying constancy of boundary degree. -/
namespace FP.ProjectLift
open FP.Projected FP.BoundaryPencil FP.Blocks Finset
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {T : Finset (Option F)}
local notation "q" => Fintype.card F

def kind (o : Option F → Option ↥T) : Sample.ContactIndex T → Kind ↥T
  | .inl (z,_) => .inl (o z)
  | .inr (i,_) => .inr i

omit [Field F] in
theorem count (o : Option F → Option ↥T) (u : Kind ↥T) :
    (∑ r : Sample.ContactIndex T, if kind o r = u then (1:ℤ) else 0) =
      expected o (q/2+1 : ℕ) u := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  unfold expected
  congr 1
  · apply sum_congr rfl
    intro z _
    change (∑ _ : Bool, if Sum.inl (o z) = u then (1 : ℤ) else 0) = _
    by_cases h : Sum.inl (o z) = u <;> simp [h]
  · apply sum_congr rfl
    intro i _
    change (∑ _ : Fin (q/2), if Sum.inr i = u then (1 : ℤ) else 0) = _
    by_cases h : Sum.inr i = u <;> simp [h]

def Sorted (o : Option F → Option ↥T) : Prop := ∀ r : Sample.ContactIndex T,
  match kind o r with
  | .inl z => ∀ i : ↥T, (∑ b : Bool, if (i,b) ∈ Sample.contacts T r then (1:ℤ) else 0) =
      1 - (if z = some i then 1 else 0)
  | .inr i => Sample.contacts T r = Sample.zeroPair T i

theorem sorted (o : Option F → Option ↥T) (ho : ∀ z i, o z = some i ↔ z = i.val) :
    Sorted o := by
  rintro (⟨z,b⟩|⟨i,h⟩)
  · intro i
    simp only [Sample.projected_mem,Sample.project,recorded,Sample.original,ho,FP.Blocks.mem]
    exact fiber_count z i.val (eps_sign b)
  · rfl

end
end FP.ProjectLift
