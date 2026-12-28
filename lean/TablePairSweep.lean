import TablePairUnion

namespace FP.Table.Residual.PairUnion
open FP.Table.Count

def sweep (d : Data) (f : ℕ → ℤ) (keep : List (ℕ × ℕ)) :=
  keep.all fun u => keep.all fun v =>
    if u.2 ≤ v.2 ∧ u.2 + 2*v.2 ≤ d.n then
      (List.range d.num).all (run d f u v)
    else true

theorem sweep_sound {d : Data} {f : ℕ → ℤ} {keep : List (ℕ × ℕ)}
    (ok : sweep d f keep = true) : All d f keep := by
  intro u hu v hv h₁ h₂ j hj
  have t := List.all_eq_true.mp (List.all_eq_true.mp ok u hu) v hv
  rw [if_pos ⟨h₁,h₂⟩] at t
  exact List.all_eq_true.mp t j (List.mem_range.mpr hj)

end FP.Table.Residual.PairUnion
