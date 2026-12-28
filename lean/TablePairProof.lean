import TablePairUnion
import TableCriticalSort

namespace FP.Table.Residual.PairUnion
open Uniform Ties Moves FP.Table.Residual.Tree FP.Table.Count FP.Table.Prime Finset
set_option autoImplicit false
variable {p : ℕ} [Fact p.Prime]
local notation "C" => Packing.code (bits p)
variable {d : Data} {f : ℕ → ℤ} {e : Metric (Blocks.Label (ZMod p))} {t : Metric.Correction (Blocks.Label (ZMod p))}
variable {X Y Z : Mask (Blocks.Label (ZMod p))}
set_option maxHeartbeats 3000000

theorem add_size (h : Apart X Y) :
    Ties.countLabels (join X Y) = Ties.countLabels X + Ties.countLabels Y := by
  simp only [countLabels,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have := h i
  cases hx : X i <;> cases hy : Y i <;> simp [join,hx,hy] at *

theorem evaluated (v : d.Verified p)
    (fast : ∀ X, f (C X) = e.h t X)
    (xy : Apart X Y) (xz : Apart X Z) (yz : Apart Y Z)
    (hle : Ties.countLabels X ≤ Ties.countLabels Y)
    (ht : 2*(Ties.countLabels X + Ties.countLabels Y + Ties.countLabels Z) ≤ d.n)
    (ok : evaluate f d.n (C (join X Y)) (C (join X Z))
      (Ties.countLabels (join X Y)) (Ties.countLabels (join X Z)) = true) :
    Triple (e.h t) X Y Z := by
  have bit : ∀ x y z : Bool, (x → y → False) → (x → z → False) → (y → z → False) →
      ((x || y) && (x || z)) = x ∧ ((x || y) && !(x || z)) = y ∧
      ((x || z) && !(x || y)) = z ∧ ((x || y) || (x || z)) = ((x || y) || z) := by decide
  have pt (i) := bit _ _ _ (xy i) (xz i) (yz i)
  have m : meet (join X Y) (join X Z) = X := funext fun i => (pt i).1
  have a : minus (join X Y) (join X Z) = Y := funext fun i => (pt i).2.1
  have b : minus (join X Z) (join X Y) = Z := funext fun i => (pt i).2.2.1
  have c : join (join X Y) (join X Z) = join (join X Y) Z := funext fun i => (pt i).2.2.2
  simp only [evaluate,←meet_code,m,pop_code v,add_size xy,add_size xz,
    if_pos (show 2*Ties.countLabels X ≤ Ties.countLabels X + Ties.countLabels Y ∧
      2*(Ties.countLabels X + Ties.countLabels Y + (Ties.countLabels X + Ties.countLabels Z)) ≤
      d.n + 2*Ties.countLabels X by omega),←code_minus,←code_join,a,b,c,fast,decide_eq_true_eq] at ok
  exact ok

theorem sufficient (v : d.Verified p)
    (fast : ∀ X, f (C X) = e.h t X)
    (inv : ∀ σ, Word Moves.Gen σ → ∀ X, e.h t (move σ X) = e.h t X)
    {keep : List (ℕ × ℕ)} {K : ℕ}
    (cover : ∀ U, e.Ordinary U → Live U → Critical (e.h t) t.M U →
      Ties.countLabels U ≤ K → Classified p U keep)
    (large : d.n ≤ 3*K) (width : ∀ u ∈ keep, d.n ≤ u.2 + 2*K+1)
    (tests : All d f keep)
    (xy : Apart X Y) (xz : Apart X Z) (yz : Apart Y Z)
    (ord : e.Ordinary (join (join X Y) Z)) (xl : Live X) (_yl : Live Y) (_zl : Live Z)
    (le : Ties.countLabels X ≤ Ties.countLabels Y) (le' : Ties.countLabels Y ≤ Ties.countLabels Z)
    (a : Critical (e.h t) t.M (join X Y)) (b : Critical (e.h t) t.M (join X Z)) :
    Triple (e.h t) X Y Z := by
  have az : Apart (join X Y) Z := by
    intro i hi hz
    rcases (Bool.or_eq_true _ _).mp hi with hx|hy
    · exact xz i hx hz
    · exact yz i hy hz
  have half : 2*(Ties.countLabels X + Ties.countLabels Y + Ties.countLabels Z) ≤ d.n := by
    have h := e.other_bound (join (join X Y) Z)
    have hc := complements (join (join X Y) Z)
    rw [Blocks.label_card,ZMod.card,←v.len,add_size az,add_size xy] at hc
    rw [ord,add_size az,add_size xy] at h
    unfold opposite at h
    omega
  obtain ⟨σ,hs,hu⟩ := cover _ (Loop.hereditary e ord (join_sub_left _ _))
    (live_join xl) a (by rw [add_size xy]; omega)
  have lw := width _ hu
  simp only [add_size xy] at lw
  have subz : sub (join X Z) (join (join X Y) Z) := by
    intro i h
    rcases (Bool.or_eq_true _ _).mp h with hx|hz
    · simp [join,hx]
    · simp [join,hz]
  obtain ⟨τ,ht,hv⟩ := cover _ (Loop.hereditary e ord subz)
    (live_join xl) b (by rw [add_size xz];omega)
  obtain ⟨j,hj⟩ := Data.full_group v ((Data.inverse_word ht).trans hs)
  have ok := tests _ hu _ hv (by simp only [add_size xy,add_size xz]; omega)
    (by simp only [add_size xy,add_size xz]; omega) j j.isLt
  simp only [run,permuted v,hj,move_trans,undo] at ok
  have count (A B : Mask (Blocks.Label (ZMod p))) : Ties.countLabels (join (move σ A) (move σ B)) =
      Ties.countLabels (join A B) := move_size σ (join A B)
  have mt : Triple (e.h t) (move σ X) (move σ Y) (move σ Z) := by
    apply evaluated (X:=move σ X) (Y:=move σ Y) (Z:=move σ Z) v fast (fun i => xy (σ.symm i)) (fun i => xz (σ.symm i))
      (fun i => yz (σ.symm i))
    · simpa only [move_size] using le
    · simpa only [move_size] using half
    · rw [count,count]
      exact ok
  change e.h t (move σ (join (join X Y) Z)) + e.h t (move σ X) +
    e.h t (move σ Y) + e.h t (move σ Z) ≤ e.h t (move σ (join X Y)) +
    e.h t (move σ (join X Z)) + e.h t (move σ (join Y Z)) at mt
  simpa only [Triple,inv σ hs] using mt

end FP.Table.Residual.PairUnion
