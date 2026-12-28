import TableResidualRoutes
/-! The nested residual inequalities at q=13 require only elementary
squares. The positive middle correction is exactly one. Every split
of that middle mask has a strict integral submodularity gap. -/
namespace FP.Table.Residual.Q13
open Uniform Uniform.Odd Ties Blocks FP.Table.Count Moves Lookup Final FP.Table.Prime Digits
open FP.Table.Count.P13 Endpoint
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local notation "V" => Label (ZMod 13)
local notation "E" => Odd.metric odd13 enough
local notation "T" => table13 (bits 13)
local notation "S" => system (ZMod 13)
local notation "H" => Metric.h E T

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000


theorem classify (sq : ∀ X, Loop.Global.Squares H X)
    {A X : Mask V} (hs : sub A X)
    (r : Fin d.rows) (hr : r.val ∈ list13) (he : minus X A = Data.rep d r)
    {y : V} {i j : Bool} (hij : i = false ∨ j = true)
    (h₁ : countLabels (minus (good y i) A) ≤ budget 13 i)
    (h₂ : countLabels (minus X (good y j)) ≤ ((if j then 13 else 13+2)-(13/2+1))/2) :
    coeff13 r = 1 ∧ Atomic H A (Data.rep d r) := by
  have hp := possible_of hij h₁ h₂ he
  obtain ⟨one,hz,hw,unique,bot,top⟩ := checked r hr i j y hp
  refine ⟨one,?_⟩
  have h₃ : countLabels (minus X (good y j)) ≤ budget 13 (!j) := by cases j <;> exact h₂
  have ha := apart_diff he
  rcases choices hs he h₁ h₃ hz hw unique with h|h
  · rw [h] at ha ⊢
    exact reduce sq ha bot
  · rw [h] at ha ⊢
    exact reduce sq ha top

theorem gap (sq : ∀ X, Loop.Global.Squares H X)
    {A X B : Mask V} (hs : sub A X) (hb : sub B (minus X A)) (live : Live B)
    (ne : B ≠ minus X A) (atomic : Atomic H A (minus X A)) :
    H X + H A < H (join A B) + H (join A (minus (minus X A) B)) := by
  have he : join A (minus X A) = X := by
    funext i
    exact (show ∀ a x : Bool, (a → x) → (a || (x && !a)) = x by decide) _ _ (hs i)
  have bits : ∀ a x b : Bool, (a → x) → (b → (x && !a)) →
      ((a || b) || (a || ((x && !a) && !b))) = x ∧
      ((a || b) && (a || ((x && !a) && !b))) = a := by decide
  have hi := Loop.Global.two_parts H sq (join A B) (join A (minus (minus X A) B))
  rw [show join (join A B) (join A (minus (minus X A) B)) = X
      from funext fun i => (bits _ _ _ (hs i) (hb i)).1,
    show meet (join A B) (join A (minus (minus X A) B)) = A
      from funext fun i => (bits _ _ _ (hs i) (hb i)).2] at hi
  refine lt_of_le_of_ne hi ?_
  intro eq
  rcases atomic B hb (by unfold additive;rw [he,eq]) with hf|hf
  · obtain ⟨x,hx⟩ := live
    rw [hf] at hx
    contradiction
  exact ne hf

theorem split (sq : ∀ X, Loop.Global.Squares H X)
    {A X B : Mask V} (hs : sub A X) (hb : sub B (minus X A)) (live : Live B)
    (ne : B ≠ minus X A) (atomic : Atomic H A (minus X A))
    (hsize : countLabels (minus X A) ≤ 8) (hg : (T).g (minus X A) = 1) :
    check H A B (minus (minus X A) B) (opposite X) := by
  have hk : (E).k = 7 := by simp [Odd.metric]
  have sum : countLabels (minus X A) =
      countLabels B + countLabels (minus (minus X A) B) := by
    simp only [countLabels,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact (show ∀ b r : Bool, (b → r) → r.toNat = b.toNat+(r && !b).toNat by decide) _ _ (hb i)
  have ht : H B + H (minus (minus X A) B) ≤ H (minus X A) + 1 := by
    unfold Metric.h
    rw [small_ordinary _ _ (show countLabels B ≤ (E).k+1 by omega),
      small_ordinary _ _ (show countLabels (minus (minus X A) B) ≤ (E).k+1 by omega),
      small_ordinary _ _ (show countLabels (minus X A) ≤ (E).k+1 by omega),
      sum,Nat.cast_add,mul_add,hg]
    have := (T).lo B
    have := (T).lo (minus (minus X A) B)
    omega
  have hp := gap sq hs hb live ne atomic
  unfold check
  rw [ad,Metric.h_symm,Metric.h_symm]
  omega

theorem nested (sq : ∀ X, Loop.Global.Squares H X) {i j : Bool}
    (hij : i = false ∨ j = true) {A X : Mask V}
    (ha : (E).At A ((S).N i)) (hx : (E).At X ((S).N j)) (hs : sub A X)
    {B : Mask V} (live : Live B) (hb : sub B (minus X A)) (ne : B ≠ minus X A) :
    Loop.Global.Residual H A B (minus (minus X A) B) (opposite X) := by
  intro _ _ ht
  rw [ad,Metric.h_symm] at ht
  have hsize : countLabels (minus X A) ≤ 8 := by
    apply le_trans (bounds hij ha hx)
    split <;> decide
  have hk : (E).k = 7 := by simp [Odd.metric]
  have hpos := positive (show countLabels (minus X A) ≤ (E).k+1 from by omega) hb ht
  obtain ⟨σ,hw,r,hr,he⟩ := reach verify (by decide) (by decide +kernel) mass support13 hsize hpos
  obtain ⟨y,h₁,h₂⟩ := after_move (by decide +kernel) sym ha hx hw
  obtain ⟨one,htree⟩ := classify sq (move_sub σ hs) r hr he (y:=y) hij h₁ h₂
  have hg : (T).g (minus X A) = 1 := by
    change coeff13 (rank (bits 13) Gen (minus X A)) = 1
    rw [←rank_move _ _ _ hw,he,at_rank verify (by decide) (by decide +kernel) mass]
    exact one
  rw [←he] at htree
  exact split sq hs hb live ne (pull (sym.motion hw).height htree) hsize hg

#print axioms nested
end FP.Table.Residual.Q13
