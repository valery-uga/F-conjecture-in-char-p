import TableCritical
import TableResidualDescent

/-! Reduction of the ordinary family to increasing triples.
Only the two critical unions containing the smallest flag are needed. -/
namespace FP.Table.Residual
open Uniform Ties
variable {α : Type} [Fintype α] [DecidableEq α]
variable {e : Metric α} {t : Metric.Correction α}

private structure Candidate (e : Metric α) (t : Metric.Correction α) (X Y Z : Mask α) : Prop where
  a : Apart X Y
  b : Apart X Z
  c : Apart Y Z
  ord : e.Ordinary (join (join X Y) Z)
  live : Live X ∧ Live Y ∧ Live Z
  six : Six (e.h t) X Y Z

variable {X Y Z : Mask α}

omit [DecidableEq α] in
private theorem Candidate.first (s : Candidate e t X Y Z) : Candidate e t Y X Z := by
  obtain ⟨a,b,c,d,f,g⟩ := s.six
  refine ⟨apart_symm s.a,s.c,s.b,?_,⟨s.live.2.1,s.live.1,s.live.2.2⟩,c,d,a,b,g,f⟩
  rw [show join Y X = join X Y by funext i; simp [join,Bool.or_comm]]
  exact s.ord

omit [DecidableEq α] in
private theorem Candidate.last (s : Candidate e t X Y Z) : Candidate e t X Z Y := by
  obtain ⟨a,b,c,d,f,g⟩ := s.six
  refine ⟨s.b,s.a,apart_symm s.c,?_,⟨s.live.1,s.live.2.2,s.live.2.1⟩,b,a,f,g,c,d⟩
  rw [show join (join X Z) Y = join (join X Y) Z by
    funext i; simp [join,Bool.or_comm,Bool.or_left_comm]]
  exact s.ord

omit [DecidableEq α] [Fintype α] in
private theorem necessary {h : Mask α → ℤ} (emp : h (fun _ => false) = 0)
    (bad : ¬ Triple h X Y Z) : Live X := by
  by_contra hl
  have he : X = (fun _ => false) := by
    funext i
    cases hh : X i
    · rfl
    exact (hl ⟨i,hh⟩).elim
  have hz (I : Mask α) : join (fun _ => false) I = I := by funext i; simp [join]
  apply bad
  rw [Triple,he,hz,hz,emp]
  omega

variable (sq : ∀ U, Loop.Global.Squares (e.h t) U)
  (emp : e.h t (fun _ => false) = 0)
  (tests : ∀ X Y Z, Apart X Y → Apart X Z → Apart Y Z →
    e.Ordinary (join (join X Y) Z) → Live X → Live Y → Live Z →
    countLabels X ≤ countLabels Y → countLabels Y ≤ countLabels Z →
    Critical (e.h t) t.M (join X Y) → Critical (e.h t) t.M (join X Z) → Triple (e.h t) X Y Z)
include sq emp tests

private theorem sorted (s : Candidate e t X Y Z) : Triple (e.h t) X Y Z := by
  have solve {A B C : Mask α} (u : Candidate e t A B C)
      (a : countLabels A ≤ countLabels B) (b : countLabels B ≤ countLabels C) :
      Triple (e.h t) A B C := by
    obtain ⟨ab,ac,ba,_,ca,_⟩ := u.six
    exact tests A B C u.a u.b u.c u.ord u.live.1 u.live.2.1 u.live.2.2 a b
      (critical sq emp u.a ab ba) (critical sq emp u.b ac ca)
  have smallest {A B C : Mask α} (u : Candidate e t A B C)
      (a : countLabels A ≤ countLabels B) (b : countLabels A ≤ countLabels C) :
      Triple (e.h t) A B C := by
    rcases le_total (countLabels B) (countLabels C) with h|h
    · exact solve u a h
    exact (tail _ _ _).mpr (solve u.last b h)
  rcases le_total (countLabels X) (countLabels Y) with h|h
  · rcases le_total (countLabels X) (countLabels Z) with k|k
    · exact smallest s h k
    exact (tail _ _ _).mpr ((swap _ _ _).mpr (smallest s.last.first k (k.trans h)))
  rcases le_total (countLabels Y) (countLabels Z) with k|k
  · exact (swap _ _ _).mpr (smallest s.first h k)
  exact (tail _ _ _).mpr ((swap _ _ _).mpr (smallest s.last.first (k.trans h) k))

theorem sorted_zero (T : Mask α) (ord : e.Ordinary T) (R : Mask α) (hr : sub R T)
    (B : Mask α) (hb : sub B R) :
    Loop.Global.Residual (e.h t) (opposite T) (minus T R) B (minus R B) := by
  intro _ _ _
  let A := minus T R
  let C := minus R B
  have bit : ∀ t r b : Bool, (r → t) → (b → r) →
      let a := t && !r
      let c := r && !b
      (a → b → False) ∧ (a → c → False) ∧ (b → c → False) ∧
      ((a || b) || c) = t ∧ (!t || a) = !(b || c) ∧
      (!t || b) = !(a || c) ∧ (!t || c) = !(a || b) := by decide
  have h (i) := bit _ _ _ (hr i) (hb i)
  have all : join (join A B) C = T := funext fun i => (h i).2.2.2.1
  have ab : Apart A B := fun i => (h i).1
  have ac : Apart A C := fun i => (h i).2.1
  have bc : Apart B C := fun i => (h i).2.2.1
  have tri : Triple (e.h t) A B C := by
    apply descend sq A B C ab ac bc
    intro U V W hu hv hw six
    by_contra bad
    have hs : sub (join (join U V) W) T := by
      rw [←all]
      intro i hi
      rcases (Bool.or_eq_true _ _).mp hi with hh|hh
      · apply join_sub_left
        rcases (Bool.or_eq_true _ _).mp hh with h₁|h₁
        · exact join_sub_left _ _ i (hu i h₁)
        exact join_sub_right _ _ i (hv i h₁)
      exact join_sub_right _ _ i (hw i hh)
    apply bad
    refine sorted sq emp tests ⟨fun i a b => ab i (hu i a) (hv i b),
      fun i a b => ac i (hu i a) (hw i b),fun i a b => bc i (hv i a) (hw i b),
      Loop.hereditary e ord hs,⟨necessary emp bad,necessary emp (mt (swap _ _ _).mpr bad),
        necessary emp (mt (swap _ _ _).mpr (mt (tail _ _ _).mpr bad))⟩,six⟩
  unfold Triple at tri
  rw [all] at tri
  change check (e.h t) (opposite T) A B C
  rw [check,show join (opposite T) A = opposite (join B C) from funext fun i => (h i).2.2.2.2.1,
    show join (opposite T) B = opposite (join A C) from funext fun i => (h i).2.2.2.2.2.1,
    show join (opposite T) C = opposite (join A B) from funext fun i => (h i).2.2.2.2.2.2,
    e.h_symm,e.h_symm,e.h_symm,e.h_symm]
  omega

#print axioms sorted_zero
end FP.Table.Residual
