import TableResidualDescent
/-!
# Binary subdivision of a one-center inequality

For the fixed flag B, the function G(Y)=h(B)+h(Y)−h(B∪Y)
is increasing on masks disjoint from B. The triple inequality is
G(C)+G(D) ≤ G(C∪D). At each node L and R are upper bounds
for C and D, and E is a lower bound for their union.
-/
namespace FP.Table.Residual.Tree
open Uniform Ties Loop.Global
variable {α : Type} [Fintype α] [DecidableEq α]
variable {h : Mask α → ℤ} {B L R E : Mask α}

def G (h : Mask α → ℤ) (B Y : Mask α) := h B + h Y - h (join B Y)

def Cover (h : Mask α → ℤ) (B L R E : Mask α) :=
  ∀ C D, sub C L → sub D R → Apart B C → Apart B D → Apart C D →
    sub E (join C D) → Triple h B C D

omit [Fintype α] [DecidableEq α] in
theorem cover_swap (a : Cover h B L R E) : Cover h B R L E := by
  intro C D hc hd hbc hbd hcd he
  apply (tail B C D).mpr
  apply a D C hd hc hbd hbc (apart_symm hcd)
  rw [show join D C = join C D by funext i; simp [join,Bool.or_comm]]
  exact he

omit [Fintype α] [DecidableEq α] in
theorem triple_iff {C D : Mask α} :
    Triple h B C D ↔ G h B C + G h B D ≤ G h B (join C D) := by
  unfold Triple G
  rw [show join (join B C) D = join B (join C D) by funext; simp [join,Bool.or_assoc]]
  omega

theorem inc (sq : ∀ X, Squares h X) {X Y : Mask α} (hs : sub X Y)
    (ha : Apart B Y) : G h B X ≤ G h B Y := by
  have t := two_parts h sq (join B X) Y
  have bit : ∀ b x y : Bool, (x → y) → (b → y → False) →
      ((b || x) || y) = (b || y) ∧ ((b || x) && y) = x := by decide
  rw [show join (join B X) Y = join B Y from funext fun i => (bit _ _ _ (hs i) (ha i)).1,
    show meet (join B X) Y = X from funext fun i => (bit _ _ _ (hs i) (ha i)).2] at t
  unfold G
  omega

omit [Fintype α] [DecidableEq α] in
theorem union_apart {C D : Mask α} (hbc : Apart B C) (hbd : Apart B D) :
    Apart B (join C D) := fun i hb h => ((Bool.or_eq_true _ _).mp h).elim (hbc i hb) (hbd i hb)

theorem left (sq : ∀ X, Squares h X) (hl : Apart B L) (zero : G h B L ≤ 0) :
    Cover h B L R E := by
  intro C D hc _ hbc hbd _ _
  rw [triple_iff]
  have hh := inc sq hc hl
  have hi := inc sq (join_sub_right C D) (union_apart hbc hbd)
  omega

theorem upper (sq : ∀ X, Squares h X) (hl : Apart B L) (hr : Apart B R)
    (good : G h B L + G h B R ≤ G h B E) : Cover h B L R E := by
  intro C D hc hd hbc hbd _ he
  rw [triple_iff]
  exact (add_le_add (inc sq hc hl) (inc sq hd hr)).trans
    (good.trans (inc sq he (union_apart hbc hbd)))

omit [Fintype α] in
theorem branch (a : α) (no : Cover h B (minus L (mask {a})) R E)
    (yes : Cover h B L (minus R (mask {a})) (join E (mask {a}))) : Cover h B L R E := by
  intro C D hc hd hbc hbd hcd he
  by_cases p : C a
  · apply yes C D hc _ hbc hbd hcd
    · intro i hi
      rcases (Bool.or_eq_true _ _).mp hi with h|h
      · exact he i h
      simp [mask] at h
      subst i
      exact join_sub_left _ _ _ p
    · intro i hi
      have hn : i ≠ a := by intro h; subst i; exact hcd _ p hi
      simp [minus,mask,hd i hi,hn]
  · apply no C D _ hd hbc hbd hcd he
    intro i hi
    have hn : i ≠ a := by intro h;subst i; contradiction
    simp [minus,mask,hc i hi,hn]

omit [Fintype α] in
theorem shared (a : α) (no : Cover h B (minus L (mask {a})) L E) : Cover h B L L E := by
  apply branch a no
  intro C D hc hd hbc hbd hcd he
  exact cover_swap no C D hc hd hbc hbd hcd
    (fun i hi => he i (join_sub_left _ _ _ hi))

omit [Fintype α] [DecidableEq α] in
theorem crop (ha : Apart B L) (K : Mask α) : Apart B (minus L K) :=
  fun i hb hh => ha i hb ((Bool.and_eq_true _ _).mp hh).1

end FP.Table.Residual.Tree
