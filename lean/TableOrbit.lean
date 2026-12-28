import TableMasks

/-! Orbit minimization and coverage of the finite tests in §8.4.
The ambient permutations need not act freely. In particular, a split
fixed up to complement does not require a separate orbit convention. -/

namespace FP.Table
open Ties Ties.Flag Uniform Finset

variable {α : Type}
abbrev Perm (α : Type) := α ≃ α
def move (σ : Perm α) (X : Mask α) : Mask α := X ∘ σ.symm
def permute (σ : Perm α) (v : α → State) : α → State := v ∘ σ.symm

theorem move_opposite (σ : Perm α) (X : Mask α) :
    move σ (opposite X) = opposite (move σ X) := rfl

theorem move_id (X : Mask α) : move (Equiv.refl α) X = X := rfl

theorem move_trans (σ τ : Perm α) (X : Mask α) :
    move (σ.trans τ) X = move τ (move σ X) := rfl

theorem undo (σ : Perm α) (X : Mask α) : move σ.symm (move σ X) = X := by
  funext x; simp [move]

theorem move_part (σ : Perm α) (v : α → State) (hv : Part v) : Part (permute σ v) := by
  intro i
  obtain ⟨x,hx⟩ := hv i
  exact ⟨σ x,by simpa [permute] using hx⟩

theorem move_sub (σ : Perm α) {X Y : Mask α} (hs : sub X Y) : sub (move σ X) (move σ Y) :=
  fun x => hs (σ.symm x)

variable [Fintype α]

theorem move_size (σ : Perm α) (X : Mask α) : countLabels (move σ X) = countLabels X :=
  σ.symm.sum_comp (fun x => (X x).toNat)

theorem move_dist (σ : Perm α) (X Y : Mask α) : dist (move σ X) (move σ Y) = dist X Y :=
  move_size σ (toggle X Y)

theorem three_le (v : α → State) (hv : Part v) :
    3 ≤ countLabels (opposite (flagSet v d)) := by
  classical
  obtain ⟨x,hx⟩ := hv a
  obtain ⟨y,hy⟩ := hv b
  obtain ⟨z,hz⟩ := hv c
  have hxy : x ≠ y := by intro he; subst y; simp [hx] at hy
  have hxz : x ≠ z := by intro he; subst z; simp [hx] at hz
  have hyz : y ≠ z := by intro he; subst z; simp [hy] at hz
  rw [count_filter,←show ({x,y,z} : Finset α).card = 3 by simp [hxy,hxz,hyz]]
  apply card_le_card
  intro t ht
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl <;> simp [opposite,flagSet,hx,hy,hz]

namespace Metric
variable (e : Metric α) (t : Correction α)

structure Motion (σ : Perm α) : Prop where
  cost : ∀ X, e.r (move σ X) = e.r X
  correction : ∀ X, t.g (move σ X) = t.g X

theorem motion_of_centers (σ : Perm α)
    (centers : ∀ Z, move σ Z ∈ e.C ↔ Z ∈ e.C)
    (g : ∀ X, t.g (move σ X) = t.g X) : e.Motion t σ := by
  have step : ∀ τ : Perm α, (∀ Z ∈ e.C, move τ Z ∈ e.C) →
      ∀ X, e.r (move τ X) ≤ e.r X := by
    intro τ hτ X
    rcases e.attains X with h|h|⟨Z,hz,h⟩
    · exact (e.bound _).trans_eq ((move_size τ X).trans h.symm)
    · exact (e.other_bound _).trans_eq ((move_size τ (opposite X)).trans h.symm)
    · have hs := e.near (move τ X) _ (hτ _ hz)
      rw [move_dist] at hs
      exact hs.trans_eq h.symm
  refine ⟨fun X => le_antisymm (step σ (fun Z hz => (centers Z).mpr hz) X) ?_, g⟩
  have ht : ∀ Z ∈ e.C, move σ.symm Z ∈ e.C := by
    intro Z hz
    rw [←centers,show move σ (move σ.symm Z) = Z from undo σ.symm Z]
    exact hz
  simpa only [undo] using step σ.symm ht (move σ X)

theorem no_motion : e.Motion t (Equiv.refl α) := ⟨fun _ => rfl,fun _ => rfl⟩

variable {e t} {σ τ : Perm α}
theorem Motion.trans (hσ : e.Motion t σ) (hτ : e.Motion t τ) : e.Motion t (σ.trans τ) :=
  ⟨fun X => (hτ.cost (move σ X)).trans (hσ.cost X),fun X => (hτ.correction (move σ X)).trans (hσ.correction X)⟩

theorem Motion.symm (hσ : e.Motion t σ) : e.Motion t σ.symm := by
  have hw (X : Mask α) : move σ (move σ.symm X) = X := undo σ.symm X
  exact ⟨fun X => by rw [←hσ.cost (move σ.symm X),hw],
    fun X => by rw [←hσ.correction (move σ.symm X),hw]⟩

theorem Motion.height (hσ : e.Motion t σ) (X : Mask α) : e.h t (move σ X) = e.h t X := by
  unfold h;rw [hσ.cost,hσ.correction]

theorem Motion.transfer (hσ : e.Motion t σ) (v : α → State)
    (hf : Fineq (permute σ v) (e.h t)) : Fineq v (e.h t) := by
  change total (fun i => e.h t (move σ (flagSet v i))) ≤ e.h t (move σ (AB ∘ v)) +
    e.h t (move σ (AC ∘ v)) + e.h t (move σ (BC ∘ v)) at hf
  simpa only [Fineq,hσ.height] using hf

theorem Motion.at_center (hσ : e.Motion t σ) {X Z : Mask α} (hx : e.At X Z) :
    e.At (move σ X) (move σ Z) := by
  unfold At; rw [hσ.cost,move_dist]; exact hx

theorem Motion.ordinary (hσ : e.Motion t σ) {X : Mask α} (hx : e.Ordinary X) :
    e.Ordinary (move σ X) := by
  unfold Ordinary;rw [hσ.cost,move_size]; exact hx

end Metric

/-- Words in the generators. The forward orbit is enough for the search. -/
inductive Word (G : Perm α → Prop) : Perm α → Prop where
  | empty : Word G (Equiv.refl α)
  | next {σ τ : Perm α} : Word G σ → G τ → Word G (σ.trans τ)

omit [Fintype α] in
theorem Word.trans {G : Perm α → Prop} {σ τ : Perm α} (hσ : Word G σ) (hτ : Word G τ) :
    Word G (σ.trans τ) := by
  induction hτ with
  | empty => exact hσ
  | next _ hg ih => exact ih.next hg

variable (o : Packing α)
def Leader (G : Perm α → Prop) (X : Mask α) :=
  ∀ σ, Word G σ → o.code X ≤ o.code (move σ X) ∧ o.code X ≤ o.code (opposite (move σ X))

def Local (H : Perm α → Prop) (X : Mask α) :=
  ∀ σ, H σ → o.code X ≤ o.code (move σ X)

omit [Fintype α] in
theorem best (P : Perm α → Prop) (hi : P (Equiv.refl α)) (f : Perm α → ℕ) :
    ∃ σ, P σ ∧ ∀ τ, P τ → f σ ≤ f τ := by
  classical
  have h : ∃ n, ∃ σ, P σ ∧ f σ = n := ⟨_,_,hi,rfl⟩
  obtain ⟨σ,hσ,he⟩ := Nat.find_spec h
  exact ⟨σ,hσ,fun τ ht => he.trans_le (Nat.find_min' h ⟨τ,ht,rfl⟩)⟩

omit [Fintype α] in
theorem best_global (G : Perm α → Prop) (X : Mask α) :
    ∃ σ, Word G σ ∧ (Leader o G (move σ X) ∨ Leader o G (opposite (move σ X))) := by
  obtain ⟨σ,hw,hs⟩ := best (Word G) .empty (fun τ =>
    min (o.code (move τ X)) (o.code (opposite (move τ X))))
  refine ⟨σ,hw,?_⟩
  rcases le_total (o.code (move σ X)) (o.code (opposite (move σ X))) with h|h
  · left
    intro τ hτ
    have hh := hs _ (hw.trans hτ)
    rw [min_eq_left h,le_min_iff] at hh
    exact hh
  · right
    intro τ hτ
    have hh := hs _ (hw.trans hτ)
    rw [min_eq_right h,le_min_iff] at hh
    rw [move_opposite,Metric.double]
    exact hh.symm

/-- The predicates G and H select the generators and the affine maps.
N selects the two nested centers at infinity. P selects the two small
centers and their complements at zero. -/
structure System (α : Type) where
  G : Perm α → Prop
  H : Perm α → Prop
  N : Bool → Mask α
  P : Bool → Bool → Mask α

namespace System
variable (s : System α) (e : Metric α) (t : Metric.Correction α)

structure Symmetry : Prop where
  gen : ∀ σ, s.G σ → e.Motion t σ
  affine : ∀ σ, s.H σ → Word s.G σ ∧ ∀ i, move σ (s.N i) = s.N i
  near : ∀ Z ∈ e.C, ∀ W ∈ e.C, sub Z W → ∃ σ i j, Word s.G σ ∧ (i = false ∨ j = true) ∧
    move σ (s.N i) = Z ∧ move σ (s.N j) = W
  far : ∀ Z ∈ e.C, ∀ W ∈ e.C, dist Z W = 2*e.k → ∃ σ i j l, Word s.G σ ∧
    move σ (s.N i) = Z ∧ move σ (s.P j l) = W

/-- Exactly the outer selection conditions of the four loops. -/
structure Tests : Prop where
  zero : ∀ X, e.Ordinary X → 3 ≤ countLabels X → countLabels X ≤ countLabels (opposite X) →
    (Leader o s.G X ∨ Leader o s.G (opposite X)) → ZeroLoop o (e.h t) X
  one : ∀ i A, e.At A (s.N i) → Local o s.H A → OneLoop o (e.h t) A (s.N i)
  nested : ∀ i j, (i = false ∨ j = true) → ∀ A X, e.At A (s.N i) → Local o s.H A →
    e.At X (s.N j) → NestedLoop (e.h t) A X
  cross : ∀ i j l, CrossLoop (e.h t) (s.N i) (s.P j l)

variable {s e t}

theorem Symmetry.motion (hs : s.Symmetry e t) {σ : Perm α} (hw : Word s.G σ) :
    e.Motion t σ := by
  induction hw with
  | empty => exact e.no_motion t
  | next _ hg ih => exact ih.trans (hs.gen _ hg)

theorem Symmetry.minimize (hs : s.Symmetry e t) (A : Mask α) :
    ∃ τ, e.Motion t τ ∧ (∀ i, move τ (s.N i) = s.N i) ∧ Local o s.H (move τ A) := by
  let P := fun τ => Word s.G τ ∧ ∀ i, move τ (s.N i) = s.N i
  obtain ⟨τ,⟨hw,hfix⟩,hmin⟩ := best P ⟨.empty,fun _ => rfl⟩ (fun σ => o.code (move σ A))
  refine ⟨τ,hs.motion hw,hfix,?_⟩
  intro σ hσ
  obtain ⟨hw',hfix'⟩ := hs.affine σ hσ
  exact hmin (τ.trans σ) ⟨hw.trans hw',fun i => by rw [move_trans,hfix,hfix']⟩

theorem Symmetry.normalize (hs : s.Symmetry e t) {Z W : Mask α} (hz : Z ∈ e.C)
    (hw : W ∈ e.C) (hsub : sub Z W) (A : Mask α) :
    ∃ τ i j, e.Motion t τ ∧ (i = false ∨ j = true) ∧ move τ Z = s.N i ∧
      move τ W = s.N j ∧ Local o s.H (move τ A) := by
  obtain ⟨σ,i,j,hσ,hij,rfl,rfl⟩ := hs.near _ hz _ hw hsub
  obtain ⟨τ,hτ,fix,hl⟩ := hs.minimize o (move σ.symm A)
  refine ⟨σ.symm.trans τ,i,j,(hs.motion hσ).symm.trans hτ,hij,?_,?_,hl⟩ <;>
    rw [move_trans,undo,fix]

theorem checks (hs : s.Symmetry e t) (ht : Tests o s e t) : e.Checks t := by
  intro v hv hbranch _
  cases hbranch with
  | zero hx =>
    obtain ⟨σ,hw,hl⟩ := best_global o s.G (opposite (flagSet v d))
    have hσ := hs.motion hw
    have hp := move_part σ v hv
    apply hσ.transfer
    apply zero_F o _ _ hp (e.h_symm t)
    have hy := hσ.ordinary hx
    apply ht.zero _ hy (three_le _ hp) _ hl
    exact hy.ge.trans (e.other_bound _)
  | one Z hz ha hb =>
    obtain ⟨σ,i,_,hσ,_,he,_,hl⟩ := hs.normalize o hz hz (fun _ hh => hh) (flagSet v a)
    have ha' := hσ.at_center ha
    have hb' := move_sub σ hb
    rw [he] at ha' hb'
    apply hσ.transfer
    exact one_all o _ _ (move_part σ v hv) (e.h_symm t) _ (ht.one i _ ha' hl) hb'
  | nested Z W hz hw hsub ha hx =>
    obtain ⟨σ,i,j,hσ,hij,he,hf,hl⟩ := hs.normalize o hz hw hsub (flagSet v a)
    have ha' := hσ.at_center ha
    have hx' := hσ.at_center hx
    rw [he] at ha'
    rw [hf] at hx'
    apply hσ.transfer
    exact nested_all _ _ (move_part σ v hv) (e.h_symm t) (ht.nested i j hij _ _ ha' hl hx')
  | cross Z W hz hw hd hTie =>
    obtain ⟨σ,i,j,l,hσ,rfl,rfl⟩ := hs.far _ hz _ hw hd
    apply (hs.motion hσ).symm.transfer
    apply cross_all _ _ (move_part σ.symm v hv) (e.h_symm t) _ _ (ht.cross i j l)
    have tie : Tie (Metric.mark (permute σ.symm v)
        (move σ.symm (move σ (s.N i))) (move σ.symm (move σ (s.P j l)))) :=
      fun x => hTie (σ x)
    rwa [undo,undo] at tie

theorem all_f [DecidableEq α] (hs : s.Symmetry e t) (ht : Tests o s e t) :
    AllF (e.divisor t) := e.all_f t (checks o hs ht)

end System
end FP.Table
