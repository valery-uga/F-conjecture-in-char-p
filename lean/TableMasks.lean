import TableCost

/-! The four families of submask loops in §8.4. All tests use the full
corrected heights, including the complementary side in the last summand.
An indexing of the bits only enters in two symmetry-breaking tests. -/

namespace FP.Table
open Ties Ties.Flag Uniform

variable {α : Type}
def join (X Y : Mask α) : Mask α := fun x => X x || Y x
def meet (X Y : Mask α) : Mask α := fun x => X x && Y x
def minus (X Y : Mask α) : Mask α := fun x => X x && !Y x
def toggle (X Y : Mask α) : Mask α := fun x => X x != Y x
def Live (X : Mask α) := ∃ x, X x = true
def Apart (X Y : Mask α) := ∀ x, X x → Y x → False

structure Packing (α : Type) where
  code : Mask α → ℕ
  low : Mask α → α
  inside : ∀ X, Live X → X (low X)
  unique : Function.Injective code
  disjoint : ∀ X Y, Apart X Y → code (join X Y) = code X + code Y

variable (o : Packing α) (h : Mask α → ℤ)
def check (A B C D : Mask α) :=
  h A + h B + h C + h D ≤ h (join A B) + h (join A C) + h (join A D)

theorem exchange (A B C D : Mask α) :
    check h A B D C → check h A B C D := by unfold check;omega
theorem cycle (A B C D : Mask α) :
    check h A C D B → check h A B C D := by unfold check;omega
theorem apart_symm {X Y : Mask α} (ha : Apart X Y) : Apart Y X := fun x h₁ h₂ => ha x h₂ h₁
theorem live_join {X Y : Mask α} (hl : Live X) : Live (join X Y) := by
  obtain ⟨x,hx⟩ := hl
  exact ⟨x,by simp [join,hx]⟩
theorem join_sub_right (X Y : Mask α) : sub Y (join X Y) := by
  intro x hx; simp [join,hx]
theorem join_sub_left (X Y : Mask α) : sub X (join X Y) := by
  intro x hx; simp [join,hx]
theorem proper {X Y : Mask α} (ha : Apart X Y) (hl : Live Y) : X ≠ join X Y := by
  obtain ⟨x,hx⟩ := hl
  intro he
  exact ha x (by rw [he]; exact join_sub_right _ _ x hx) hx
theorem minus_join {X Y : Mask α} (ha : Apart X Y) : minus (join X Y) X = Y := by
  funext x
  have ht := ha x
  simp only [minus,join]
  cases he : X x <;> cases hf : Y x <;> simp [he,hf] at ht ⊢
theorem trim {X Y : Mask α} (ha : Apart X Y) : minus Y X = Y := by
  funext x
  have ht := ha x
  simp only [minus]
  cases he : X x <;> cases hf : Y x <;> simp [he,hf] at ht ⊢

variable (v : α → State)
theorem live_flag (hv : Part v) (i : Flag) : Live (flagSet v i) := by
  obtain ⟨x,hx⟩ := hv i
  exact ⟨x,by simp [flagSet,hx]⟩
theorem apart_flag (i j : Flag) (hij : i ≠ j) : Apart (flagSet v i) (flagSet v j) := by
  intro x
  simp [flagSet]
  exact fun h₁ h₂ => hij (h₁.symm.trans h₂)

theorem three_flags :
    opposite (flagSet v d) = join (flagSet v a) (join (flagSet v b) (flagSet v c)) := by
  funext x
  simp only [opposite,join,flagSet]
  cases (v x).f <;> rfl
theorem two_flags :
    opposite (join (flagSet v a) (flagSet v b)) = join (flagSet v c) (flagSet v d) := by
  funext x
  simp only [opposite,join,flagSet]
  cases (v x).f <;> rfl

theorem check_to_F (hs : ∀ X, h (opposite X) = h X)
    (hc : check h (flagSet v a) (flagSet v b) (flagSet v c) (flagSet v d)) : Fineq v h := by
  have he : join (flagSet v a) (flagSet v d) = opposite (BC ∘ v) := by
    funext x
    simp only [join,flagSet,opposite,BC,Function.comp_apply]
    cases (v x).f <;> rfl
  unfold check at hc
  rw [he,hs] at hc
  exact hc
theorem zero_to_F (hs : ∀ X, h (opposite X) = h X)
    (hc : check h (flagSet v d) (flagSet v a) (flagSet v b) (flagSet v c)) : Fineq v h := by
  have he : join (flagSet v d) (flagSet v a) = opposite (BC ∘ v) := by
    funext x
    simp only [join,flagSet,opposite,BC,Function.comp_apply]
    cases (v x).f <;> rfl
  have hf : join (flagSet v d) (flagSet v b) = opposite (AC ∘ v) := by
    funext x
    simp only [join,flagSet,opposite,AC,Function.comp_apply]
    cases (v x).f <;> rfl
  have hg : join (flagSet v d) (flagSet v c) = opposite (AB ∘ v) := by
    funext x
    simp only [join,flagSet,opposite,AB,Function.comp_apply]
    cases (v x).f <;> rfl
  unfold check at hc
  rw [he,hf,hg,hs,hs,hs] at hc
  simp only [Fineq,total]
  omega

/-- Remove one bit twice to enumerate each unordered decomposition. -/
def ZeroLoop (X : Mask α) :=
  ∀ R, Live R → sub R X → ¬R (o.low X) →
    ∀ B, Live B → sub B R → ¬B (o.low R) →
      check h (opposite X) (minus X R) B (minus R B)

theorem zero_rest (X A B C : Mask α)
    (loop : ZeroLoop o h X) (void : ¬join B C (o.low X))
    (hb : Live B) (hc : Live C) (hbc : Apart B C)
    (he : X = join A (join B C)) (ha : Apart A (join B C)) :
    check h (opposite X) A B C := by
  have hh := loop (join B C) (live_join hb) (by rw [he]; exact join_sub_right _ _) void
  have hp : minus X (join B C) = A := by
    rw [he,show join A (join B C) = join (join B C) A from by funext; simp [join,Bool.or_comm]]
    exact minus_join (apart_symm ha)
  by_cases hm : B (o.low (join B C))
  · have hh' := hh C hc (join_sub_right _ _) (hbc _ hm)
    rw [hp,show join B C = join C B from by funext; simp [join,Bool.or_comm],
      minus_join (apart_symm hbc)] at hh'
    exact exchange h _ _ _ _ hh'
  · have hh' := hh B hb (join_sub_left _ _) hm
    rwa [hp,minus_join hbc] at hh'

theorem zero_all (A B C X : Mask α)
    (loop : ZeroLoop o h X) (ha : Live A) (hb : Live B) (hc : Live C)
    (hab : Apart A B) (hac : Apart A C) (hbc : Apart B C)
    (he : X = join A (join B C)) :
    check h (opposite X) A B C := by
  have step : ∀ U V W : Mask α, Apart U V → Apart U W → Apart U (join V W) := by
    intro U V W huv huw x hx
    simp [join,show ¬V x from huv _ hx,show ¬W x from huw _ hx]
  have ht := o.inside X (by rw [he]; exact live_join ha)
  by_cases hm : A (o.low X)
  · exact zero_rest o h X A B C loop (step A B C hab hac _ hm) hb hc hbc he (step A B C hab hac)
  by_cases hn : B (o.low X)
  · have hs := step B C A hbc (apart_symm hab)
    apply cycle
    exact zero_rest o h X B C A loop (hs _ hn) hc ha (apart_symm hac)
      (by rw [he]; funext; simp [join,Bool.or_left_comm,Bool.or_comm]) hs
  have ho : C (o.low X) := by
    have hm' := congrFun he (o.low X)
    rw [hm'] at ht
    simpa [join,hm,hn] using ht
  have hs := step C A B (apart_symm hac) (apart_symm hbc)
  apply cycle;apply cycle
  exact zero_rest o h X C A B loop (hs _ ho) ha hb hab
    (by rw [he]; funext; simp [join,Bool.or_left_comm,Bool.or_comm]) hs

theorem zero_F (hv : Part v) (hs : ∀ X, h (opposite X) = h X)
    (loop : ZeroLoop o h (opposite (flagSet v d))) : Fineq v h := by
  have hh := zero_all o h _ _ _ _ loop (live_flag v hv a) (live_flag v hv b) (live_flag v hv c)
    (apart_flag _ _ _ (by decide)) (apart_flag _ _ _ (by decide))
    (apart_flag _ _ _ (by decide)) (three_flags v)
  rw [Metric.double] at hh
  exact zero_to_F h v hs hh

def OneLoop (A Z : Mask α) :=
  ∀ B, Live B → sub B (minus Z A) →
    let R := opposite (join A B)
    ∀ C, sub C R → C ≠ R → o.code R / 2 < o.code C → check h A B C (minus R C)

theorem one_all (hv : Part v) (hs : ∀ X, h (opposite X) = h X) (Z : Mask α)
    (loop : OneLoop o h (flagSet v a) Z) (hb : sub (flagSet v b) Z) : Fineq v h := by
  apply check_to_F _ _ hs
  have hh := loop _ (live_flag v hv b) (by
    intro x hx; simp [minus,hb x hx,show ¬flagSet v a x from apart_flag v b a (by decide) x hx])
  dsimp only at hh
  rw [two_flags] at hh
  have ha := apart_flag v c d (by decide)
  have he := o.disjoint _ _ ha
  have hn : o.code (flagSet v c) ≠ o.code (flagSet v d) := by
    obtain ⟨x,hx⟩ := live_flag v hv c
    intro hx'
    exact ha x hx (by rwa [←o.unique hx'])
  rcases lt_or_gt_of_ne hn with hl|hl
  · have hh' := hh _ (join_sub_right _ _) (by
      rw [show join (flagSet v c) (flagSet v d) = join (flagSet v d) (flagSet v c)
        from by funext; simp [join,Bool.or_comm]]
      exact proper (apart_symm ha) (live_flag v hv c)) (by omega)
    rw [show join (flagSet v c) (flagSet v d) = join (flagSet v d) (flagSet v c)
      from by funext; simp [join,Bool.or_comm],minus_join (apart_symm ha)] at hh'
    exact exchange _ _ _ _ _ hh'
  · have hh' := hh _ (join_sub_left _ _) (proper ha (live_flag v hv d)) (by omega)
    rwa [minus_join ha] at hh'

def NestedLoop (A X : Mask α) :=
  sub A X → let R := minus X A
            ∀ B, Live B → sub B R → B ≠ R → check h A B (minus R B) (opposite X)

theorem nested_all (hv : Part v) (hs : ∀ X, h (opposite X) = h X)
    (loop : NestedLoop h (flagSet v a) (opposite (flagSet v d))) : Fineq v h := by
  apply check_to_F _ _ hs
  have hh := loop (by rw [three_flags]; exact join_sub_left _ _)
  dsimp only at hh
  have ha : Apart (flagSet v a) (join (flagSet v b) (flagSet v c)) := by
    intro x hx
    simp [join,show ¬flagSet v b x from apart_flag v a b (by decide) x hx,
      show ¬flagSet v c x from apart_flag v a c (by decide) x hx]
  rw [Metric.double,three_flags,minus_join ha] at hh
  have hb := apart_flag v b c (by decide)
  have hh' := hh _ (live_flag v hv b) (join_sub_left _ _) (proper hb (live_flag v hv c))
  rwa [minus_join hb] at hh'

def CrossLoop (Z W : Mask α) :=
  ∀ X, sub X (toggle Z W) →
    ∀ Y, sub Y (minus (toggle Z W) X) →
      let ab := toggle Z X
      let ac := toggle W Y
      let ad := opposite (toggle (minus (toggle Z W) X) Y)
      let A := meet (meet ab ac) ad
      let B := minus ab A
      let C := minus ac A
      let D := minus ad A
      Live A → Live B → Live C → Live D → check h A B C D

theorem inverse (s : State) : allowed s →
    let U := s.z != s.w
    let X := AB s != s.z
    let Y := AC s != s.w
    (X → U) ∧ (Y → (U && !X)) ∧ (((U && !X) != Y) = BC s) := by
  rcases s with ⟨f,z,w⟩
  cases f <;> cases z <;> cases w <;> decide

theorem cancel (X Z : Mask α) : toggle Z (toggle X Z) = X := by
  funext x
  simp only [toggle]
  cases X x <;> cases Z x <;> rfl

theorem cross_all (hv : Part v) (hs : ∀ X, h (opposite X) = h X) (Z W : Mask α)
    (loop : CrossLoop h Z W) (ht : Tie (Metric.mark v Z W)) : Fineq v h := by
  apply check_to_F _ _ hs
  let X := toggle (AB ∘ v) Z
  let Y := toggle (AC ∘ v) W
  have hh := loop X (fun x => (inverse _ (ht x)).1) Y (fun x => (inverse _ (ht x)).2.1)
  dsimp only at hh
  have hd : toggle (minus (toggle Z W) X) Y = BC ∘ v :=
    funext fun x => (inverse _ (ht x)).2.2
  rw [hd,show toggle Z X = AB ∘ v from cancel _ _,show toggle W Y = AC ∘ v from cancel _ _] at hh
  have h₁ : meet (meet (AB ∘ v) (AC ∘ v)) (opposite (BC ∘ v)) = flagSet v a := by
    funext x
    simp only [meet,opposite,AB,AC,BC,flagSet,Function.comp_apply]
    cases (v x).f <;> rfl
  have h₂ : minus (AB ∘ v) (flagSet v a) = flagSet v b := by
    funext x
    simp only [minus,AB,flagSet,Function.comp_apply]
    cases (v x).f <;> rfl
  have h₃ : minus (AC ∘ v) (flagSet v a) = flagSet v c := by
    funext x
    simp only [minus,AC,flagSet,Function.comp_apply]
    cases (v x).f <;> rfl
  have h₄ : minus (opposite (BC ∘ v)) (flagSet v a) = flagSet v d := by
    funext x
    simp only [minus,opposite,BC,flagSet,Function.comp_apply]
    cases (v x).f <;> rfl
  rw [h₁,h₂,h₃,h₄] at hh
  exact hh (live_flag v hv a) (live_flag v hv b) (live_flag v hv c) (live_flag v hv d)

end FP.Table
