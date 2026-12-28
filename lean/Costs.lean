import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-! §8.2. Cost and correction comparisons for the normalized flag orders in
the proof.  For nested centers Z ⊆ W the three columns are Z, W ∖ Z and Wᶜ.
One center or no centers need only some of these columns. -/
namespace FP.Costs
open Finset

inductive Flag | a | b | c | d deriving DecidableEq
inductive Column | z | mid | out deriving DecidableEq
open Flag Column
abbrev Cell := Flag × Column
abbrev Side := Cell → Bool

def A : Side := fun s => s.1 == a
def B : Side := fun s => s.1 == b
def C : Side := fun s => s.1 == c
def D : Side := fun s => s.1 == d
def AB : Side := fun s => A s || B s
def AC : Side := fun s => A s || C s
def AD : Side := fun s => A s || D s
def BC : Side := fun s => B s || C s
def BD : Side := fun s => B s || D s
def ABC : Side := fun s => !D s
def Z : Side := fun s => s.2 == z
def W : Side := fun s => s.2 != out

abbrev Query := Side → Bool
def contained (H : Query) (I : Side) := !H (fun s => !I s)
def indicator (H : Query) (Y I : Side) :=
  H Y && H (fun s => !Y s) &&
    (!H (fun s => Y s && I s) || !H (fun s => !Y s && !I s))

def noGain (H : Query) : Prop :=
  (contained H AB).toInt + (contained H AC).toInt + (contained H BC).toInt ≤
    (contained H A).toInt + (contained H B).toInt +
    (contained H C).toInt + (contained H ABC).toInt

def oneGain (H : Query) : Prop :=
  (indicator H Z AB).toInt + (contained H BC).toInt + (contained H BD).toInt ≤
    (indicator H Z A).toInt + (contained H B).toInt +
    (contained H C).toInt + (contained H D).toInt

def nestedGain (H : Query) : Prop :=
  (indicator H Z AB).toInt + (indicator H W AC).toInt + (contained H BC).toInt ≤
    (indicator H Z A).toInt + (indicator H W ABC).toInt +
    (contained H B).toInt + (contained H C).toInt

private def probe (az am ao bz bm bo cz cm co dz dm dO : Bool) : Query := fun P =>
  (az && P (a,z)) || (am && P (a,mid)) || (ao && P (a,out)) ||
  (bz && P (b,z)) || (bm && P (b,mid)) || (bo && P (b,out)) ||
  (cz && P (c,z)) || (cm && P (c,mid)) || (co && P (c,out)) ||
  (dz && P (d,z)) || (dm && P (d,mid)) || (dO && P (d,out))

/-- The size bounds force T to meet each of these two sets. -/
def outsideLeft : Side := fun s => (A s && Z s) || !W s
def outsideRight : Side := fun s => (D s && !W s) || Z s

private instance (H : Query) : Decidable (noGain H) := by unfold noGain; infer_instance
private instance (H : Query) : Decidable (oneGain H) := by unfold oneGain; infer_instance
private instance (H : Query) : Decidable (nestedGain H) := by unfold nestedGain; infer_instance

set_option maxHeartbeats 10000000 in
private theorem testNested :
    ∀ az am ao bz bo cz cm co dz dm dO : Bool,
      let H := probe az am ao bz false bo cz cm co dz dm dO
      H outsideLeft → H outsideRight → nestedGain H := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem testOne :
    ∀ az am ao bz cz cm co dz dm dO : Bool,
      let H := probe az am ao bz false false cz cm co dz dm dO
      H (fun s => A s || !Z s) → oneGain H := by
  decide +kernel

set_option maxHeartbeats 10000000 in
private theorem testNone :
    ∀ az am ao bz bm bo cz cm co dz dm dO : Bool,
      let H := probe az am ao bz bm bo cz cm co dz dm dO
      H (fun _ => true) → noGain H := by
  decide +kernel

variable {α β : Type*} (u : α → Cell)

def hits (T : Finset α) : Query := fun I => decide (∃ i ∈ T, I (u i) = true)
def occurs (T : Finset α) (s : Cell) := decide (∃ i ∈ T, u i = s)

theorem inside_iff (T : Finset α) (I : Side) :
    contained (hits u T) I = true ↔ ∀ x ∈ T, I (u x) = true := by
  simp [contained, hits]

theorem indicator_iff (T : Finset α) (Y I : Side) :
    indicator (hits u T) Y I = true ↔
      ((∃ x ∈ T, Y (u x) = true) ∧ (∃ x ∈ T, Y (u x) = false)) ∧
      ((∀ x ∈ T, Y (u x) = true → I (u x) = false) ∨
       (∀ x ∈ T, Y (u x) = false → I (u x) = true)) := by
  simp [indicator, hits]

private theorem reduce_query (T : Finset α) :
    hits u T = probe
      (occurs u T (a,z)) (occurs u T (a,mid)) (occurs u T (a,out))
      (occurs u T (b,z)) (occurs u T (b,mid)) (occurs u T (b,out))
      (occurs u T (c,z)) (occurs u T (c,mid)) (occurs u T (c,out))
      (occurs u T (d,z)) (occurs u T (d,mid)) (occurs u T (d,out)) := by
  funext P
  rw [Bool.eq_iff_iff]
  have h : hits u T P = true ↔ ∃ s, occurs u T s = true ∧ P s = true := by
    simp only [hits, occurs, decide_eq_true_eq]
    constructor
    · rintro ⟨x,hx,e⟩
      exact ⟨u x, ⟨x,hx,rfl⟩,e⟩
    · rintro ⟨_, ⟨x,hx,rfl⟩,e⟩
      exact ⟨x,hx,e⟩
  rw [h]
  simp only [probe, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨f,y⟩, h, e⟩
    cases f <;> cases y <;> simp [h,e]
  · rintro (((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h) <;> exact ⟨_,h⟩

variable [Fintype α]

def size (P : Side) := ∑ x, (P (u x)).toNat
def dist (I Y : Side) := size u (fun s => I s != Y s)

theorem size_card (P : Side) :
    size u P = (univ.filter (fun x => P (u x))).card := by
  unfold size
  refine Eq.trans ?_ (sum_boole (R := ℕ) (fun x => P (u x) = true) univ)
  apply sum_congr rfl
  intro i _
  cases P (u i) <;> rfl

theorem must_hit (T : Finset α) (P : Side) (small : size u (fun s => !P s) < T.card) :
    hits u T P = true := by
  rw [size_card] at small
  by_contra h
  simp [hits] at h
  exact (not_le_of_gt small) (card_le_card (fun i hi => by simp [h i hi]))

theorem gain_none (T : Finset α) (hne : 0 < T.card) : noGain (hits u T) := by
  have h := must_hit u T (fun _ => true) (by simpa [size] using hne)
  rw [reduce_query] at h ⊢
  exact testNone _ _ _ _ _ _ _ _ _ _ _ _ h

def missing (Y I : Side) : Side := fun s => Y s && !I s
def gap : Side := fun s => W s && !Z s

theorem gain_one (T : Finset α) (bZ : ∀ x, B (u x) → Z (u x))
    (ha : size u (missing Z A) < T.card) : oneGain (hits u T) := by
  have h := must_hit u T (fun s => A s || !Z s) (by
    have e : (fun s => !(A s || !Z s)) = missing Z A := by
      funext s; simp [missing, Bool.and_comm]
    rwa [e])
  have bm : occurs u T (b,mid) = false := by
    simp only [occurs, decide_eq_false_iff_not]
    rintro ⟨i,_,hi⟩
    have := bZ i
    simp [hi, B, Z] at this
  have bo : occurs u T (b,out) = false := by
    simp only [occurs, decide_eq_false_iff_not]
    rintro ⟨i,_,hi⟩
    have := bZ i
    simp [hi, B, Z] at this
  rw [reduce_query, bm, bo] at h ⊢
  exact testOne _ _ _ _ _ _ _ _ _ _ h

theorem gain_nested (T : Finset α) (bG : ∀ x, B (u x) → gap (u x) = false)
    (ha : size u (missing Z A) + size u gap < T.card)
    (hd : size u (missing ABC W) + size u gap < T.card) : nestedGain (hits u T) := by
  have left : ∀ s, (!outsideLeft s).toNat =
      (missing Z A s).toNat + (gap s).toNat := by
    rintro ⟨f,y⟩; cases f <;> cases y <;> decide
  have right : ∀ s, (!outsideRight s).toNat =
      (missing ABC W s).toNat + (gap s).toNat := by
    rintro ⟨f,y⟩; cases f <;> cases y <;> decide
  have h := must_hit u T outsideLeft (by simpa only [size, left, sum_add_distrib] using ha)
  have e := must_hit u T outsideRight (by simpa only [size, right, sum_add_distrib] using hd)
  have bm : occurs u T (b,mid) = false := by
    simp only [occurs, decide_eq_false_iff_not]
    rintro ⟨i,_,hi⟩
    have := bG i
    simp [hi, B, gap, Z, W] at this
  rw [reduce_query, bm] at h e ⊢
  exact testNested _ _ _ _ _ _ _ _ _ _ _ h e

/-- The two bounds of (eq:close). -/
theorem close {I Y : Side} {k : ℕ} (lo : k + dist u I Y ≤ size u I)
    (hi : k + dist u I Y ≤ size u (fun s => !I s)) :
    2 * size u (missing Y I) + k ≤ size u Y ∧
    2 * size u (missing I Y) + k ≤ size u (fun s => !Y s) := by
  have a : ∀ i y : Bool, (i != y).toNat + y.toNat =
      i.toNat + ((y && !i).toNat + (y && !i).toNat) := by decide
  have b : ∀ i y : Bool, (i != y).toNat + (!y).toNat =
      (!i).toNat + ((i && !y).toNat + (i && !y).toNat) := by decide
  have ha := sum_congr (s₁ := (univ : Finset α)) rfl (fun i _ => a (I (u i)) (Y (u i)))
  have hb := sum_congr (s₁ := (univ : Finset α)) rfl (fun i _ => b (I (u i)) (Y (u i)))
  simp only [size, dist, missing, sum_add_distrib] at *
  omega

/-- The columns encode membership of each label in zero, one, or two
nested centers as needed in the case being considered. -/
structure Family (α β : Type*) [Fintype α] [Fintype β] where
  label : α → Cell
  k : ℕ
  hk : 6 ≤ k
  T : β → Finset α
  sizeT : ∀ i, k - 1 ≤ (T i).card
  w : β → ℤ
  hw : ∀ i, 0 ≤ w i

variable [Fintype β]

namespace Family
variable (e : Family α β)

def cap := 1 + ∑ i, e.w i
def M := 3 * e.cap

def bonus (P : Query → Bool) :=
  ∑ i, e.w i * (P (hits e.label (e.T i))).toInt

theorem bonus_bounds (P : Query → Bool) : 0 ≤ e.bonus P ∧ e.bonus P < e.cap := by
  have hlo : 0 ≤ e.bonus P := by
    apply sum_nonneg
    intro i _
    cases P (hits e.label (e.T i)) <;> simp [e.hw i]
  have hup : e.bonus P ≤ ∑ i, e.w i := by
    apply sum_le_sum
    intro i _
    cases P (hits e.label (e.T i)) <;> simp [e.hw i]
  unfold cap
  omega

theorem bonus_le {p q r X Y U V : Query → Bool}
    (h : ∀ i, let H := hits e.label (e.T i)
      (p H).toInt + (q H).toInt + (r H).toInt ≤
      (X H).toInt + (Y H).toInt + (U H).toInt + (V H).toInt) :
    e.bonus p + e.bonus q + e.bonus r ≤
      e.bonus X + e.bonus Y + e.bonus U + e.bonus V := by
  unfold bonus
  simp only [← sum_add_distrib, ← mul_add]
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (e.hw i))

structure Entry where
  cost : ℕ
  gain : ℤ
  lo : 0 ≤ gain
  hi : gain ≤ e.cap

def value (E : e.Entry) : ℤ := e.M * E.cost - E.gain

def ordinary (I : Side) : e.Entry :=
  let P := fun H => contained H I
  ⟨size e.label I, e.bonus P, (e.bonus_bounds P).1, le_of_lt (e.bonus_bounds P).2⟩

def center (I Y : Side) : e.Entry :=
  let P := fun H => indicator H Y I
  ⟨e.k + dist e.label I Y, 1 + e.bonus P,
    by have := (e.bonus_bounds P).1; omega,
    by have := (e.bonus_bounds P).2; omega⟩

/-- The defining bounds on h for the ordinary entries. -/
structure Height where
  h : Side → ℤ
  symm : ∀ I, h I = h (fun s => !I s)
  bound : ∀ I, h I ≤ e.value (e.ordinary I)

end Family

namespace Family.Height
variable {e : Family α β} (H : e.Height)

/-- Specifying that Y is a center supplies its size bounds and the
defining upper bound on h for entries located there. -/
structure IsCenter (Y : Side) : Prop where
  upper : size e.label Y ≤ 2*e.k + 1
  lower : size e.label (fun s => !Y s) ≤ 2*e.k + 1
  bound : ∀ I, H.h I ≤ e.value (e.center I Y)

def F : Prop := H.h A + H.h B + H.h C + H.h D ≤ H.h AB + H.h AC + H.h BC

def Bad (p q r : e.Entry) : Prop :=
  e.value p + e.value q + e.value r < H.h A + H.h B + H.h C + H.h D

variable {H} {p q r X Y U V : e.Entry}

/-- Cost comparison principle. Under a violation all flag choices cost
at least as much as the three pair entries. -/
theorem principle (v : H.Bad p q r)
    (x : H.h A ≤ e.value X) (y : H.h B ≤ e.value Y)
    (s : H.h C ≤ e.value U) (t : H.h D ≤ e.value V) :
    p.cost + q.cost + r.cost ≤ X.cost + Y.cost + U.cost + V.cost := by
  by_contra! h
  have g : p.gain + q.gain + r.gain ≤ e.M := by
    have := p.hi
    have := q.hi
    have := r.hi
    unfold M
    omega
  have nn : 0 ≤ e.M := by have := p.lo; have := p.hi; unfold M; omega
  have hs := mul_le_mul_of_nonneg_left
    (show (X.cost : ℤ) + Y.cost + U.cost + V.cost + 1 ≤ (p.cost : ℤ) + q.cost + r.cost
      from by omega) nn
  simp only [mul_add, mul_one] at hs
  have := X.lo
  have := Y.lo
  have := U.lo
  have := V.lo
  unfold Bad at v
  unfold value at v x y s t
  omega

/-- In the tie case a violation forces a strict correction deficit. -/
theorem deficit (v : H.Bad p q r)
    (x : H.h A ≤ e.value X) (y : H.h B ≤ e.value Y)
    (s : H.h C ≤ e.value U) (t : H.h D ≤ e.value V)
    (eq : p.cost + q.cost + r.cost = X.cost + Y.cost + U.cost + V.cost) :
    X.gain + Y.gain + U.gain + V.gain < p.gain + q.gain + r.gain := by
  have hs := congrArg (fun n : ℕ => e.M * (n : ℤ)) eq
  simp only [Nat.cast_add, mul_add] at hs
  unfold Bad at v
  unfold value at v x y s t
  omega

variable (H)

/-- The complementary ordinary entry is always available. -/
theorem other (I : Side) : H.h I ≤ e.value (e.ordinary (fun s => !I s)) :=
  le_trans (H.symm I).le (H.bound _)

theorem abc : H.h D = H.h ABC := H.symm D

theorem ad : H.h BC = H.h AD := by
  have h : (fun s => !BC s) = AD := by
    funext s; rcases s with ⟨f,y⟩; cases f <;> rfl
  rw [H.symm BC, h]

theorem bd : H.h AC = H.h BD := by
  have h : (fun s => !AC s) = BD := by
    funext s; rcases s with ⟨f,y⟩; cases f <;> rfl
  rw [H.symm AC, h]

end Family.Height

theorem empty_size {I : Side} (h : size u I = 0) : ∀ x, I (u x) = false := by
  simp [size] at h
  exact h

theorem star_cost :
    size u AB + size u AC + size u AD =
    size u A + size u B + size u C + size u D + 2 * size u A := by
  unfold size
  simp only [two_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases h : u i with ⟨f,y⟩
  cases f <;> rfl

theorem triangle_cost :
    size u AB + size u AC + size u BC =
    size u A + size u B + size u C + size u ABC := by
  unfold size
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases h : u i with ⟨f,y⟩
  cases f <;> rfl

theorem one_cost :
    dist u AB Z + size u BC + size u BD =
      dist u A Z + size u B + size u C + size u D + 2 * size u (missing B Z) := by
  unfold dist size
  simp only [two_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases h : u i with ⟨f,y⟩
  cases f <;> cases y <;> rfl

theorem nested_cost :
    dist u AB Z + dist u AC W + size u BC =
      dist u A Z + dist u ABC W + size u B + size u C +
        2 * size u (fun s => B s && gap s) := by
  unfold dist size
  simp only [two_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases h : u i with ⟨f,y⟩
  cases f <;> cases y <;> rfl

namespace Family.Height
variable {e : Family α β} (H : e.Height)

/-- No center entries. The three chosen sides have a common flag. -/
theorem ordinary_star (ha : 0 < size e.label A)
    (p : H.h AB = e.value (e.ordinary AB)) (q : H.h AC = e.value (e.ordinary AC))
    (r : H.h AD = e.value (e.ordinary AD)) : H.F := by
  unfold F
  rw [p, q, H.ad, r]
  apply le_of_not_gt
  intro v
  have h := principle (H := H) (p := e.ordinary AB) (q := e.ordinary AC)
    (r := e.ordinary AD) v (H.bound A) (H.bound B) (H.bound C) (H.bound D)
  simp only [ordinary] at h
  have := star_cost e.label
  omega

/-- No center entries. The three chosen sides form a triangle. -/
theorem ordinary_triangle
    (p : H.h AB = e.value (e.ordinary AB)) (q : H.h AC = e.value (e.ordinary AC))
    (r : H.h BC = e.value (e.ordinary BC)) : H.F := by
  unfold F
  rw [p, q, r]
  apply le_of_not_gt
  intro v
  have t : H.h D ≤ e.value (e.ordinary ABC) := le_trans H.abc.le (H.bound ABC)
  have h := deficit (H := H) (p := e.ordinary AB) (q := e.ordinary AC)
    (r := e.ordinary BC) v (H.bound A) (H.bound B) (H.bound C) t (triangle_cost e.label)
  apply (not_le_of_gt h)
  apply e.bonus_le (p := fun g => contained g AB)
    (q := fun g => contained g AC) (r := fun g => contained g BC)
    (X := fun g => contained g A) (Y := fun g => contained g B)
    (U := fun g => contained g C) (V := fun g => contained g ABC)
  intro i
  exact gain_none e.label (e.T i) (by have := e.sizeT i; have := e.hk; omega)

/-- One center entry. The proof derives minimal cost at A whenever a
violation persists. -/
theorem one (Y : H.IsCenter Z)
    (p : H.h AB = e.value (e.center AB Z)) (q : H.h BC = e.value (e.ordinary BC))
    (r : H.h BD = e.value (e.ordinary BD)) : H.F := by
  unfold F
  rw [p, H.bd, q, r, add_right_comm (e.value (e.center AB Z))]
  apply le_of_not_gt
  intro v
  have v' : H.Bad (e.center AB Z) (e.ordinary BC) (e.ordinary BD) := v
  have tie := principle v' (Y.bound A) (H.bound B) (H.bound C) (H.bound D)
  have lo := principle v' (H.bound A) (H.bound B) (H.bound C) (H.bound D)
  have hi := principle v' (H.other A) (H.bound B) (H.bound C) (H.bound D)
  simp only [ordinary, center] at tie lo hi
  have hc := one_cost e.label
  have bZ : ∀ x, B (e.label x) → Z (e.label x) := by
    have h := empty_size e.label (I := missing B Z) (by omega)
    intro x hx
    simpa [missing, hx] using h x
  have ha := (close e.label (I := A) (Y := Z) (k := e.k) (by omega) (by omega)).1
  have de := deficit v' (Y.bound A) (H.bound B) (H.bound C) (H.bound D)
    (by simp only [ordinary, center]; omega)
  simp only [ordinary, center] at de
  have gain := e.bonus_le (p := fun h => indicator h Z AB)
    (q := fun h => contained h BC) (r := fun h => contained h BD)
    (X := fun h => indicator h Z A) (Y := fun h => contained h B)
    (U := fun h => contained h C) (V := fun h => contained h D)
    (fun i => gain_one e.label (e.T i) bZ (by
      have := e.sizeT i; have := e.hk; have := Y.upper; omega))
  omega

/-- The nested-center case, including the size estimates for the two
minimal flag entries and the full weighted correction comparison. -/
theorem nested (hk : 9 ≤ e.k) (hg : size e.label gap ≤ 2)
    (Y : H.IsCenter Z) (U : H.IsCenter W)
    (p : H.h AB = e.value (e.center AB Z)) (q : H.h AC = e.value (e.center AC W))
    (r : H.h BC = e.value (e.ordinary BC)) : H.F := by
  unfold F
  rw [p, q, r]
  apply le_of_not_gt
  intro v
  have v' : H.Bad (e.center AB Z) (e.center AC W) (e.ordinary BC) := v
  have t : H.h D ≤ e.value (e.center ABC W) := le_trans H.abc.le (U.bound ABC)
  have tie := principle v' (Y.bound A) (H.bound B) (H.bound C) t
  have lo := principle v' (H.bound A) (H.bound B) (H.bound C) t
  have hi := principle v' (H.other A) (H.bound B) (H.bound C) t
  have lo' := principle v' (Y.bound A) (H.bound B) (H.bound C)
    (le_trans H.abc.le (H.bound ABC))
  have hi' := principle v' (Y.bound A) (H.bound B) (H.bound C)
    (le_trans H.abc.le (H.other ABC))
  simp only [ordinary, center] at tie lo hi lo' hi'
  have hc := nested_cost e.label
  have bG : ∀ x, B (e.label x) → gap (e.label x) = false := by
    have h := empty_size e.label (I := fun s => B s && gap s) (by omega)
    intro x hx
    simpa [hx] using h x
  have ha := (close e.label (I := A) (Y := Z) (k := e.k) (by omega) (by omega)).1
  have hd := (close e.label (I := ABC) (Y := W) (k := e.k) (by omega) (by omega)).2
  have de := deficit v' (Y.bound A) (H.bound B) (H.bound C) t
    (by simp only [ordinary, center]; omega)
  simp only [ordinary, center] at de
  have gain := e.bonus_le (p := fun h => indicator h Z AB)
    (q := fun h => indicator h W AC) (r := fun h => contained h BC)
    (X := fun h => indicator h Z A) (Y := fun h => indicator h W ABC)
    (U := fun h => contained h B) (V := fun h => contained h C)
    (fun i => gain_nested e.label (e.T i) bG (by
      have := e.sizeT i; have := Y.upper; omega) (by
      have := e.sizeT i; have := U.lower; omega))
  omega

end Family.Height
/- The remaining strict comparisons allow centers of arbitrary directions,
so a center is now a predicate on the labels themselves. -/
def distance (x y : α → Bool) := ∑ i, (x i != y i).toNat

theorem flags_cost :
    size u A + size u B + size u C + size u D = Fintype.card α := by
  unfold size
  have point (s : Cell) : (A s).toNat + (B s).toNat + (C s).toNat + (D s).toNat = 1 := by
    rcases s with ⟨f,y⟩; cases f <;> rfl
  simp only [← sum_add_distrib, point]
  simp

theorem distance_lower (X Y : α → Bool) :
    distance X Y ≤ distance (AB ∘ u) X + distance (AC ∘ u) Y + size u BC := by
  unfold distance size
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [Function.comp_apply]
  rcases h : u i with ⟨f,g⟩
  simp only [AB, AC, BC, A, B, C]
  cases f <;> cases X i <;> cases Y i <;> decide

/-- In a center, only the two labels of its zero pair fail to have
opposite membership to that of their partner. -/
def exceptions (σ : α ≃ α) (X : α → Bool) := ∑ i, (X i == X (σ i)).toNat

private def errors (s : Cell) (x y z₀ : Bool) :=
  (AB s != x).toNat + (AC s != y).toNat + (BC s != z₀).toNat

/-- Of the three pair sides, each label is in an even number. At partner
labels on which all three centers toggle, at least one error occurs. -/
private theorem parity (s t : Cell) (x y z₀ x' y' z' : Bool) :
    1 ≤ errors s x y z₀ + errors t x' y' z' +
      (x == x').toNat + (y == y').toNat + (z₀ == z').toNat := by
  rcases s with ⟨f,_⟩
  rcases t with ⟨g,_⟩
  revert x y z₀ x' y' z'
  simp only [errors, AB, AC, BC, A, B, C]
  cases f <;> cases g <;> decide +kernel

theorem parity_lower (σ : α ≃ α) (X Y R : α → Bool)
    (x : exceptions σ X ≤ 2) (y : exceptions σ Y ≤ 2) (r : exceptions σ R ≤ 2) :
    Fintype.card α ≤ 2 * (distance (AB ∘ u) X + distance (AC ∘ u) Y +
      distance (BC ∘ u) R) + 6 := by
  let E := fun i => errors (u i) (X i) (Y i) (R i)
  have tot : Fintype.card α ≤ (∑ i, E i) + (∑ i, E (σ i)) +
      exceptions σ X + exceptions σ Y + exceptions σ R := by
    unfold exceptions
    simp only [← sum_add_distrib]
    have h : Fintype.card α = ∑ _i : α, (1 : ℕ) := by simp
    rw [h]
    apply sum_le_sum
    intro i _
    exact parity (u i) (u (σ i)) (X i) (Y i) (R i) (X (σ i)) (Y (σ i)) (R (σ i))
  rw [σ.sum_comp E] at tot
  simp only [E, errors, distance, Function.comp_apply, sum_add_distrib] at tot ⊢
  omega

namespace Family.Height
variable {e : Family α β} (H : e.Height)

theorem strict {p q r : e.Entry} (large : Fintype.card α < p.cost + q.cost + r.cost)
    (hp : H.h AB = e.value p) (hq : H.h AC = e.value q) (hr : H.h BC = e.value r) :
    H.F := by
  unfold F
  rw [hp, hq, hr]
  apply le_of_not_gt
  intro v
  have h := principle (H := H) (p := p) (q := q) (r := r)
    v (H.bound A) (H.bound B) (H.bound C) (H.bound D)
  simp only [ordinary] at h
  have := flags_cost e.label
  omega

/-- Two centers containing opposite blocks of a direction differ on
at least 2q = 4k - 2 labels. -/
theorem two_opposite (hn : Fintype.card α = 4*e.k)
    (X Y : α → Bool) (hd : 4*e.k - 2 ≤ distance X Y) (p q : e.Entry)
    (cp : p.cost = e.k + distance (AB ∘ e.label) X)
    (cq : q.cost = e.k + distance (AC ∘ e.label) Y)
    (hp : H.h AB = e.value p) (hq : H.h AC = e.value q)
    (hr : H.h BC = e.value (e.ordinary BC)) : H.F := by
  apply H.strict _ hp hq hr
  simp only [ordinary]
  have := distance_lower e.label X Y
  have := e.hk
  omega

/-- Three center entries, with arbitrary directions including coincidences. -/
theorem three (hn : Fintype.card α = 4*e.k)
    (σ : α ≃ α) (X Y R : α → Bool)
    (x : exceptions σ X ≤ 2) (y : exceptions σ Y ≤ 2) (r : exceptions σ R ≤ 2)
    (P Q S : e.Entry)
    (cp : P.cost = e.k + distance (AB ∘ e.label) X)
    (cq : Q.cost = e.k + distance (AC ∘ e.label) Y)
    (cr : S.cost = e.k + distance (BC ∘ e.label) R)
    (hp : H.h AB = e.value P) (hq : H.h AC = e.value Q)
    (hr : H.h BC = e.value S) : H.F := by
  apply H.strict _ hp hq hr
  have := parity_lower e.label σ X Y R x y r
  have := e.hk
  omega

end Family.Height
end FP.Costs
