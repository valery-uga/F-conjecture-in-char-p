import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Max

/-! Two-center ties in §8.2.4. A label has exactly one flag and two
membership bits, for Z and W. All sums count labels, including distinct
labels with the same state. No nonemptiness assumption on flags is needed. -/

namespace FP.Ties
open Finset

inductive Flag | a | b | c | d deriving DecidableEq
open Flag

structure State where
  f : Flag
  z : Bool
  w : Bool
  deriving DecidableEq

def AB (s : State) := s.f == a || s.f == b
def AC (s : State) := s.f == a || s.f == c
def BC (s : State) := s.f == b || s.f == c
def R (s : State) := s.z && s.w
def S (s : State) := !s.z && !s.w
def P (s : State) := s.z && !s.w
def Q (s : State) := !s.z && s.w

abbrev allowed (s : State) : Prop :=
  (R s → s.f = a) ∧ (S s → s.f = d) ∧ (s.f = b → P s) ∧ (s.f = c → Q s)

variable {α : Type*} (u : α → State)

def Tie : Prop := ∀ x, allowed (u x)
def discrepancy (s : State) := (s.z != s.w).toNat
def pairErrors (s : State) :=
  (AB s != s.z).toNat + (AC s != s.w).toNat + (BC s).toNat

theorem local_cost (s : State) :
    discrepancy s ≤ pairErrors s ∧ (discrepancy s = pairErrors s ↔ allowed s) := by
  rcases s with ⟨f,z,w⟩
  cases f <;> cases z <;> cases w <;> decide

section
variable [Fintype α]

def size (p : State → Bool) : ℕ := ∑ x, (p (u x)).toNat

theorem size_card (p : State → Bool) :
    size u p = (univ.filter fun x => p (u x)).card := by
  unfold size
  refine Eq.trans ?_ (sum_boole (R := ℕ) (fun x => p (u x) = true) univ)
  apply sum_congr rfl
  intro x _
  cases p (u x) <;> rfl

def pairCost (k : ℕ) :=
  (k + size u (fun s => AB s != s.z)) + (k + size u (fun s => AC s != s.w)) + size u BC

/-- Lemma 8.13, with the numerical hypotheses of the different-directions case. -/
theorem ties (k : ℕ) (hn : Fintype.card α = 4*k)
    (hd : size u (fun s => s.z != s.w) = 2*k) :
    Fintype.card α ≤ pairCost u k ∧ (pairCost u k = Fintype.card α ↔ Tie u) := by
  have h : ∀ x ∈ (univ : Finset α), discrepancy (u x) ≤ pairErrors (u x) :=
    fun x _ => (local_cost (u x)).1
  have hd' : ∑ x, discrepancy (u x) = 2*k := hd
  have hpc : pairCost u k = 2*k + ∑ x, pairErrors (u x) := by
    simp only [pairCost, pairErrors, size, sum_add_distrib]
    omega
  have hl := sum_le_sum h
  have he : (∑ x, discrepancy (u x)) = (∑ x, pairErrors (u x)) ↔ Tie u := by
    rw [sum_eq_sum_iff_of_le h]
    simp only [mem_univ, forall_true_left, (local_cost _).2, Tie]
  constructor
  · omega
  · exact Iff.trans (by omega) he
end

/-- A query asks if T meets the subset specified by a predicate. -/
abbrev Query := (State → Bool) → Bool

def hits (T : Finset α) : Query := fun p => decide (∃ x ∈ T, p (u x) = true)
def inside (H : Query) (p : State → Bool) := !H (fun s => !p s)
def inFlag (H : Query) (i : Flag) := inside H (fun s => s.f == i)
def crosses (H : Query) (z : State → Bool) := H z && H (fun s => !z s)
def indicator (H : Query) (z I : State → Bool) :=
  crosses H z && (!H (fun s => z s && I s) || !H (fun s => !z s && !I s))

def flagSum (H : Query) : ℤ :=
  (inFlag H a).toInt + (inFlag H b).toInt + (inFlag H c).toInt + (inFlag H d).toInt

def pairSum (H : Query) : ℤ :=
  (inside H BC).toInt + (indicator H State.z AB).toInt + (indicator H State.w AC).toInt

def loss (H : Query) := flagSum H - pairSum H

def cellIn (H : Query) (cell : State → Bool) (i : Flag) :=
  !H (fun s => cell s && s.f != i)

def both (H : Query) := crosses H State.z && crosses H State.w

/-- The four conclusions of Lemma 8.14, including both equivalences in part 4. -/
abbrev LossClaims (H : Query) : Prop :=
  -1 ≤ loss H ∧
  (inside H R ∨ inside H S → loss H = 1) ∧
  (loss H < 0 → both H ∧ (H R = false ∨ H S = false)) ∧
  (both H → H R = false → H S → (loss H < 0 ↔ cellIn H P d ∨ cellIn H Q d)) ∧
  (both H → H S = false → H R → (loss H < 0 ↔ cellIn H P a ∨ cellIn H Q a))

/- Every query on a tie depends only on which of the eight allowed
flag/cell intersections T meets. Each of the eight bits is independent
in this truth table. -/
private def probe (ar ds ap bp dp aq cq dq : Bool) : Query := fun p =>
  (ar && p ⟨a,true,true⟩) || (ds && p ⟨d,false,false⟩) ||
  (ap && p ⟨a,true,false⟩) || (bp && p ⟨b,true,false⟩) || (dp && p ⟨d,true,false⟩) ||
  (aq && p ⟨a,false,true⟩) || (cq && p ⟨c,false,true⟩) || (dq && p ⟨d,false,true⟩)

set_option synthInstance.maxSize 1000 in
private instance (H : Query) : Decidable (LossClaims H) := by
  unfold LossClaims
  infer_instance

set_option maxHeartbeats 5000000 in
private theorem check_loss :
    ∀ ar ds ap bp dp aq cq dq : Bool,
      let H := probe ar ds ap bp dp aq cq dq
      H (fun _ => true) → LossClaims H := by
  decide +kernel

def occurs (T : Finset α) (s : State) := decide (∃ x ∈ T, u x = s)

private theorem reduce_support (T : Finset α) (ht : Tie u) :
    hits u T = probe
      (occurs u T ⟨a,true,true⟩) (occurs u T ⟨d,false,false⟩)
      (occurs u T ⟨a,true,false⟩) (occurs u T ⟨b,true,false⟩) (occurs u T ⟨d,true,false⟩)
      (occurs u T ⟨a,false,true⟩) (occurs u T ⟨c,false,true⟩) (occurs u T ⟨d,false,true⟩) := by
  funext p
  rw [Bool.eq_iff_iff]
  have h : hits u T p = true ↔ ∃ s, (occurs u T s = true ∧ p s = true) ∧ allowed s := by
    simp only [hits, occurs, decide_eq_true_eq]
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨u x, ⟨⟨x, hx, rfl⟩, h⟩, ht x⟩
    · rintro ⟨_, ⟨⟨x, hx, rfl⟩, h⟩, _⟩
      exact ⟨x, hx, h⟩
  rw [h]
  simp only [probe, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨f,z,w⟩, hv, hs⟩
    cases f <;> cases z <;> cases w <;> first
    | exact False.elim ((by decide : ¬ allowed _) hs)
    | simp [hv.1, hv.2]
  · rintro (((((((h|h)|h)|h)|h)|h)|h)|h) <;> exact ⟨_, h, by decide⟩

/-- Lemma 8.14 for every nonempty finite subset of an arbitrary label type. -/
theorem loss_lemma (T : Finset α) (ht : Tie u) (hne : T.Nonempty) :
    LossClaims (hits u T) := by
  have h : hits u T (fun _ => true) = true := by
    obtain ⟨x,hx⟩ := hne
    exact decide_eq_true ⟨x,hx,rfl⟩
  rw [reduce_support u T ht] at h ⊢
  exact check_loss _ _ _ _ _ _ _ _ h

theorem hits_iff (T : Finset α) (p : State → Bool) :
    hits u T p = true ↔ ∃ x ∈ T, p (u x) = true := by simp [hits]

theorem inside_iff (T : Finset α) (p : State → Bool) :
    inside (hits u T) p = true ↔ ∀ x ∈ T, p (u x) = true := by simp [inside, hits]

theorem cellIn_iff (T : Finset α) (p : State → Bool) (i : Flag) :
    cellIn (hits u T) p i = true ↔ ∀ x ∈ T, p (u x) = true → (u x).f = i := by
  simp [cellIn, hits]

theorem indicator_iff (T : Finset α) (z I : State → Bool) :
    indicator (hits u T) z I = true ↔
      ((∃ x ∈ T, z (u x) = true) ∧ (∃ x ∈ T, z (u x) = false)) ∧
      ((∀ x ∈ T, z (u x) = true → I (u x) = false) ∨
       (∀ x ∈ T, z (u x) = false → I (u x) = true)) := by
  simp [indicator, crosses, hits]

section Minimality
variable [Fintype α]

def countLabels (p : α → Bool) : ℕ := ∑ x, (p x).toNat
def dist (p q : α → Bool) : ℕ := countLabels (fun x => p x != q x)
def side (v : Bool) (p : α → Bool) : α → Bool := fun x => p x == v

omit [Fintype α] in
@[simp] theorem side_true (p : α → Bool) : side true p = p := by funext x; simp [side]
omit [Fintype α] in
@[simp] theorem side_false (p : α → Bool) : side false p = (fun x => !p x) := by funext x; simp [side]

theorem complements (p : α → Bool) :
    countLabels p + countLabels (fun x => !p x) = Fintype.card α := by
  unfold countLabels
  rw [← sum_add_distrib]
  have h : ∀ b : Bool, b.toNat + (!b).toNat = 1 := by decide
  simp [h]

theorem equidistant {p q : α → Bool} (k : ℕ) (hn : Fintype.card α = 4*k)
    (hd : dist p q = 2*k) (v w : Bool) : dist (side v p) (side w q) = 2*k := by
  by_cases h : v = w
  · have he : ∀ a b : Bool, ((a == v) != (b == w)) = (a != b) := by
      subst w
      cases v <;> decide
    simpa only [dist, side, he] using hd
  · have he : ∀ a b : Bool, ((a == v) != (b == w)) = !(a != b) := by
      cases v <;> cases w <;> first | contradiction | decide
    have hc := complements (fun x => p x != q x)
    unfold dist at *
    simp only [side, he]
    omega

/-- The ordinary comparisons implied by minimal cost at a center. -/
def close (k : ℕ) (p z : α → Bool) : Prop :=
  k + dist p z ≤ countLabels p ∧ k + dist p z ≤ countLabels (fun x => !p x)

theorem close_side {p z : α → Bool} {k : ℕ} (hp : close k p z)
    (hn : Fintype.card α = 4*k) (v : Bool) :
    dist (side v p) (side v z) + countLabels (side v p) ≤ 3*k := by
  have he : ∀ a b : Bool, ((a == v) != (b == v)) = (a != b) := by cases v <;> decide
  have hd : dist (side v p) (side v z) = dist p z := by simp only [dist, side, he]
  rw [hd]
  have hc := complements p
  rcases hp with ⟨h₁,h₂⟩
  cases v <;> simp only [side_true, side_false] <;> omega

/-- A flag inside two sides of close splits has size at most n/2. -/
theorem half_bound {X I J Z W : α → Bool} {k : ℕ}
    (hI : ∀ x, X x → I x) (hJ : ∀ x, X x → J x)
    (hZ : dist I Z + countLabels I ≤ 3*k) (hW : dist J W + countLabels J ≤ 3*k)
    (hd : dist Z W = 2*k) : countLabels X ≤ 2*k := by
  have point : ∀ x i j z w : Bool, (x → i) → (x → j) →
      x.toNat + x.toNat + (z != w).toNat ≤
      (i != z).toNat + i.toNat + ((j != w).toNat + j.toNat) := by decide
  have h := sum_le_sum (s := univ) (fun x _ =>
    point (X x) (I x) (J x) (Z x) (W x) (hI x) (hJ x))
  simp only [sum_add_distrib] at h
  simp only [dist, countLabels] at *
  omega

/-- A flag inside a close side costs no more than a center of a different direction. -/
theorem center_bound {X I Z Y : α → Bool} {k : ℕ}
    (hI : ∀ x, X x → I x) (hZ : dist I Z + countLabels I ≤ 3*k)
    (hd : dist Z Y = 2*k) : countLabels X ≤ k + dist X Y := by
  have point : ∀ x i z y : Bool, (x → i) →
      x.toNat + (z != y).toNat ≤ (x != y).toNat + ((i != z).toNat + i.toNat) := by decide
  have h := sum_le_sum (s := univ) (fun x _ => point (X x) (I x) (Z x) (Y x) (hI x))
  simp only [sum_add_distrib] at h
  simp only [dist, countLabels] at *
  omega

def flagSet (i : Flag) : α → Bool := fun x => (u x).f == i
def ordinaryMinimal (k : ℕ) (centers : (α → Bool) → Prop) (X : α → Bool) : Prop :=
  countLabels X ≤ countLabels (fun x => !X x) ∧ ∀ Y, centers Y → countLabels X ≤ k + dist X Y

/-- Proposition 8.15. The first two pair minima force all four ordinary flag
entries to be of minimal cost. The last distance hypothesis expresses that
every center has direction different from at least one of Z,W. -/
theorem flag_minima (k : ℕ) (hn : Fintype.card α = 4*k)
    (hd : dist (State.z ∘ u) (State.w ∘ u) = 2*k)
    (hz : close k (AB ∘ u) (State.z ∘ u)) (hw : close k (AC ∘ u) (State.w ∘ u))
    (centers : (α → Bool) → Prop)
    (hy : ∀ Y, centers Y → dist (State.z ∘ u) Y = 2*k ∨ dist (State.w ∘ u) Y = 2*k)
    (i : Flag) : ordinaryMinimal k centers (flagSet u i) := by
  let v := AB ⟨i,false,false⟩
  let w := AC ⟨i,false,false⟩
  have hI : ∀ x, flagSet u i x → side v (AB ∘ u) x := by
    intro x hx
    simp [flagSet] at hx
    simp [side, v, AB, hx]
  have hJ : ∀ x, flagSet u i x → side w (AC ∘ u) x := by
    intro x hx
    simp [flagSet] at hx
    simp [side, w, AC, hx]
  have hZ := close_side hz hn v
  have hW := close_side hw hn w
  constructor
  · have h := half_bound hI hJ hZ hW (equidistant k hn hd v w)
    have hc := complements (flagSet u i)
    omega
  · intro Y hY
    rcases hy Y hY with hy'|hy'
    · apply center_bound hI hZ
      simpa only [side_true] using equidistant k hn hy' v true
    · apply center_bound hJ hW
      simpa only [side_true] using equidistant k hn hy' w true
end Minimality

section Margin
variable (𝒯 : Finset (Finset α)) (wt : Finset α → ℤ)

def scale := 3 * (1 + ∑ T ∈ 𝒯, wt T)
def flagCorrection (i : Flag) := ∑ T ∈ 𝒯, wt T * (inFlag (hits u T) i).toInt
def pairCorrection := 2 + ∑ T ∈ 𝒯, wt T * pairSum (hits u T)
def margin := ∑ T ∈ 𝒯, wt T * loss (hits u T)
def total (g : Flag → ℤ) := g a + g b + g c + g d

theorem margin_identity :
    total (flagCorrection u 𝒯 wt) - pairCorrection u 𝒯 wt = margin u 𝒯 wt - 2 := by
  simp only [total, flagCorrection, pairCorrection, margin, loss, flagSum,
    mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  omega

theorem margin_suffices (g : Flag → ℤ)
    (hg : ∀ i, flagCorrection u 𝒯 wt i ≤ g i) (hm : 2 ≤ margin u 𝒯 wt) :
    pairCorrection u 𝒯 wt ≤ total g := by
  have h := margin_identity u 𝒯 wt
  unfold total at *
  have ha := hg a
  have hb := hg b
  have hc := hg c
  have hd := hg d
  omega

theorem correction_bounds (hw : ∀ T ∈ 𝒯, 0 ≤ wt T) :
    0 ≤ scale 𝒯 wt ∧ pairCorrection u 𝒯 wt ≤ scale 𝒯 wt ∧
      ∀ i, 0 ≤ flagCorrection u 𝒯 wt i := by
  have h : ∀ x : Bool, 0 ≤ x.toInt ∧ x.toInt ≤ 1 := by decide
  have hp : ∀ H, pairSum H ≤ 3 := by
    intro H
    unfold pairSum
    have h₁ := h (inside H BC)
    have h₂ := h (indicator H State.z AB)
    have h₃ := h (indicator H State.w AC)
    omega
  constructor
  · have hs := sum_nonneg hw
    unfold scale
    omega
  constructor
  · have hs : ∑ T ∈ 𝒯, wt T * pairSum (hits u T) ≤ ∑ T ∈ 𝒯, wt T * 3 :=
      sum_le_sum fun T hT => Int.mul_le_mul_of_nonneg_left (hp _) (hw T hT)
    rw [← sum_mul] at hs
    unfold pairCorrection scale
    omega
  · intro i
    exact sum_nonneg fun T hT => Int.mul_nonneg (hw T hT) (h _).1

variable [Fintype α]

theorem flag_cost_sum :
    total (fun i => (countLabels (flagSet u i) : ℤ)) = Fintype.card α := by
  have point : ∀ i : Flag,
      (i == a).toNat + (i == b).toNat + (i == c).toNat + (i == d).toNat = 1 := by
    intro i
    cases i <;> decide
  have h : countLabels (flagSet u a) + countLabels (flagSet u b) +
      countLabels (flagSet u c) + countLabels (flagSet u d) = Fintype.card α := by
    simp [countLabels, flagSet, ← sum_add_distrib, point]
  simp only [total]
  omega

/-- The remaining two-center branch of Proposition 8.15.
The pair entries attain the specified costs and corrections. On a split whose
ordinary entry is of minimal cost, its height is M times that cost minus g,
the largest tied correction. The antecedent of hcriterion gives the tie
and all four ordinary flag minima. The other pair-entry patterns are separate. -/
theorem two_center_criterion
    (k : ℕ) (hn : Fintype.card α = 4*k)
    (hd : dist (State.z ∘ u) (State.w ∘ u) = 2*k)
    (hz : close k (AB ∘ u) (State.z ∘ u)) (hw : close k (AC ∘ u) (State.w ∘ u))
    (centers : (α → Bool) → Prop)
    (hy : ∀ Y, centers Y → dist (State.z ∘ u) Y = 2*k ∨ dist (State.w ∘ u) Y = 2*k)
    (hwt : ∀ T ∈ 𝒯, 0 ≤ wt T)
    (h : (α → Bool) → ℤ) (g : Flag → ℤ)
    (hpair : h (AB ∘ u) + h (AC ∘ u) + h (BC ∘ u) =
      scale 𝒯 wt * pairCost u k - pairCorrection u 𝒯 wt)
    (hflag : ∀ i, ordinaryMinimal k centers (flagSet u i) →
      h (flagSet u i) = scale 𝒯 wt * countLabels (flagSet u i) - g i ∧
      flagCorrection u 𝒯 wt i ≤ g i)
    (hcriterion : Tie u → (∀ i, ordinaryMinimal k centers (flagSet u i)) →
      pairCorrection u 𝒯 wt ≤ total g) :
    total (fun i => h (flagSet u i)) ≤ h (AB ∘ u) + h (AC ∘ u) + h (BC ∘ u) := by
  have hf := flag_minima u k hn hd hz hw centers hy
  have hfi := fun i => (hflag i (hf i)).1
  have hflagSum : total (fun i => h (flagSet u i)) =
      scale 𝒯 wt * (Fintype.card α : ℤ) - total g := by
    rw [← flag_cost_sum u]
    simp only [total, hfi, mul_add]
    omega
  rw [hflagSum, hpair]
  obtain ⟨hc, ht⟩ := ties u k hn hd
  rcases eq_or_lt_of_le hc with he|hl
  · have hg := hcriterion (ht.mp he.symm) hf
    rw [he]
    omega
  · obtain ⟨hM,hp,hf'⟩ := correction_bounds u 𝒯 wt hwt
    have hg : ∀ i, 0 ≤ g i := fun i => (hf' i).trans (hflag i (hf i)).2
    have htot : 0 ≤ total g := add_nonneg (add_nonneg (add_nonneg (hg a) (hg b)) (hg c)) (hg d)
    have hm : (Fintype.card α : ℤ) + 1 ≤ (pairCost u k : ℤ) := by omega
    have hh := Int.mul_le_mul_of_nonneg_left hm hM
    rw [mul_add, mul_one] at hh
    omega

end Margin

section Incidences
variable (𝒜 : Finset (Finset α))

def score := ∑ T ∈ 𝒜, loss (hits u T)
def tally (p : Query → Bool) := ∑ T ∈ 𝒜, (p (hits u T)).toInt
def bonus (H : Query) := (inside H R).toInt + (inside H S).toInt
def nonemptyFamily : Prop := ∀ T ∈ 𝒜, T.Nonempty
def witnesses : Prop :=
  (∃ T ∈ 𝒜, inside (hits u T) R) ∧ (∃ T ∈ 𝒜, inside (hits u T) S)
def meetsBoth : Prop := ∀ T ∈ 𝒜, both (hits u T) → hits u T R ∧ hits u T S

def exceptional (H : Query) := both H && !H R
def bad (p : State → Bool) (H : Query) := exceptional H && cellIn H p d
def missesNoS : Prop := ∀ T ∈ 𝒜, both (hits u T) → hits u T S

/-- The alternative D entry for q=17, after orienting the trace of size four on P. -/
def alt (H : Query) := indicator H State.w (fun s => s.f != d)
def altLoss (H : Query) := loss H - (inFlag H d).toInt + (alt H).toInt
def altScore := ∑ T ∈ 𝒜, altLoss (hits u T)
def inJ (H : Query) := inside H (fun s => S s || (P s && s.f == d))
def inU (H : Query) :=
  crosses H State.w && !H (fun s => !s.w && !(P s && s.f != d))
def inDQ (H : Query) := inside H (fun s => Q s && s.f == d)

/-- Pointwise versions of the counting inequalities. In the second inequality
the extra indicator pays for each exceptional Q-trace not also counted on P.
Here inJ, inU are precisely the membership tests in (C5). -/
abbrev Bounds (H : Query) : Prop :=
  (0 ≤ loss H → bonus H ≤ loss H) ∧
  (-2 ≤ altLoss H) ∧
  ((both H → H S) →
    bonus H - (bad P H).toInt - (bad Q H).toInt ≤ loss H ∧
    (inDQ H = false →
      bonus H - (bad P H).toInt - (inJ H).toInt + (inU H).toInt ≤ altLoss H))

set_option synthInstance.maxSize 1000 in
private instance (H : Query) : Decidable (Bounds H) := by
  unfold Bounds
  infer_instance

set_option maxHeartbeats 5000000 in
private theorem check_bounds :
    ∀ ar ds ap bp dp aq cq dq : Bool,
      let H := probe ar ds ap bp dp aq cq dq
      H (fun _ => true) → Bounds H := by
  decide +kernel

theorem point_bounds (T : Finset α) (ht : Tie u) (hne : T.Nonempty) :
    Bounds (hits u T) := by
  have h : hits u T (fun _ => true) = true := by
    obtain ⟨x,hx⟩ := hne
    exact decide_eq_true ⟨x,hx,rfl⟩
  rw [reduce_support u T ht] at h ⊢
  exact check_bounds _ _ _ _ _ _ _ _ h

theorem tally_nonneg (p : Query → Bool) : 0 ≤ tally u 𝒜 p := by
  exact sum_nonneg fun T _ => (by decide : ∀ b : Bool, 0 ≤ b.toInt) (p (hits u T))

theorem tally_one (p : Query → Bool) (h : ∃ T ∈ 𝒜, p (hits u T)) : 1 ≤ tally u 𝒜 p := by
  obtain ⟨T, hm, hv⟩ := h
  have h₀ : ∀ T ∈ 𝒜, 0 ≤ (p (hits u T)).toInt :=
    fun _ _ => (by decide : ∀ b : Bool, 0 ≤ b.toInt) _
  exact le_trans (by rw [hv]; decide) (single_le_sum (f := fun X => (p (hits u X)).toInt) h₀ hm)

theorem tally_bonus (hw : witnesses u 𝒜) :
    2 ≤ ∑ T ∈ 𝒜, bonus (hits u T) := by
  simp only [bonus, sum_add_distrib]
  exact add_le_add (tally_one u 𝒜 (fun H => inside H R) hw.1)
    (tally_one u 𝒜 (fun H => inside H S) hw.2)

/-- The uniform margin of Theorem 8.16 using the two block witnesses and
the meeting consequence of four-block intersection. Also gives (C1). -/
theorem uniform_margin (ht : Tie u) (hne : nonemptyFamily 𝒜) (hw : witnesses u 𝒜)
    (hm : meetsBoth u 𝒜) : 2 ≤ score u 𝒜 := by
  apply (tally_bonus u 𝒜 hw).trans
  apply sum_le_sum
  intro T hT
  apply (point_bounds u T ht (hne T hT)).1
  by_contra! h
  obtain ⟨hb,hr|hs⟩ := (loss_lemma u T ht (hne T hT)).2.2.1 h
  · exact Bool.false_ne_true (hr.symm.trans (hm T hT hb).1)
  · exact Bool.false_ne_true (hs.symm.trans (hm T hT hb).2)

theorem score_floor (ht : Tie u) (hne : nonemptyFamily 𝒜) :
    -(𝒜.card : ℤ) ≤ score u 𝒜 ∧ -2 * (𝒜.card : ℤ) ≤ altScore u 𝒜 := by
  have h := sum_le_sum (s := 𝒜) fun T hT => (loss_lemma u T ht (hne T hT)).1
  have h' := sum_le_sum (s := 𝒜) fun T hT => (point_bounds u T ht (hne T hT)).2.1
  constructor
  · simpa [score] using h
  · simpa [altScore, mul_comm] using h'

theorem score_lower (ht : Tie u) (hne : nonemptyFamily 𝒜) (hs : missesNoS u 𝒜) :
    (∑ T ∈ 𝒜, bonus (hits u T)) - tally u 𝒜 (bad P) - tally u 𝒜 (bad Q) ≤ score u 𝒜 := by
  simp only [tally, score, ← sum_sub_distrib]
  exact sum_le_sum fun T hT => ((point_bounds u T ht (hne T hT)).2.2 (hs T hT)).1

theorem alt_lower (ht : Tie u) (hne : nonemptyFamily 𝒜) (hs : missesNoS u 𝒜)
    (hd : ∀ T ∈ 𝒜, inDQ (hits u T) = false) :
    (∑ T ∈ 𝒜, bonus (hits u T)) - tally u 𝒜 (bad P) - tally u 𝒜 inJ + tally u 𝒜 inU ≤
      altScore u 𝒜 := by
  simp only [tally, altScore, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_le_sum fun T hT => ((point_bounds u T ht (hne T hT)).2.2 (hs T hT)).2 (hd T hT)

end Incidences

section Blocks
variable {β δ : Type*} [DecidableEq α] (𝒜 : Finset (Finset α))
variable (B : β → Finset α) (dir : β → δ)

def blockPairs : Prop := ∀ E, E ∈ 𝒜 ↔ ∃ i j, dir i ≠ dir j ∧ E = B i ∩ B j

def centerBlocks (z : State → Bool) (dz : δ) : Prop :=
  (∀ v : Bool, ∃ i, dir i = dz ∧ ∀ x ∈ B i, z (u x) = v) ∧
  (∀ i, dir i = dz → ∃ v, ∀ x ∈ B i, z (u x) = v)

def fourMeet : Prop := ∀ i j k l,
  dir i ≠ dir j → dir i ≠ dir k → dir i ≠ dir l →
  dir j ≠ dir k → dir j ≠ dir l → dir k ≠ dir l →
  ∃ x, x ∈ B i ∧ x ∈ B j ∧ x ∈ B k ∧ x ∈ B l

omit [DecidableEq α] in
theorem crossing_direction {T : Finset α} {z : State → Bool} {dz : δ}
    (hc : centerBlocks u B dir z dz) (h : crosses (hits u T) z)
    (i : β) (hi : T ⊆ B i) : dir i ≠ dz := by
  intro he
  obtain ⟨v,hv⟩ := hc.2 i he
  simp [crosses, hits] at h
  obtain ⟨⟨x,hx,h₁⟩,⟨y,hy,h₂⟩⟩ := h
  exact (by decide : true ≠ false) (h₁.symm.trans ((hv x (hi hx)).trans ((hv y (hi hy)).symm.trans h₂)))

theorem block_witnesses {dz dw : δ} (hne : dz ≠ dw)
    (hz : centerBlocks u B dir State.z dz) (hw : centerBlocks u B dir State.w dw)
    (he : blockPairs 𝒜 B dir) : witnesses u 𝒜 := by
  have h : ∀ v, ∃ T ∈ 𝒜, ∀ x ∈ T, (u x).z = v ∧ (u x).w = v := by
    intro v
    obtain ⟨i,hi,hz'⟩ := hz.1 v
    obtain ⟨j,hj,hw'⟩ := hw.1 v
    refine ⟨B i ∩ B j, (he _).mpr ⟨i,j,by rwa [hi,hj],rfl⟩, ?_⟩
    exact fun x hx => ⟨hz' x (mem_inter.mp hx).1, hw' x (mem_inter.mp hx).2⟩
  obtain ⟨T,hT,hR⟩ := h true
  obtain ⟨U,hU,hS⟩ := h false
  refine ⟨⟨T,hT,(inside_iff _ _ _).mpr ?_⟩, ⟨U,hU,(inside_iff _ _ _).mpr ?_⟩⟩
  · intro x hx
    simp [R, (hR x hx).1, (hR x hx).2]
  · intro x hx
    simp [S, (hS x hx).1, (hS x hx).2]

/-- The tie part of Theorem 8.16, directly from the four-block property
and block/center incidence. -/
theorem uniform_from_blocks {dz dw : δ} (hne : dz ≠ dw)
    (hz : centerBlocks u B dir State.z dz) (hw : centerBlocks u B dir State.w dw)
    (he : blockPairs 𝒜 B dir) (hf : fourMeet B dir)
    (ht : Tie u) (hn : nonemptyFamily 𝒜) :
    2 ≤ margin u 𝒜 (fun _ => 1) := by
  simp only [margin, one_mul]
  apply uniform_margin u 𝒜 ht hn (block_witnesses u 𝒜 B dir hne hz hw he)
  intro T hT hb
  obtain ⟨i,j,hij,rfl⟩ := (he T).mp hT
  obtain ⟨hc,hc'⟩ := Bool.and_eq_true _ _ |>.mp hb
  have hiz := crossing_direction u B dir hz hc i inter_subset_left
  have hiw := crossing_direction u B dir hw hc' i inter_subset_left
  have hjz := crossing_direction u B dir hz hc j inter_subset_right
  have hjw := crossing_direction u B dir hw hc' j inter_subset_right
  have meet : ∀ v, ∃ x ∈ B i ∩ B j, (u x).z = v ∧ (u x).w = v := by
    intro v
    obtain ⟨k,hk,hz'⟩ := hz.1 v
    obtain ⟨l,hl,hw'⟩ := hw.1 v
    obtain ⟨x,hx,hy,hk',hl'⟩ := hf i j k l hij (by rwa [hk]) (by rwa [hl])
      (by rwa [hk]) (by rwa [hl]) (by rwa [hk,hl])
    exact ⟨x,mem_inter.mpr ⟨hx,hy⟩,hz' x hk',hw' x hl'⟩
  obtain ⟨x,hx,hz₁,hw₁⟩ := meet true
  obtain ⟨y,hy,hz₂,hw₂⟩ := meet false
  exact ⟨(hits_iff _ _ _).mpr ⟨x,hx,by simp [R, hz₁, hw₁]⟩,
    (hits_iff _ _ _).mpr ⟨y,hy,by simp [S, hz₂, hw₂]⟩⟩

end Blocks

section Counts
variable (𝒜 : Finset (Finset α))
def traceOn (p : State → Bool) (T : Finset α) := T.filter fun x => p (u x)
def badSets (p : State → Bool) := 𝒜.filter fun T => bad p (hits u T)
def excIn (T : Finset α) := T ∈ 𝒜 ∧ exceptional (hits u T)

theorem tally_filter (p : Query → Bool) :
    tally u 𝒜 p = ((𝒜.filter fun T => p (hits u T)).card : ℤ) := by
  rw [← sum_boole (R := ℤ)]
  apply sum_congr rfl
  intro T _
  cases p (hits u T) <;> rfl

theorem tally_pos (p : Query → Bool) (hp : 1 ≤ tally u 𝒜 p) :
    ∃ T ∈ 𝒜, p (hits u T) := by
  rw [tally_filter] at hp
  obtain ⟨T,hT⟩ := card_pos.mp (by omega :
    0 < (𝒜.filter fun T => p (hits u T)).card)
  exact ⟨T, mem_filter.mp hT⟩

variable [Fintype α]
def dTrace (p : State → Bool) := univ.filter fun x => p (u x) && (u x).f == d

theorem dTrace_card (p : State → Bool) :
    (dTrace u p).card = size u (fun s => p s && s.f == d) := (size_card u (fun s => p s && s.f == d)).symm

theorem bad_subset (p : State → Bool) {T : Finset α}
    (hT : T ∈ badSets u 𝒜 p) : excIn u 𝒜 T ∧ traceOn u p T ⊆ dTrace u p := by
  obtain ⟨hm,hb⟩ := mem_filter.mp hT
  obtain ⟨hex,hc⟩ := (Bool.and_eq_true _ _).mp hb
  refine ⟨⟨hm,hex⟩,?_⟩
  intro x hx
  obtain ⟨hxt,hxp⟩ := mem_filter.mp hx
  have hxd := (cellIn_iff u T p d).mp hc x hxt hxp
  exact mem_filter.mpr ⟨mem_univ _, by simp [hxp, hxd]⟩

theorem dsmall (k : ℕ)
    (hz : close k (AB ∘ u) (State.z ∘ u)) (hw : close k (AC ∘ u) (State.w ∘ u)) :
    2 * (dTrace u P).card + k ≤ size u State.z ∧
    2 * (dTrace u Q).card + k ≤ size u State.w := by
  have pt : ∀ s : State,
      (P s && s.f == d).toNat + (P s && s.f == d).toNat + (AB s).toNat ≤
        s.z.toNat + (AB s != s.z).toNat ∧
      (Q s && s.f == d).toNat + (Q s && s.f == d).toNat + (AC s).toNat ≤
        s.w.toNat + (AC s != s.w).toNat := by
    rintro ⟨f,z,w⟩
    cases f <;> cases z <;> cases w <;> decide
  have h₁ := sum_le_sum (s := univ) (fun x _ => (pt (u x)).1)
  have h₂ := sum_le_sum (s := univ) (fun x _ => (pt (u x)).2)
  have h₃ := hz.1
  have h₄ := hw.1
  simp only [dTrace_card, size, dist, countLabels, Function.comp_apply, sum_add_distrib] at *
  omega

theorem alt_cost (hs : size u S = 10) (hp : size u P = 9) (hd : (dTrace u P).card = 4)
    (ht : Tie u) :
    9 + dist (fun x => !flagSet u d x) (State.w ∘ u) = countLabels (flagSet u d) := by
  have pt : ∀ s : State, allowed s →
      ((! (s.f == d)) != s.w).toNat + (S s).toNat +
        (P s && s.f == d).toNat + (P s && s.f == d).toNat =
      (s.f == d).toNat + (P s).toNat := by
    rintro ⟨f,z,w⟩
    cases f <;> cases z <;> cases w <;> decide
  have h := sum_congr (s₁ := univ) rfl (fun x _ => pt (u x) (ht x))
  simp only [dTrace_card, size, dist, countLabels, Function.comp_apply, flagSet, sum_add_distrib] at *
  omega

theorem avoidDQ (hd : (dTrace u Q).card ≤ 4) (hne : ∀ T ∈ 𝒜, 4 < T.card) :
    ∀ T ∈ 𝒜, inDQ (hits u T) = false := by
  intro T hT
  by_contra! hv
  have hv' : inDQ (hits u T) = true := by simpa using hv
  have hsub : T ⊆ dTrace u Q := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(inside_iff _ _ _).mp hv' x hx⟩
  exact (hne T hT).not_ge ((card_le_card hsub).trans hd)

theorem no_bad (p : State → Bool) (hd : (dTrace u p).card ≤ 4)
    (hh : ∀ T, excIn u 𝒜 T → 5 ≤ (traceOn u p T).card) :
    tally u 𝒜 (bad p) = 0 := by
  have h₀ := tally_nonneg u 𝒜 (bad p)
  by_contra! h
  obtain ⟨T,hm,hb⟩ := tally_pos u 𝒜 (bad p) (by omega)
  obtain ⟨he,hs⟩ := bad_subset u 𝒜 p (T := T) (mem_filter.mpr ⟨hm,hb⟩)
  have hc := card_le_card hs
  have hh' := hh T he
  omega

variable [DecidableEq α]
def unionTwo (p : State → Bool) (T U : Finset α) := traceOn u p T ∪ traceOn u p U

/-- (C3) and the flag-size bound force at most one bad trace. -/
theorem at_most_one (p : State → Bool) (hd : (dTrace u p).card ≤ 6)
    (hh : ∀ T U, excIn u 𝒜 T → excIn u 𝒜 U → T ≠ U → 7 ≤ (unionTwo u p T U).card) :
    tally u 𝒜 (bad p) ≤ 1 := by
  have h : (badSets u 𝒜 p).card ≤ 1 := by
    apply card_le_one.mpr
    intro T hT U hU
    by_contra he
    obtain ⟨ht,st⟩ := bad_subset u 𝒜 p hT
    obtain ⟨hu,su⟩ := bad_subset u 𝒜 p hU
    have hl := hh T U ht hu he
    have h' : unionTwo u p T U ⊆ dTrace u p := union_subset st su
    have h'' := card_le_card h'
    omega
  rw [tally_filter]
  unfold badSets at h
  omega

/-- (C4) and the flag-size bound force at most two bad traces. -/
theorem at_most_two (p : State → Bool) (hd : (dTrace u p).card ≤ 4)
    (hh : ∀ T U V, excIn u 𝒜 T → excIn u 𝒜 U → excIn u 𝒜 V →
      T ≠ U → T ≠ V → U ≠ V → 5 ≤ (unionTwo u p T U ∪ traceOn u p V).card) :
    tally u 𝒜 (bad p) ≤ 2 := by
  by_contra! h
  rw [tally_filter] at h
  obtain ⟨T,U,V,hT,hU,hV,h₁,h₂,h₃⟩ := two_lt_card_iff.mp (by unfold badSets; omega : 2 < (badSets u 𝒜 p).card)
  obtain ⟨ht,st⟩ := bad_subset u 𝒜 p hT
  obtain ⟨hu,su⟩ := bad_subset u 𝒜 p hU
  obtain ⟨hv,sv⟩ := bad_subset u 𝒜 p hV
  have hl := hh T U V ht hu hv h₁ h₂ h₃
  have h' : unionTwo u p T U ∪ traceOn u p V ⊆ dTrace u p := union_subset (union_subset st su) sv
  have h'' := card_le_card h'
  omega

/-- When two different three-element traces occur, they fill D ∩ P (or D ∩ Q). -/
theorem fills_trace (p : State → Bool) (hd : (dTrace u p).card ≤ 4)
    (hh : ∀ T U, excIn u 𝒜 T → excIn u 𝒜 U → T ≠ U → 4 ≤ (unionTwo u p T U).card)
    (hr : 2 ≤ tally u 𝒜 (bad p)) :
    (dTrace u p).card = 4 ∧ ∃ T U, excIn u 𝒜 T ∧ excIn u 𝒜 U ∧ T ≠ U ∧
      unionTwo u p T U = dTrace u p := by
  rw [tally_filter] at hr
  obtain ⟨T,hT,U,hU,hne⟩ := one_lt_card.mp (by unfold badSets; omega : 1 < (badSets u 𝒜 p).card)
  obtain ⟨ht,st⟩ := bad_subset u 𝒜 p hT
  obtain ⟨hu,su⟩ := bad_subset u 𝒜 p hU
  have hl := hh T U ht hu hne
  have he := eq_of_subset_of_card_le (show unionTwo u p T U ⊆ dTrace u p from union_subset st su)
    (hd.trans hl)
  rw [he] at hl
  exact ⟨by omega, T,U,ht,hu,hne,he⟩

end Counts

section Weighted
variable (𝓔 𝓚 𝓛 : Finset (Finset α))

/-- The parts of (C2) involving the K family. The S witness is S itself. -/
structure KIncidence : Prop where
  witness : ∃ K ∈ 𝓚, inside (hits u K) S
  meetsR : ∀ K ∈ 𝓚, both (hits u K) → hits u K R
  overlap : ∀ K ∈ 𝓚, both (hits u K) → hits u K S = false → ∀ E, excIn u 𝓔 E →
    (∃ x ∈ K, x ∈ E ∧ P (u x)) ∧ (∃ y ∈ K, y ∈ E ∧ Q (u y))

theorem safe_K (ht : Tie u) (hn : nonemptyFamily 𝓚) (hi : KIncidence u 𝓔 𝓚)
    (hp : 1 ≤ tally u 𝓔 (bad P)) (hq : 1 ≤ tally u 𝓔 (bad Q)) : 1 ≤ score u 𝓚 := by
  apply (tally_one u 𝓚 (fun H => inside H S) hi.witness).trans
  apply sum_le_sum
  intro K hK
  have h := loss_lemma u K ht (hn K hK)
  change (inside (hits u K) S).toInt ≤ loss (hits u K)
  by_cases hs : inside (hits u K) S = true
  · rw [hs,h.2.1 (Or.inr hs)]
    decide
  rw [Bool.eq_false_iff.mpr hs]
  change 0 ≤ loss (hits u K)
  by_contra! hl
  obtain ⟨hb,hr⟩ := h.2.2.1 hl
  have hR := hi.meetsR K hK hb
  have hS : hits u K S = false := hr.resolve_left (by simp [hR])
  have he := h.2.2.2.2 hb hS hR |>.mp hl
  rcases he with he|he
  · obtain ⟨E,hE,hv⟩ := tally_pos u 𝓔 (bad P) hp
    obtain ⟨hx,hc⟩ := (Bool.and_eq_true _ _).mp hv
    obtain ⟨x,hxk,hxe,hxp⟩ := (hi.overlap K hK hb hS E ⟨hE,hx⟩).1
    have ha := (cellIn_iff u K P a).mp he x hxk hxp
    have hd := (cellIn_iff u E P d).mp hc x hxe hxp
    exact (by decide : a ≠ d) (ha.symm.trans hd)
  · obtain ⟨E,hE,hv⟩ := tally_pos u 𝓔 (bad Q) hq
    obtain ⟨hx,hc⟩ := (Bool.and_eq_true _ _).mp hv
    obtain ⟨x,hxk,hxe,hxp⟩ := (hi.overlap K hK hb hS E ⟨hE,hx⟩).2
    have ha := (cellIn_iff u K Q a).mp he x hxk hxp
    have hd := (cellIn_iff u E Q d).mp hc x hxe hxp
    exact (by decide : a ≠ d) (ha.symm.trans hd)

theorem common_lower (ht : Tie u) (hn : nonemptyFamily 𝓔) (hw : witnesses u 𝓔)
    (hs : missesNoS u 𝓔) :
    2 - tally u 𝓔 (bad P) - tally u 𝓔 (bad Q) ≤ score u 𝓔 := by
  have h₁ := score_lower u 𝓔 ht hn hs
  have h₂ := tally_bonus u 𝓔 hw
  omega

/-- Mixed small-large centers in order 25, from (C1). -/
theorem mixed25 (ht : Tie u) (he : nonemptyFamily 𝓔) (hk : nonemptyFamily 𝓚)
    (hw : witnesses u 𝓔) (hm : meetsBoth u 𝓔) (hc : 𝓚.card = 1300) :
    2 ≤ 4000 * score u 𝓔 + 3 * score u 𝓚 := by
  have h₁ := uniform_margin u 𝓔 ht he hw hm
  have h₂ := (score_floor u 𝓚 ht hk).1
  omega

/-- Mixed small-large centers in order 17, from (C1). -/
theorem mixed17 (ht : Tie u) (he : nonemptyFamily 𝓔) (hk : nonemptyFamily 𝓚)
    (hl : nonemptyFamily 𝓛) (hw : witnesses u 𝓔) (hm : meetsBoth u 𝓔)
    (hc : 𝓚.card = 612) (hc' : 𝓛.card = 4896) :
    2 ≤ 100000000 * score u 𝓔 + 3 * score u 𝓚 + 10000 * score u 𝓛 := by
  have h₁ := uniform_margin u 𝓔 ht he hw hm
  have h₂ := (score_floor u 𝓚 ht hk).1
  have h₃ := (score_floor u 𝓛 ht hl).1
  omega

variable [Fintype α] [DecidableEq α]

/-- Two small centers in order 25, from (C2) and (C3). -/
theorem small25 (ht : Tie u) (he : nonemptyFamily 𝓔) (hk : nonemptyFamily 𝓚)
    (hw : witnesses u 𝓔) (hc : 𝓚.card = 1300) (hs : missesNoS u 𝓔)
    (hi : KIncidence u 𝓔 𝓚)
    (hz : close 13 (AB ∘ u) (State.z ∘ u)) (hw' : close 13 (AC ∘ u) (State.w ∘ u))
    (hsz : size u State.z = 25) (hsw : size u State.w = 25)
    (h3 : ∀ T U, excIn u 𝓔 T → excIn u 𝓔 U → T ≠ U →
      7 ≤ (unionTwo u P T U).card ∧ 7 ≤ (unionTwo u Q T U).card) :
    2 ≤ 4000 * score u 𝓔 + 3 * score u 𝓚 := by
  obtain ⟨hp,hq⟩ := dsmall u 13 hz hw'
  have h₁ := at_most_one u 𝓔 P (by omega) (fun T U hT hU h => (h3 T U hT hU h).1)
  have h₂ := at_most_one u 𝓔 Q (by omega) (fun T U hT hU h => (h3 T U hT hU h).2)
  have h₃ := common_lower u 𝓔 ht he hw hs
  have h₄ := (score_floor u 𝓚 ht hk).1
  by_cases hb : 1 ≤ tally u 𝓔 (bad P) ∧ 1 ≤ tally u 𝓔 (bad Q)
  · have h₅ := safe_K u 𝓔 𝓚 ht hk hi hb.1 hb.2
    omega
  · omega

/-- The relevant trace consequences of (C4), for one of P or Q. -/
structure Trace17 (p : State → Bool) : Prop where
  pairs : ∀ T U, excIn u 𝓔 T → excIn u 𝓔 U → T ≠ U → 4 ≤ (unionTwo u p T U).card
  triples : ∀ T U V, excIn u 𝓔 T → excIn u 𝓔 U → excIn u 𝓔 V →
    T ≠ U → T ≠ V → U ≠ V → 5 ≤ (unionTwo u p T U ∪ traceOn u p V).card
  large : ∀ T, excIn u 𝓛 T → 5 ≤ (traceOn u p T).card

/-- (C5) specialized to J₀ = D ∩ P. -/
def counts17 : Prop :=
  ∀ T U, excIn u 𝓔 T → excIn u 𝓔 U → T ≠ U →
    unionTwo u P T U = dTrace u P → (dTrace u P).card = 4 →
    (tally u 𝓔 inJ = 1 ∧ tally u 𝓔 inU = 1 ∧ tally u 𝓛 inJ = 0 ∧ tally u 𝓛 inU = 1) ∨
    (tally u 𝓔 inJ = 1 ∧ tally u 𝓔 inU = 2 ∧ tally u 𝓛 inJ = 0 ∧ tally u 𝓛 inU = 0)

/-- Two small centers in order 17, oriented so that rP ≥ rQ. The second
alternative supplies both the additional center minimum at D and its margin. -/
theorem small17 (ht : Tie u) (he : nonemptyFamily 𝓔) (hk : nonemptyFamily 𝓚)
    (hl : nonemptyFamily 𝓛) (hw : witnesses u 𝓔) (hc : 𝓚.card = 612)
    (hs : missesNoS u 𝓔) (hsl : missesNoS u 𝓛) (hi : KIncidence u 𝓔 𝓚)
    (hz : close 9 (AB ∘ u) (State.z ∘ u)) (hw' : close 9 (AC ∘ u) (State.w ∘ u))
    (hsz : size u State.z = 17) (hsw : size u State.w = 17)
    (hS : size u S = 10) (hP : size u P = 9)
    (hE : ∀ T ∈ 𝓔, 4 < T.card) (hL : ∀ T ∈ 𝓛, 4 < T.card)
    (hp : Trace17 u 𝓔 𝓛 P) (hq : Trace17 u 𝓔 𝓛 Q)
    (hord : tally u 𝓔 (bad Q) ≤ tally u 𝓔 (bad P)) (h5 : counts17 u 𝓔 𝓛) :
    2 ≤ 100000000 * score u 𝓔 + 3 * score u 𝓚 + 10000 * score u 𝓛 ∨
    (9 + dist (fun x => !flagSet u d x) (State.w ∘ u) = countLabels (flagSet u d) ∧
     1 ≤ 100000000 * altScore u 𝓔 + 3 * altScore u 𝓚 + 10000 * altScore u 𝓛) := by
  obtain ⟨hdp,hdq⟩ := dsmall u 9 hz hw'
  have hdp' : (dTrace u P).card ≤ 4 := by omega
  have hdq' : (dTrace u Q).card ≤ 4 := by omega
  have h₁ := at_most_two u 𝓔 P hdp' hp.triples
  have h₂ := no_bad u 𝓛 P hdp' hp.large
  have h₃ := no_bad u 𝓛 Q hdq' hq.large
  have h₄ := common_lower u 𝓔 ht he hw hs
  have h₅ := score_lower u 𝓛 ht hl hsl
  have h₆ : 0 ≤ ∑ T ∈ 𝓛, bonus (hits u T) := by
    simp only [bonus,sum_add_distrib]
    exact add_nonneg (tally_nonneg u 𝓛 (fun H => inside H R))
      (tally_nonneg u 𝓛 (fun H => inside H S))
  obtain ⟨hk₁,hk₂⟩ := score_floor u 𝓚 ht hk
  by_cases hb : 2 ≤ tally u 𝓔 (bad P)
  · right
    obtain ⟨hf,T,U,hT,hU,hne,hEq⟩ := fills_trace u 𝓔 P hdp' hp.pairs hb
    refine ⟨alt_cost u hS hP hf ht,?_⟩
    have hx := alt_lower u 𝓔 ht he hs (avoidDQ u 𝓔 hdq' hE)
    have hy := alt_lower u 𝓛 ht hl hsl (avoidDQ u 𝓛 hdq' hL)
    have hz' := tally_bonus u 𝓔 hw
    rcases h5 T U hT hU hne hEq hf with h|h <;> omega
  · left
    by_cases hb' : 1 ≤ tally u 𝓔 (bad P) ∧ 1 ≤ tally u 𝓔 (bad Q)
    · have h₇ := safe_K u 𝓔 𝓚 ht hk hi hb'.1 hb'.2
      omega
    · omega

end Weighted

section Correction
variable (𝒯 : Finset (Finset α)) (wt : Finset α → ℤ)

def altCorrection := 1 + ∑ T ∈ 𝒯, wt T * (alt (hits u T)).toInt
def altMargin := ∑ T ∈ 𝒯, wt T * altLoss (hits u T)

/-- Substituting the equally cheap center entry for D changes the
sufficient threshold to one. -/
theorem alt_margin_suffices (g : Flag → ℤ)
    (hg : ∀ i, flagCorrection u 𝒯 wt i ≤ g i)
    (hd : altCorrection u 𝒯 wt ≤ g d)
    (hm : 1 ≤ altMargin u 𝒯 wt) :
    pairCorrection u 𝒯 wt ≤ total g := by
  have h : altMargin u 𝒯 wt = margin u 𝒯 wt - flagCorrection u 𝒯 wt d +
      altCorrection u 𝒯 wt - 1 := by
    simp only [altMargin, altLoss, margin, flagCorrection, altCorrection, mul_add, mul_sub,
      sum_add_distrib, sum_sub_distrib]
    omega
  have h' := margin_identity u 𝒯 wt
  have ha := hg a
  have hb := hg b
  have hc := hg c
  unfold total at *
  omega

variable (𝓔 𝓚 𝓛 : Finset (Finset α)) [DecidableEq α]

structure WeightedFamily (e l : ℤ) : Prop where
  all : 𝒯 = 𝓔 ∪ 𝓚 ∪ 𝓛
  disjointEK : Disjoint 𝓔 𝓚
  disjointL : Disjoint (𝓔 ∪ 𝓚) 𝓛
  weightE : ∀ E ∈ 𝓔, wt E = e
  weightK : ∀ K ∈ 𝓚, wt K = 3
  weightL : ∀ L ∈ 𝓛, wt L = l

theorem weights_nonnegative {e l : ℤ} (hf : WeightedFamily 𝒯 wt 𝓔 𝓚 𝓛 e l)
    (he : 0 ≤ e) (hl : 0 ≤ l) :
    ∀ T ∈ 𝒯, 0 ≤ wt T := by
  intro T ht
  rw [hf.all, mem_union, mem_union] at ht
  rcases ht with (ht | ht) | ht
  · rwa [hf.weightE T ht]
  · rw [hf.weightK T ht]
    decide
  · rwa [hf.weightL T ht]

theorem combine {e l : ℤ} (hf : WeightedFamily 𝒯 wt 𝓔 𝓚 𝓛 e l) (f : Finset α → ℤ) :
    ∑ T ∈ 𝒯, wt T * f T =
      e * ∑ T ∈ 𝓔, f T + 3 * ∑ T ∈ 𝓚, f T + l * ∑ T ∈ 𝓛, f T := by
  rw [hf.all, sum_union hf.disjointL, sum_union hf.disjointEK, mul_sum, mul_sum, mul_sum]
  have h₁ := sum_congr (s₁ := 𝓔) rfl (fun T hT => congrArg (fun x => x * f T) (hf.weightE T hT))
  have h₂ := sum_congr (s₁ := 𝓚) rfl (fun T hT => congrArg (fun x => x * f T) (hf.weightK T hT))
  have h₃ := sum_congr (s₁ := 𝓛) rfl (fun T hT => congrArg (fun x => x * f T) (hf.weightL T hT))
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h₁ h₂) h₃

theorem criterion25 (hf : WeightedFamily 𝒯 wt 𝓔 𝓚 ∅ 4000 0)
    (g : Flag → ℤ) (hg : ∀ i, flagCorrection u 𝒯 wt i ≤ g i)
    (hs : 2 ≤ 4000 * score u 𝓔 + 3 * score u 𝓚) :
    pairCorrection u 𝒯 wt ≤ total g := by
  apply margin_suffices u 𝒯 wt g hg
  rw [margin, combine 𝒯 wt 𝓔 𝓚 ∅ hf]
  simpa only [zero_mul,add_zero,score] using hs

variable [Fintype α]

theorem criterion17 (hf : WeightedFamily 𝒯 wt 𝓔 𝓚 𝓛 100000000 10000)
    (g : Flag → ℤ) (hg : ∀ i, flagCorrection u 𝒯 wt i ≤ g i)
    (hd : 9 + dist (fun x => !flagSet u d x) (State.w ∘ u) = countLabels (flagSet u d) →
      altCorrection u 𝒯 wt ≤ g d)
    (hs : 2 ≤ 100000000 * score u 𝓔 + 3 * score u 𝓚 + 10000 * score u 𝓛 ∨
      (9 + dist (fun x => !flagSet u d x) (State.w ∘ u) = countLabels (flagSet u d) ∧
       1 ≤ 100000000 * altScore u 𝓔 + 3 * altScore u 𝓚 + 10000 * altScore u 𝓛)) :
    pairCorrection u 𝒯 wt ≤ total g := by
  rcases hs with hs|⟨hc,hs⟩
  · apply margin_suffices u 𝒯 wt g hg
    rw [margin, combine 𝒯 wt 𝓔 𝓚 𝓛 hf]
    exact hs
  · apply alt_margin_suffices u 𝒯 wt g hg (hd hc)
    rw [altMargin, combine 𝒯 wt 𝓔 𝓚 𝓛 hf]
    exact hs

omit [Fintype α] in
theorem trace_pair_from_C4 (p : State → Bool)
    (hs : ∀ T, excIn u 𝓔 T → (traceOn u p T).card = 3)
    (hd : ∀ T U, excIn u 𝓔 T → excIn u 𝓔 U → T ≠ U → traceOn u p T ≠ traceOn u p U)
    (T U : Finset α) (hT : excIn u 𝓔 T) (hU : excIn u 𝓔 U) (hne : T ≠ U) :
    4 ≤ (unionTwo u p T U).card := by
  by_contra! h
  have h₁ := hs T hT
  have h₂ := hs U hU
  have he : traceOn u p T = unionTwo u p T U := eq_of_subset_of_card_le subset_union_left (by omega)
  have he' : traceOn u p U = unionTwo u p T U := eq_of_subset_of_card_le subset_union_right (by omega)
  exact hd T U hT hU hne (he.trans he'.symm)
end Correction

section Heights
variable [Fintype α] (𝒯 : Finset (Finset α)) (wt : Finset α → ℤ)
variable (centers : (α → Bool) → Prop) (k : ℕ) (h : (α → Bool) → ℤ)

def opposite (X : α → Bool) := fun x => !X x
def contained (T : Finset α) (X : α → Bool) := !decide (∃ x ∈ T, (!X x) = true)
def test (T : Finset α) (Z I : α → Bool) :=
  (decide (∃ x ∈ T, Z x = true) && decide (∃ x ∈ T, (!Z x) = true)) &&
  (!decide (∃ x ∈ T, (Z x && I x) = true) || !decide (∃ x ∈ T, (!Z x && !I x) = true))

def ordinaryValue (I : α → Bool) : ℤ :=
  scale 𝒯 wt * countLabels I - ∑ T ∈ 𝒯, wt T * (contained T I).toInt
def centerValue (I Z : α → Bool) : ℤ :=
  scale 𝒯 wt * (↑(k + dist I Z) : ℤ) - (1 + ∑ T ∈ 𝒯, wt T * (test T Z I).toInt)

/-- The upper bounds hold for the minimum defining h. Only upper bounds
are required on the four flag splits. -/
structure HeightBounds : Prop where
  symmetric : ∀ I, h (opposite I) = h I
  ordinary : ∀ I, h I ≤ ordinaryValue 𝒯 wt I
  center : ∀ I Z, centers Z → h I ≤ centerValue 𝒯 wt k I Z

structure Selected : Prop where
  ab : h (AB ∘ u) = centerValue 𝒯 wt k (AB ∘ u) (State.z ∘ u)
  ac : h (AC ∘ u) = centerValue 𝒯 wt k (AC ∘ u) (State.w ∘ u)
  bc : h (BC ∘ u) = ordinaryValue 𝒯 wt (BC ∘ u)

def Fineq : Prop :=
  total (fun i => h (flagSet u i)) ≤ h (AB ∘ u) + h (AC ∘ u) + h (BC ∘ u)

def gap (i : Flag) := scale 𝒯 wt * countLabels (flagSet u i) - h (flagSet u i)

theorem gap_ordinary (hb : HeightBounds 𝒯 wt centers k h) (i : Flag) :
    flagCorrection u 𝒯 wt i ≤ gap u 𝒯 wt h i := by
  have hv := hb.ordinary (flagSet u i)
  change h (flagSet u i) ≤ scale 𝒯 wt * countLabels (flagSet u i) - flagCorrection u 𝒯 wt i at hv
  unfold gap
  omega

theorem gap_alternative (hb : HeightBounds 𝒯 wt centers k h) (hw : centers (State.w ∘ u))
    (hd : k + dist (fun x => !flagSet u d x) (State.w ∘ u) = countLabels (flagSet u d)) :
    altCorrection u 𝒯 wt ≤ gap u 𝒯 wt h d := by
  have hv := hb.center (opposite (flagSet u d)) _ hw
  rw [hb.symmetric] at hv
  change h (flagSet u d) ≤ scale 𝒯 wt *
      (↑(k + dist (fun x => !flagSet u d x) (State.w ∘ u)) : ℤ) - altCorrection u 𝒯 wt at hv
  rw [hd] at hv
  unfold gap
  omega

theorem selected_sum (hp : Selected u 𝒯 wt k h) :
    h (AB ∘ u) + h (AC ∘ u) + h (BC ∘ u) =
      scale 𝒯 wt * pairCost u k - pairCorrection u 𝒯 wt := by
  rw [hp.ab,hp.ac,hp.bc]
  have hs : pairCost u k =
      (k + dist (AB ∘ u) (State.z ∘ u)) + (k + dist (AC ∘ u) (State.w ∘ u)) +
      countLabels (BC ∘ u) := rfl
  have hc : pairCorrection u 𝒯 wt = 2 + ∑ T ∈ 𝒯, wt T *
      ((contained T (BC ∘ u)).toInt + (test T (State.z ∘ u) (AB ∘ u)).toInt +
      (test T (State.w ∘ u) (AC ∘ u)).toInt) := rfl
  rw [hs,hc]
  simp only [ordinaryValue, centerValue, Nat.cast_add, mul_add, sum_add_distrib]
  omega

theorem selected_close (hwt : ∀ T ∈ 𝒯, 0 ≤ wt T) (hb : HeightBounds 𝒯 wt centers k h)
    {I Z : α → Bool} (he : h I = centerValue 𝒯 wt k I Z) : close k I Z := by
  have hs := sum_nonneg hwt
  have ht : (∑ T ∈ 𝒯, wt T * (test T Z I).toInt) ≤ ∑ T ∈ 𝒯, wt T := by
    apply sum_le_sum
    intro T hT
    have hw := hwt T hT
    cases test T Z I <;> simp [hw]
  have hm : 0 ≤ scale 𝒯 wt := by unfold scale; omega
  have hmax : 1 + ∑ T ∈ 𝒯, wt T < scale 𝒯 wt := by unfold scale; omega
  have aux : ∀ X, h X = h I → k + dist I Z ≤ countLabels X := by
    intro X hx
    have hx' := hb.ordinary X
    rw [hx,he] at hx'
    unfold ordinaryValue centerValue at hx'
    have h₀ : 0 ≤ ∑ T ∈ 𝒯, wt T * (contained T X).toInt :=
      sum_nonneg fun T hT => Int.mul_nonneg (hwt T hT) ((by decide : ∀ b : Bool, 0 ≤ b.toInt) _)
    by_contra! hn
    have hn' : (countLabels X : ℤ) + 1 ≤ (↑(k + dist I Z) : ℤ) := by omega
    have hm' := Int.mul_le_mul_of_nonneg_left hn' hm
    rw [mul_add,mul_one] at hm'
    omega
  exact ⟨aux I rfl, aux (opposite I) (hb.symmetric I)⟩

/-- Direct form of the two-center criterion for an actual height function.
The effective corrections g are written as gaps from the ordinary flag costs.
For a flag with ordinary minimal cost this is exactly g of the paper. -/
theorem selected_criterion (hn : Fintype.card α = 4*k)
    (hd : dist (State.z ∘ u) (State.w ∘ u) = 2*k)
    (hwt : ∀ T ∈ 𝒯, 0 ≤ wt T) (hb : HeightBounds 𝒯 wt centers k h) (hp : Selected u 𝒯 wt k h)
    (hy : ∀ Y, centers Y → dist (State.z ∘ u) Y = 2*k ∨ dist (State.w ∘ u) Y = 2*k)
    (hg : Tie u → pairCorrection u 𝒯 wt ≤ total (gap u 𝒯 wt h)) : Fineq u h := by
  have hz := selected_close 𝒯 wt centers k h hwt hb hp.ab
  have hw := selected_close 𝒯 wt centers k h hwt hb hp.ac
  apply two_center_criterion u 𝒯 wt k hn hd hz hw centers hy
    hwt h (gap u 𝒯 wt h) (selected_sum u 𝒯 wt k h hp)
  · intro i _
    exact ⟨by simp [gap], gap_ordinary u 𝒯 wt centers k h hb i⟩
  · exact fun ht _ => hg ht

end Heights

section Symmetry

def switchFlag : Flag → Flag | a => a | b => c | c => b | d => d
def reverseFlag : Flag → Flag | a => d | b => c | c => b | d => a
def exchange (s : State) : State := ⟨switchFlag s.f,s.w,s.z⟩
def invert (s : State) : State := ⟨reverseFlag s.f,!s.z,!s.w⟩
def switched := exchange ∘ u
def reversed := invert ∘ u

theorem transforms (s : State) :
    (allowed s → allowed (exchange s) ∧ allowed (invert s)) ∧
    AB (exchange s) = AC s ∧ AC (exchange s) = AB s ∧ BC (exchange s) = BC s ∧
    AB (invert s) = (!AB s) ∧ AC (invert s) = (!AC s) ∧ BC (invert s) = BC s := by
  rcases s with ⟨f,z,w⟩
  cases f <;> cases z <;> cases w <;> decide

theorem swap_counts (𝓔 : Finset (Finset α)) :
    tally (switched u) 𝓔 (bad P) = tally u 𝓔 (bad Q) ∧
    tally (switched u) 𝓔 (bad Q) = tally u 𝓔 (bad P) := by
  have h₁ : ∀ s, P (exchange s) = Q s ∧ Q (exchange s) = P s ∧
      R (exchange s) = R s ∧ ((exchange s).f != d) = (s.f != d) := by
    rintro ⟨f,z,w⟩
    cases f <;> cases z <;> cases w <;> decide
  constructor <;> apply sum_congr rfl <;> intro T _ <;>
    simp only [bad, exceptional, both, crosses, cellIn, hits, switched, Function.comp_apply,
      (h₁ _).1, (h₁ _).2.1, (h₁ _).2.2.1, (h₁ _).2.2.2] <;>
    rw [Bool.and_comm (_ && _) (_ && _)] <;> rfl

variable [Fintype α] (𝒯 : Finset (Finset α)) (wt : Finset α → ℤ)
variable (centers : (α → Bool) → Prop) (k : ℕ) (h : (α → Bool) → ℤ)

theorem distant_switched :
    dist (State.z ∘ switched u) (State.w ∘ switched u) =
      dist (State.z ∘ u) (State.w ∘ u) := by
  apply sum_congr rfl
  intro x _
  change ((u x).w != (u x).z).toNat = ((u x).z != (u x).w).toNat
  cases (u x).w <;> cases (u x).z <;> rfl

theorem opposite_dist (I Z : α → Bool) : dist (opposite I) (opposite Z) = dist I Z := by
  apply sum_congr rfl
  intro x _
  change ((!I x) != (!Z x)).toNat = (I x != Z x).toNat
  cases I x <;> cases Z x <;> rfl

theorem opposite_value (I Z : α → Bool) :
    centerValue 𝒯 wt k (opposite I) (opposite Z) = centerValue 𝒯 wt k I Z := by
  unfold centerValue
  rw [opposite_dist]
  have htest : ∀ T, test T (opposite Z) (opposite I) = test T Z I := by
    intro T
    simp only [test, opposite, Bool.not_not]
    rw [Bool.and_comm (decide _) (decide _), Bool.or_comm]
    simp
  simp only [htest]

omit [Fintype α] in
theorem switched_sides :
    AB ∘ switched u = AC ∘ u ∧ AC ∘ switched u = AB ∘ u ∧ BC ∘ switched u = BC ∘ u := by
  exact ⟨funext fun x => (transforms (u x)).2.1, funext fun x => (transforms (u x)).2.2.1,
    funext fun x => (transforms (u x)).2.2.2.1⟩

omit [Fintype α] in
theorem reversed_sides :
    AB ∘ reversed u = opposite (AB ∘ u) ∧ AC ∘ reversed u = opposite (AC ∘ u) ∧
      BC ∘ reversed u = BC ∘ u := by
  exact ⟨funext fun x => (transforms (u x)).2.2.2.2.1,
    funext fun x => (transforms (u x)).2.2.2.2.2.1,
    funext fun x => (transforms (u x)).2.2.2.2.2.2⟩

omit [Fintype α] in
theorem switched_flags (i : Flag) : flagSet (switched u) i = flagSet u (switchFlag i) := by
  funext x
  change (switchFlag (u x).f == i) = ((u x).f == switchFlag i)
  cases i <;> cases (u x).f <;> rfl

omit [Fintype α] in
theorem reversed_flags (i : Flag) : flagSet (reversed u) i = flagSet u (reverseFlag i) := by
  funext x
  change (reverseFlag (u x).f == i) = ((u x).f == reverseFlag i)
  cases i <;> cases (u x).f <;> rfl

omit [Fintype α] in
theorem switched_f : Fineq (switched u) h ↔ Fineq u h := by
  obtain ⟨h₁,h₂,h₃⟩ := switched_sides u
  simp only [Fineq,total,switched_flags,switchFlag,h₁,h₂,h₃]
  omega

theorem reversed_f (hb : HeightBounds 𝒯 wt centers k h) :
    Fineq (reversed u) h ↔ Fineq u h := by
  obtain ⟨h₁,h₂,h₃⟩ := reversed_sides u
  simp only [Fineq,total,reversed_flags,reverseFlag,h₁,h₂,h₃,hb.symmetric]
  omega

theorem switched_selected (hp : Selected u 𝒯 wt k h) : Selected (switched u) 𝒯 wt k h := by
  obtain ⟨h₁,h₂,h₃⟩ := switched_sides u
  constructor
  · rw [h₁]; exact hp.ac
  · rw [h₂]; exact hp.ab
  · rw [h₃]; exact hp.bc

theorem reversed_selected (hb : HeightBounds 𝒯 wt centers k h) (hp : Selected u 𝒯 wt k h) :
    Selected (reversed u) 𝒯 wt k h := by
  obtain ⟨h₁,h₂,h₃⟩ := reversed_sides u
  have hz : State.z ∘ reversed u = opposite (State.z ∘ u) := rfl
  have hw : State.w ∘ reversed u = opposite (State.w ∘ u) := rfl
  constructor
  · rw [h₁,hz,opposite_value,hb.symmetric]; exact hp.ab
  · rw [h₂,hw,opposite_value,hb.symmetric]; exact hp.ac
  · rw [h₃]; exact hp.bc

end Symmetry

section Application
variable [Fintype α] (𝒯 : Finset (Finset α)) (wt : Finset α → ℤ)
variable (centers : (α → Bool) → Prop) (k : ℕ) (h : (α → Bool) → ℤ)
variable (𝓔 𝓚 𝓛 : Finset (Finset α))

/-- Z and W are centers of different directions. The distance and
separation fields are the incidence consequences used here. -/
structure Directions : Prop where
  first : centers (State.z ∘ u)
  second : centers (State.w ∘ u)
  distance : dist (State.z ∘ u) (State.w ∘ u) = 2*k
  separated : ∀ Y, centers Y → dist (State.z ∘ u) Y = 2*k ∨ dist (State.w ∘ u) Y = 2*k

structure CenterSizes : Prop where
  labels : Fintype.card α = 4*k
  closed : ∀ X, centers X → centers (opposite X)
  sizes : ∀ X, centers X → countLabels X = 2*k-1 ∨ countLabels X = 2*k+1

theorem swapped_directions (hd : Directions u centers k) : Directions (switched u) centers k :=
  ⟨hd.second, hd.first, (distant_switched u).trans hd.distance,
    fun Y hY => (hd.separated Y hY).symm⟩

theorem reversed_directions (hs : CenterSizes centers k) (hd : Directions u centers k) :
    Directions (reversed u) centers k := by
  refine ⟨hs.closed _ hd.first, hs.closed _ hd.second,
    (opposite_dist _ _).trans hd.distance, ?_⟩
  intro Y hY
  rcases hd.separated Y hY with hz|hw
  · left
    have he := equidistant k hs.labels hz false true
    rw [side_true,side_false] at he
    exact he
  · right
    have he := equidistant k hs.labels hw false true
    rw [side_true,side_false] at he
    exact he

/-- The two symmetries reduce all orders of the centers and all orders
of rP,rQ to one small-large case and one ordered small-small case. -/
theorem normalize
    (hs : CenterSizes centers k) (hb : HeightBounds 𝒯 wt centers k h)
    (hd : Directions u centers k) (hp : Selected u 𝒯 wt k h)
    (mixed : ∀ v : α → State, Directions v centers k → Selected v 𝒯 wt k h →
      size v State.z = 2*k-1 → size v State.w = 2*k+1 → Fineq v h)
    (small : ∀ v : α → State, Directions v centers k → Selected v 𝒯 wt k h →
      size v State.z = 2*k-1 → size v State.w = 2*k-1 →
      tally v 𝓔 (bad Q) ≤ tally v 𝓔 (bad P) → Fineq v h) : Fineq u h := by
  have order : ∀ v : α → State, Directions v centers k → Selected v 𝒯 wt k h →
      size v State.z = 2*k-1 → size v State.w = 2*k-1 → Fineq v h := by
    intro v hv hv' hz hw
    rcases le_total (tally v 𝓔 (bad Q)) (tally v 𝓔 (bad P)) with ha|ha
    · exact small v hv hv' hz hw ha
    · apply (switched_f v h).mp
      apply small _ (swapped_directions v centers k hv) (switched_selected v 𝒯 wt k h hv') hw hz
      rwa [(swap_counts v 𝓔).1,(swap_counts v 𝓔).2]
  have hz : size u State.z = 2*k-1 ∨ size u State.z = 2*k+1 := hs.sizes _ hd.first
  have hw : size u State.w = 2*k-1 ∨ size u State.w = 2*k+1 := hs.sizes _ hd.second
  rcases hz with hz|hz <;> rcases hw with hw|hw
  · exact order u hd hp hz hw
  · exact mixed u hd hp hz hw
  · exact (switched_f u h).mp
      (mixed _ (swapped_directions u centers k hd) (switched_selected u 𝒯 wt k h hp) hw hz)
  · apply (reversed_f u 𝒯 wt centers k h hb).mp
    apply order _ (reversed_directions u centers k hs hd) (reversed_selected u 𝒯 wt centers k h hb hp)
    · have hc : size u State.z + size (reversed u) State.z = Fintype.card α :=
        complements (State.z ∘ u)
      rw [hs.labels] at hc
      omega
    · have hc : size u State.w + size (reversed u) State.w = Fintype.card α :=
        complements (State.w ∘ u)
      rw [hs.labels] at hc
      omega

variable [DecidableEq α]

/-- Theorem 8.16 in the two-center branch. -/
theorem uniform_fineq {β δ : Type*} (B : β → Finset α) (dir : β → δ) {dz dw : δ}
    (hne : dz ≠ dw) (hz : centerBlocks u B dir State.z dz) (hw : centerBlocks u B dir State.w dw)
    (he : blockPairs 𝓔 B dir) (hf : fourMeet B dir) (hn : nonemptyFamily 𝓔)
    (hcard : Fintype.card α = 4*k) (hd : Directions u centers k)
    (hb : HeightBounds 𝓔 (fun _ => 1) centers k h) (hp : Selected u 𝓔 (fun _ => 1) k h) :
    Fineq u h := by
  apply selected_criterion u 𝓔 (fun _ => 1) centers k h hcard hd.distance
    (fun _ _ => by decide) hb hp hd.separated
  intro ht
  apply margin_suffices u 𝓔 (fun _ => 1) _ (gap_ordinary u _ _ centers k h hb)
  exact uniform_from_blocks u 𝓔 B dir hne hz hw he hf ht hn

/-- Specialize (C1)–(C3) and the block witnesses at the indicated centers. -/
structure Facts25 : Prop where
  nonemptyE : nonemptyFamily 𝓔
  nonemptyK : nonemptyFamily 𝓚
  cardK : 𝓚.card = 1300
  witnessesE : ∀ v, Directions v centers 13 → witnesses v 𝓔
  c1 : ∀ v, Directions v centers 13 → size v State.z = 25 → size v State.w = 27 → meetsBoth v 𝓔
  c2 : ∀ v, Directions v centers 13 → size v State.z = 25 → size v State.w = 25 →
    missesNoS v 𝓔 ∧ KIncidence v 𝓔 𝓚
  c3 : ∀ v, Directions v centers 13 → size v State.z = 25 → size v State.w = 25 →
    ∀ T U, excIn v 𝓔 T → excIn v 𝓔 U → T ≠ U →
      7 ≤ (unionTwo v P T U).card ∧ 7 ≤ (unionTwo v Q T U).card

/-- The weighted theorem in order 25 for every orientation of two different directions. -/
theorem weighted25_fineq (hs : CenterSizes centers 13) (hb : HeightBounds 𝒯 wt centers 13 h)
    (hd : Directions u centers 13) (hp : Selected u 𝒯 wt 13 h)
    (hf : WeightedFamily 𝒯 wt 𝓔 𝓚 ∅ 4000 0)
    (hi : Facts25 centers 𝓔 𝓚) : Fineq u h := by
  have hwt := weights_nonnegative 𝒯 wt 𝓔 𝓚 ∅ hf (by decide) (by decide)
  apply normalize u 𝒯 wt centers 13 h 𝓔 hs hb hd hp
  · intro v hv hv' hz hw
    apply selected_criterion v 𝒯 wt centers 13 h hs.labels hv.distance hwt hb hv' hv.separated
    intro ht
    apply criterion25 v 𝒯 wt 𝓔 𝓚 hf _ (gap_ordinary v 𝒯 wt centers 13 h hb)
    exact mixed25 v 𝓔 𝓚 ht hi.nonemptyE hi.nonemptyK (hi.witnessesE v hv)
      (hi.c1 v hv hz hw) hi.cardK
  · intro v hv hv' hz hw _
    apply selected_criterion v 𝒯 wt centers 13 h hs.labels hv.distance hwt hb hv' hv.separated
    intro ht
    apply criterion25 v 𝒯 wt 𝓔 𝓚 hf _ (gap_ordinary v 𝒯 wt centers 13 h hb)
    obtain ⟨hc,hk⟩ := hi.c2 v hv hz hw
    exact small25 v 𝓔 𝓚 ht hi.nonemptyE hi.nonemptyK (hi.witnessesE v hv)
      hi.cardK hc hk (selected_close 𝒯 wt centers 13 h hwt hb hv'.ab)
      (selected_close 𝒯 wt centers 13 h hwt hb hv'.ac) hz hw (hi.c3 v hv hz hw)

omit [DecidableEq α] in
theorem cell_sizes17 (hn : Fintype.card α = 36)
    (hd : dist (State.z ∘ u) (State.w ∘ u) = 18)
    (hz : size u State.z = 17) (hw : size u State.w = 17) :
    size u S = 10 ∧ size u P = 9 := by
  have pt : ∀ s : State,
      (S s).toNat + (S s).toNat + s.z.toNat + s.w.toNat + (s.z != s.w).toNat = 2 ∧
      (P s).toNat + (P s).toNat + s.w.toNat = s.z.toNat + (s.z != s.w).toNat := by
    rintro ⟨f,z,w⟩
    cases f <;> cases z <;> cases w <;> decide
  have h₁ := sum_congr (s₁ := univ) rfl (fun x _ => (pt (u x)).1)
  have h₂ := sum_congr (s₁ := univ) rfl (fun x _ => (pt (u x)).2)
  simp only [size,dist,countLabels,Function.comp_apply,sum_add_distrib,sum_const,card_univ,
    nsmul_eq_mul] at *
  simp [hn] at h₁
  omega

/-- Incidence data for the order 17 application. c5 is needed only on ties
and is specialized at the four-element set D ∩ P. -/
structure Facts17 : Prop where
  sizeE : ∀ T ∈ 𝓔, 4 < T.card
  nonemptyK : nonemptyFamily 𝓚
  sizeL : ∀ T ∈ 𝓛, 4 < T.card
  cardK : 𝓚.card = 612
  cardL : 𝓛.card = 4896
  witnessesE : ∀ v, Directions v centers 9 → witnesses v 𝓔
  c1 : ∀ v, Directions v centers 9 → size v State.z = 17 → size v State.w = 19 → meetsBoth v 𝓔
  c2 : ∀ v, Directions v centers 9 → size v State.z = 17 → size v State.w = 17 →
    missesNoS v 𝓔 ∧ KIncidence v 𝓔 𝓚
  c4 : ∀ v, Directions v centers 9 → size v State.z = 17 → size v State.w = 17 →
    missesNoS v 𝓛 ∧ Trace17 v 𝓔 𝓛 P ∧ Trace17 v 𝓔 𝓛 Q
  c5 : ∀ v, Directions v centers 9 → size v State.z = 17 → size v State.w = 17 → Tie v →
    counts17 v 𝓔 𝓛

/-- The weighted theorem in order 17 for every orientation of two different directions. -/
theorem weighted17_fineq (hs : CenterSizes centers 9) (hb : HeightBounds 𝒯 wt centers 9 h)
    (hd : Directions u centers 9) (hp : Selected u 𝒯 wt 9 h)
    (hf : WeightedFamily 𝒯 wt 𝓔 𝓚 𝓛 100000000 10000)
    (hi : Facts17 centers 𝓔 𝓚 𝓛) : Fineq u h := by
  have hwt := weights_nonnegative 𝒯 wt 𝓔 𝓚 𝓛 hf (by decide) (by decide)
  have he : nonemptyFamily 𝓔 := fun T hT => card_pos.mp (lt_trans (by decide) (hi.sizeE T hT))
  have hl : nonemptyFamily 𝓛 := fun T hT => card_pos.mp (lt_trans (by decide) (hi.sizeL T hT))
  apply normalize u 𝒯 wt centers 9 h 𝓔 hs hb hd hp
  · intro v hv hv' hz hw
    apply selected_criterion v 𝒯 wt centers 9 h hs.labels hv.distance hwt hb hv' hv.separated
    intro ht
    apply criterion17 v 𝒯 wt 𝓔 𝓚 𝓛 hf _ (gap_ordinary v 𝒯 wt centers 9 h hb)
      (gap_alternative v 𝒯 wt centers 9 h hb hv.second)
    exact Or.inl (mixed17 v 𝓔 𝓚 𝓛 ht he hi.nonemptyK hl (hi.witnessesE v hv)
      (hi.c1 v hv hz hw) hi.cardK hi.cardL)
  · intro v hv hv' hz hw hord
    apply selected_criterion v 𝒯 wt centers 9 h hs.labels hv.distance hwt hb hv' hv.separated
    intro ht
    apply criterion17 v 𝒯 wt 𝓔 𝓚 𝓛 hf _ (gap_ordinary v 𝒯 wt centers 9 h hb)
      (gap_alternative v 𝒯 wt centers 9 h hb hv.second)
    obtain ⟨hc,hk⟩ := hi.c2 v hv hz hw
    obtain ⟨hsl,hp',hq'⟩ := hi.c4 v hv hz hw
    obtain ⟨hS,hP⟩ := cell_sizes17 v hs.labels hv.distance hz hw
    exact small17 v 𝓔 𝓚 𝓛 ht he hi.nonemptyK hl (hi.witnessesE v hv)
      hi.cardK hc hsl hk (selected_close 𝒯 wt centers 9 h hwt hb hv'.ab)
      (selected_close 𝒯 wt centers 9 h hwt hb hv'.ac) hz hw hS hP hi.sizeE hi.sizeL
      hp' hq' hord (hi.c5 v hv hz hw ht)

end Application

section BasicHeight
variable [Fintype α] (𝒯 : Finset (Finset α)) (wt : Finset α → ℤ)
variable (centers : (α → Bool) → Prop) (k : ℕ) (h : (α → Bool) → ℤ)

/-- The definition of h by a minimum, expressed as the lower bound on all
entries together with attainment on one of them. -/
structure IsMinimum : Prop where
  ordinary : ∀ I, h I ≤ ordinaryValue 𝒯 wt I
  other : ∀ I, h I ≤ ordinaryValue 𝒯 wt (opposite I)
  center : ∀ I Z, centers Z → h I ≤ centerValue 𝒯 wt k I Z
  attains : ∀ I, h I = ordinaryValue 𝒯 wt I ∨ h I = ordinaryValue 𝒯 wt (opposite I) ∨
    ∃ Z, centers Z ∧ h I = centerValue 𝒯 wt k I Z

theorem minimum_bounds (hs : CenterSizes centers k) (hm : IsMinimum 𝒯 wt centers k h) :
    HeightBounds 𝒯 wt centers k h := by
  have ho : ∀ X : α → Bool, opposite (opposite X) = X := by
    intro X
    funext x
    simp [opposite]
  have hle : ∀ I, h (opposite I) ≤ h I := by
    intro I
    rcases hm.attains I with he|he|⟨Z,hz,he⟩
    · rw [he]
      simpa only [ho] using hm.other (opposite I)
    · rw [he]
      exact hm.ordinary _
    · rw [he,← opposite_value 𝒯 wt k I Z]
      exact hm.center _ _ (hs.closed Z hz)
  exact ⟨fun I => le_antisymm (hle I) (by simpa only [ho] using hle (opposite I)),
    hm.ordinary, hm.center⟩

omit [Fintype α] in
theorem correction_strict (hw : ∀ T ∈ 𝒯, 0 ≤ wt T) (p : Finset α → Bool) :
    0 ≤ scale 𝒯 wt ∧ 1 + (∑ T ∈ 𝒯, wt T * (p T).toInt) < scale 𝒯 wt := by
  have h := sum_nonneg hw
  have hp : (∑ T ∈ 𝒯, wt T * (p T).toInt) ≤ ∑ T ∈ 𝒯, wt T := by
    apply sum_le_sum
    intro T hT
    have hv := hw T hT
    cases p T <;> simp [hv]
  unfold scale
  omega

theorem larger_ordinary (hw : ∀ T ∈ 𝒯, 0 ≤ wt T) {n : ℕ} (I : α → Bool)
    (hc : n < countLabels I) : scale 𝒯 wt * n < ordinaryValue 𝒯 wt I := by
  obtain ⟨hm,hb⟩ := correction_strict 𝒯 wt hw (fun T => contained T I)
  have hn : (n : ℤ) + 1 ≤ (countLabels I : ℤ) := by omega
  have he := Int.mul_le_mul_of_nonneg_left hn hm
  rw [mul_add,mul_one] at he
  unfold ordinaryValue
  omega

theorem larger_center (hw : ∀ T ∈ 𝒯, 0 ≤ wt T) {n : ℕ} (I Z : α → Bool)
    (hc : n < k + dist I Z) : scale 𝒯 wt * n < centerValue 𝒯 wt k I Z := by
  obtain ⟨hm,hb⟩ := correction_strict 𝒯 wt hw (fun T => test T Z I)
  have hn : (n : ℤ) + 1 ≤ (↑(k + dist I Z) : ℤ) := by omega
  have he := Int.mul_le_mul_of_nonneg_left hn hm
  rw [mul_add,mul_one] at he
  unfold centerValue
  omega

theorem count_filter (I : α → Bool) :
    countLabels I = (univ.filter (fun x => I x)).card := by
  refine Eq.trans ?_ (sum_boole (R := ℕ) (fun x => I x = true) univ)
  apply sum_congr rfl
  intro x _
  cases I x <;> rfl

/-- The small-side values of the height, in particular h({i}) = M and h({i,j}) = 2M. -/
theorem height_small (hs : CenterSizes centers k) (hm : IsMinimum 𝒯 wt centers k h)
    (hw : ∀ T ∈ 𝒯, 0 ≤ wt T) (ht : ∀ T ∈ 𝒯, 2 < T.card) (hk : 3 ≤ k)
    (I : α → Bool) (hi : countLabels I ≤ 2) : h I = scale 𝒯 wt * countLabels I := by
  have he : ordinaryValue 𝒯 wt I = scale 𝒯 wt * countLabels I := by
    have hz : ∀ T ∈ 𝒯, contained T I = false := by
      intro T hT
      by_contra! hv
      have h₁ : ∀ x ∈ T, I x = true := by simpa [contained] using hv
      have h₂ : T ⊆ univ.filter (fun x => I x) :=
        fun x hx => mem_filter.mpr ⟨mem_univ _,h₁ x hx⟩
      have h₃ := card_le_card h₂
      rw [← count_filter] at h₃
      exact (ht T hT).not_ge (h₃.trans hi)
    have hsum : (∑ T ∈ 𝒯, wt T * (contained T I).toInt) = 0 := by
      apply sum_eq_zero
      intro T hT
      simp [hz T hT]
    simp [ordinaryValue,hsum]
  have hl := (hm.ordinary I).trans_eq he
  rcases hm.attains I with ha|ha|⟨Z,_,ha⟩
  · exact ha.trans he
  · have hc : countLabels I + countLabels (opposite I) = 4*k := (complements I).trans hs.labels
    have hh := larger_ordinary 𝒯 wt hw (n := countLabels I) (opposite I) (by omega)
    omega
  · have hh := larger_center 𝒯 wt k hw (n := countLabels I) I Z (by omega)
    omega

theorem center_self (I : α → Bool) : centerValue 𝒯 wt k I I = scale 𝒯 wt * k - 1 := by
  have ht : ∀ T : Finset α, test T I I = false := by
    intro T
    unfold test
    simp only [Bool.and_self]
    generalize decide (∃ x ∈ T, I x = true) = a₀
    generalize decide (∃ x ∈ T, (!I x) = true) = b₀
    cases a₀ <;> cases b₀ <;> rfl
  have hd : dist I I = 0 := by simp [dist,countLabels]
  simp [centerValue,ht,hd]

theorem positive_dist {I Z : α → Bool} (hne : I ≠ Z) : 0 < dist I Z := by
  rw [dist,count_filter,card_pos]
  by_contra h
  apply hne
  funext x
  by_contra! hne'
  exact h ⟨x,mem_filter.mpr ⟨mem_univ _,by simp [hne']⟩⟩

/-- In particular, the height at every block is Mk - 1. -/
theorem height_center (hs : CenterSizes centers k) (hm : IsMinimum 𝒯 wt centers k h)
    (hw : ∀ T ∈ 𝒯, 0 ≤ wt T) (hk : 3 ≤ k)
    (I : α → Bool) (hi : centers I) : h I = scale 𝒯 wt * k - 1 := by
  have hl := (hm.center I I hi).trans_eq (center_self 𝒯 wt k I)
  have hc : ∀ X, centers X → k < countLabels X := by
    intro X hx
    have hv := hs.sizes X hx
    omega
  rcases hm.attains I with ha|ha|⟨Z,_,ha⟩
  · have hh := larger_ordinary 𝒯 wt hw I (hc I hi)
    omega
  · have hh := larger_ordinary 𝒯 wt hw (opposite I) (hc _ (hs.closed I hi))
    omega
  · by_cases he : I = Z
    · subst Z
      exact ha.trans (center_self 𝒯 wt k I)
    · have hp := positive_dist he
      have hh := larger_center 𝒯 wt k hw (n := k) I Z (by omega)
      omega

/-- Actual finite minimum defining the height for an enumerated set of centers. -/
def candidates (C : Finset (α → Bool)) (I : α → Bool) : Finset ℤ :=
  insert (ordinaryValue 𝒯 wt I)
    (insert (ordinaryValue 𝒯 wt (opposite I)) (C.image (centerValue 𝒯 wt k I)))

theorem nonempty_candidates (C : Finset (α → Bool)) (I : α → Bool) :
    (candidates 𝒯 wt k C I).Nonempty := insert_nonempty _ _

def height (C : Finset (α → Bool)) (I : α → Bool) :=
  (candidates 𝒯 wt k C I).min' (nonempty_candidates 𝒯 wt k C I)

theorem height_minimum (C : Finset (α → Bool)) :
    IsMinimum 𝒯 wt (fun Z => Z ∈ C) k (height 𝒯 wt k C) := by
  constructor
  · intro I
    exact min'_le _ _ (mem_insert_self _ _)
  · intro I
    exact min'_le _ _ (mem_insert_of_mem (mem_insert_self _ _))
  · intro I Z hz
    exact min'_le _ _ (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hz)))
  · intro I
    have hv : height 𝒯 wt k C I ∈ candidates 𝒯 wt k C I :=
      min'_mem _ (nonempty_candidates 𝒯 wt k C I)
    simp only [candidates, mem_insert, mem_image] at hv
    rcases hv with ha|ha|⟨Z,hz,ha⟩
    · exact Or.inl ha
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr ⟨Z,hz,ha.symm⟩)

theorem height_bounds (C : Finset (α → Bool)) (hs : CenterSizes (fun Z => Z ∈ C) k) :
    HeightBounds 𝒯 wt (fun Z => Z ∈ C) k (height 𝒯 wt k C) :=
  minimum_bounds 𝒯 wt _ k _ hs (height_minimum 𝒯 wt k C)

end BasicHeight

section Table
variable [Fintype α] [DecidableEq α]

/-- Explicit interpretation of the two Boolean tests used in (C5). -/
theorem c5_tests (T : Finset α) :
    (inJ (hits u T) ↔ T ⊆ traceOn u S univ ∪ dTrace u P) ∧
    (inU (hits u T) ↔ crosses (hits u T) State.w ∧
      (T.filter fun x => !(u x).w) ⊆ traceOn u P univ \ dTrace u P) := by
  constructor
  · simp [inJ, inside_iff, subset_iff, traceOn, dTrace]
  · simp only [inU, Bool.and_eq_true, subset_iff, mem_filter, mem_sdiff,
      traceOn, dTrace, mem_univ, true_and, Bool.not_eq_true']
    simp [hits, and_imp]
    intro _
    constructor
    · intro h x hx hw
      have hh := h x hx hw
      exact ⟨hh.1,fun _ => hh.2⟩
    · intro h x hx hw
      have hh := h hx hw
      exact ⟨hh.1,hh.2 hh.1⟩

variable (𝒯 : Finset (Finset α)) (wt : Finset α → ℤ) (𝓔 𝓚 𝓛 : Finset (Finset α))

omit [Fintype α] in
theorem weighted_scale {e l : ℤ} (hf : WeightedFamily 𝒯 wt 𝓔 𝓚 𝓛 e l) :
    scale 𝒯 wt = 3 * (1 + e * 𝓔.card + 3 * 𝓚.card + l * 𝓛.card) := by
  have hs := combine 𝒯 wt 𝓔 𝓚 𝓛 hf (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul] at hs
  unfold scale
  rw [hs]
  omega

omit [Fintype α] in
theorem scale25 (hf : WeightedFamily 𝒯 wt 𝓔 𝓚 ∅ 4000 0)
    (he : 𝓔.card = 1300) (hk : 𝓚.card = 1300) :
    scale 𝒯 wt = 15611703 := by
  rw [weighted_scale 𝒯 wt 𝓔 𝓚 ∅ hf, he, hk, card_empty]
  decide

omit [Fintype α] in
theorem scale17 (hf : WeightedFamily 𝒯 wt 𝓔 𝓚 𝓛 100000000 10000)
    (he : 𝓔.card = 612) (hk : 𝓚.card = 612) (hl : 𝓛.card = 4896) :
    scale 𝒯 wt = 183746885511 := by
  rw [weighted_scale 𝒯 wt 𝓔 𝓚 𝓛 hf, he, hk, hl]
  decide

end Table

#print axioms ties
#print axioms loss_lemma
#print axioms height_bounds
#print axioms height_center
#print axioms height_small
#print axioms two_center_criterion
#print axioms uniform_fineq
#print axioms weighted17_fineq
#print axioms weighted25_fineq

end FP.Ties
