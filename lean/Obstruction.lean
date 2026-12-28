import Mathlib.Tactic.Abel
import Mathlib.Topology.Irreducible
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.Ring

/-!
# Characteristic two, §4.4, Proposition 4.2

The main theorem `obstruction` has two geometric inputs, `Boundary` and
`Sections`, specified near the end of this file. We first work from (4.4)
and the unit determinants (`Evaluations`). We prove (4.5) and multiply 42
instances, avoiding the group orbit argument. We then derive the requisite
factorization and evaluation hypotheses from the geometric inputs.
`no_lift` and `no_ray` give the two resulting contradictions of Corollary 4.3.
-/
namespace FP.Obstruction

/- Both (a,c) and B_{a,c} have code 4a + c/2. The field is represented by
the three binary coefficients of 1,u,u², with u³ = u+1. -/
abbrev Label := Fin 32
abbrev Block := Fin 32

def timesU (x : ℕ) := if x < 4 then x * 2 else (x * 2) ^^^ 11

def mul8 (x y : ℕ) : ℕ :=
  (if (y &&& 1) = 0 then 0 else x) ^^^
  (if (y &&& 2) = 0 then 0 else timesU x) ^^^
  (if (y &&& 4) = 0 then 0 else timesU (timesU x))

def L8 (x : ℕ) := mul8 x x ^^^ x
def dir (b : Block) := b.val / 4
def onBlock (X : Block) (i : Label) :=
  i.val % 4 = ((X.val % 4) ^^^ (L8 (mul8 (dir X) (i.val / 4)) / 2))

def incident (X Y : Block) (i j : Label) : Prop :=
  i ≠ j ∧ dir X ≠ dir Y ∧ onBlock X i ∧ onBlock X j ∧ onBlock Y i ∧ onBlock Y j

instance (X Y : Block) (i j : Label) : Decidable (incident X Y i j) := by
  unfold incident onBlock
  infer_instance

/-- A configuration for one triangle relation, listing X, four labels,
then Y_xa, Y_xb, Y_xc, Y_ab, Y_bc, Y_ca. -/
structure Row where
  X : Block
  x : Label
  a : Label
  b : Label
  c : Label
  A : Block
  B : Block
  C : Block
  D : Block
  E : Block
  F : Block

def Row.valid (r : Row) :=
  incident r.X r.A r.x r.a ∧ incident r.X r.B r.x r.b ∧ incident r.X r.C r.x r.c ∧
  incident r.X r.D r.a r.b ∧ incident r.X r.E r.b r.c ∧ incident r.X r.F r.c r.a ∧
  dir r.A ≠ dir r.D ∧ dir r.B ≠ dir r.E ∧ dir r.C ≠ dir r.F

instance (r : Row) : Decidable r.valid := by
  unfold Row.valid
  infer_instance

abbrev Pair := Block × Block
def Row.left (r : Row) : List Pair := [(r.A,r.D), (r.B,r.E), (r.C,r.F)]
def Row.right (r : Row) : List Pair := [(r.B,r.D), (r.C,r.E), (r.A,r.F)]

/- The translates of (10,1,0,2,4) and (12,2,1,4,5), in the notation of
the paper. Their incidences are verified directly below. -/
def rows : List Row := [
  ⟨4, 4, 0, 11, 17, 0, 30, 15, 16, 10, 24⟩,
  ⟨4, 4, 0, 17, 26, 0, 15, 21, 24, 19, 8⟩,
  ⟨4, 4, 0, 26, 11, 0, 21, 30, 8, 25, 16⟩,
  ⟨8, 20, 0, 7, 9, 0, 22, 27, 12, 18, 28⟩,
  ⟨8, 20, 0, 9, 14, 0, 27, 5, 28, 15, 16⟩,
  ⟨8, 20, 0, 14, 7, 0, 5, 22, 16, 29, 12⟩,
  ⟨16, 28, 0, 23, 5, 0, 6, 31, 24, 14, 20⟩,
  ⟨16, 28, 0, 5, 18, 0, 31, 9, 20, 27, 12⟩,
  ⟨16, 28, 0, 18, 23, 0, 9, 6, 12, 21, 24⟩,
  ⟨12, 24, 0, 31, 21, 0, 10, 23, 28, 26, 4⟩,
  ⟨12, 24, 0, 21, 10, 0, 23, 17, 4, 31, 24⟩,
  ⟨12, 24, 0, 10, 31, 0, 17, 10, 24, 5, 28⟩,
  ⟨24, 12, 0, 27, 29, 0, 18, 7, 20, 30, 8⟩,
  ⟨24, 12, 0, 29, 6, 0, 7, 13, 8, 23, 28⟩,
  ⟨24, 12, 0, 6, 27, 0, 13, 18, 28, 9, 20⟩,
  ⟨28, 16, 0, 15, 25, 0, 14, 11, 4, 22, 16⟩,
  ⟨28, 16, 0, 25, 22, 0, 11, 25, 16, 7, 20⟩,
  ⟨28, 16, 0, 22, 15, 0, 25, 14, 20, 17, 4⟩,
  ⟨20, 8, 0, 19, 13, 0, 26, 19, 8, 6, 12⟩,
  ⟨20, 8, 0, 13, 30, 0, 19, 29, 12, 11, 4⟩,
  ⟨20, 8, 0, 30, 19, 0, 29, 26, 4, 13, 8⟩,
  ⟨5, 10, 5, 16, 20, 31, 11, 22, 14, 0, 27⟩,
  ⟨6, 19, 6, 24, 28, 13, 17, 31, 23, 0, 9⟩,
  ⟨7, 25, 7, 8, 12, 22, 26, 13, 29, 0, 18⟩,
  ⟨9, 6, 21, 8, 28, 23, 19, 6, 26, 0, 31⟩,
  ⟨10, 11, 22, 12, 24, 25, 13, 23, 7, 0, 17⟩,
  ⟨11, 13, 23, 4, 16, 6, 30, 25, 21, 0, 14⟩,
  ⟨17, 22, 29, 4, 24, 7, 15, 10, 30, 0, 23⟩,
  ⟨18, 7, 30, 16, 12, 29, 25, 7, 11, 0, 13⟩,
  ⟨19, 17, 31, 20, 8, 10, 22, 29, 5, 0, 26⟩,
  ⟨13, 30, 25, 20, 12, 11, 27, 18, 22, 0, 7⟩,
  ⟨14, 23, 26, 8, 16, 21, 29, 11, 19, 0, 25⟩,
  ⟨15, 9, 27, 28, 4, 18, 6, 21, 9, 0, 30⟩,
  ⟨25, 26, 13, 28, 16, 19, 31, 14, 6, 0, 11⟩,
  ⟨26, 31, 14, 4, 8, 5, 21, 19, 15, 0, 29⟩,
  ⟨27, 5, 15, 24, 20, 14, 10, 5, 17, 0, 22⟩,
  ⟨29, 14, 17, 24, 8, 15, 23, 26, 10, 0, 19⟩,
  ⟨30, 27, 18, 20, 4, 9, 5, 15, 27, 0, 21⟩,
  ⟨31, 21, 19, 12, 28, 26, 18, 9, 13, 0, 6⟩,
  ⟨21, 18, 9, 12, 4, 27, 7, 30, 18, 0, 15⟩,
  ⟨22, 15, 10, 28, 20, 17, 9, 27, 31, 0, 5⟩,
  ⟨23, 29, 11, 16, 24, 30, 14, 17, 25, 0, 10⟩]

def normalize (p : Pair) : Pair := if p.1 ≤ p.2 then p else p.swap

def parity : List Pair → Bool
  | [] => false
  | p :: t => if p.1 ≤ p.2 then parity t else !(parity t)

def byCode (p q : Pair) : Bool := decide (32*p.1.val + p.2.val ≤ 32*q.1.val + q.2.val)

def insertPair (p : Pair) : List Pair → List Pair
  | [] => [p]
  | q :: t => if byCode p q then p :: q :: t else q :: insertPair p t

def sortPairs : List Pair → List Pair
  | [] => []
  | p :: t => insertPair p (sortPairs t)

theorem insert_perm (p : Pair) (l : List Pair) : (insertPair p l).Perm (p :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons q t ih =>
    rw [insertPair]
    split
    · exact List.Perm.refl _
    · exact (ih.cons q).trans (List.Perm.swap p q t)

theorem sort_perm (l : List Pair) : (sortPairs l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons p t ih => exact (insert_perm p _).trans (ih.cons p)

def sortedPairs (l : List Pair) := sortPairs (l.map normalize)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row_check : rows.all (fun r => decide r.valid) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem sign_check :
    parity (rows.flatMap Row.left) = false ∧
    parity (rows.flatMap Row.right) = true ∧
    sortedPairs (rows.flatMap Row.left) = sortedPairs (rows.flatMap Row.right) := by
  decide +kernel


variable {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Here M and N are the modules of sections of the two line bundles
ℳ and ℒ. The sections z_i are differences from a fixed reference label.
The two linear evaluations include choices of trivializations at two points. -/
structure Evaluations (R M N : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] where
  z : Label → N
  s : Block → M
  lam : Label → Label → Rˣ
  times : Block → M →ₗ[R] N
  injective : ∀ X, Function.Injective (times X)
  factor : ∀ {X Y i j}, incident X Y i j →
    z i - z j = (lam i j : R) • times X (s Y)
  v : M →ₗ[R] R
  w : M →ₗ[R] R
  det_unit : ∀ {X Y}, dir X ≠ dir Y →
    IsUnit (v (s X) * w (s Y) - w (s X) * v (s Y))

variable (g : Evaluations R M N)
def bracket (p : Pair) : R :=
  g.v (g.s p.1) * g.w (g.s p.2) - g.w (g.s p.1) * g.v (g.s p.2)

theorem swap_bracket (p : Pair) : bracket g p.swap = -bracket g p := by
  change g.v (g.s p.2) * g.w (g.s p.1) - g.w (g.s p.2) * g.v (g.s p.1) = _
  unfold bracket
  ring

theorem two_terms {X A B D : Block} {x a b : Label}
    (ha : incident X A x a) (hb : incident X B x b) (hd : incident X D a b) :
    (g.lam x a : R) * bracket g (A,D) = (g.lam x b : R) * bracket g (B,D) := by
  have cancel : (g.lam x b : R) • g.s B - (g.lam x a : R) • g.s A =
      (g.lam a b : R) • g.s D := by
    apply g.injective X
    rw [map_sub, map_smul, map_smul, map_smul,
      ← g.factor hb, ← g.factor ha, ← g.factor hd, sub_sub_sub_cancel_left]
  have val (f : M →ₗ[R] R) :
      (g.lam x b : R) * f (g.s B) - (g.lam x a : R) * f (g.s A) =
      (g.lam a b : R) * f (g.s D) := by
    simpa only [map_sub, map_smul, smul_eq_mul] using congrArg f cancel
  symm
  rw [← sub_eq_zero]
  calc
    _ = ((g.lam x b : R) * g.v (g.s B) - (g.lam x a : R) * g.v (g.s A)) * g.w (g.s D) -
        ((g.lam x b : R) * g.w (g.s B) - (g.lam x a : R) * g.w (g.s A)) * g.v (g.s D) := by
      simp only [bracket]
      ring
    _ = 0 := by rw [val, val]; ring

def prod (l : List Pair) : R := (l.map (bracket g)).prod

/-- Formula (4.5) follows by multiplying three identities and cancelling
the units. No assumption that the coefficient ring is a domain is needed. -/
theorem triangle (r : Row) (hr : r.valid) :
    prod g r.left = prod g r.right ∧ IsUnit (prod g r.left) := by
  rcases hr with ⟨ha,hb,hc,hd,he,hf,hu,hv,hw⟩
  simp only [prod, Row.left, Row.right, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  constructor
  · apply ((g.lam r.x r.a).isUnit.mul
        ((g.lam r.x r.b).isUnit.mul (g.lam r.x r.c).isUnit)).mul_left_cancel
    calc
      _ = ((g.lam r.x r.a : R) * bracket g (r.A,r.D)) *
          ((g.lam r.x r.b : R) * bracket g (r.B,r.E)) *
          ((g.lam r.x r.c : R) * bracket g (r.C,r.F)) := by ring
      _ = _ := by rw [two_terms g ha hb hd, two_terms g hb hc he, two_terms g hc ha hf]; ring
  · exact (g.det_unit hu).mul ((g.det_unit hv).mul (g.det_unit hw))

theorem many_triangles (l : List Row) (h : ∀ r ∈ l, r.valid) :
    prod g (l.flatMap Row.left) = prod g (l.flatMap Row.right) ∧
    IsUnit (prod g (l.flatMap Row.left)) := by
  induction l with
  | nil => simp [prod]
  | cons r t ih =>
    obtain ⟨hr,hu⟩ := triangle g r (h r (by simp))
    obtain ⟨ht,hv⟩ := ih (fun s hs => h s (by simp [hs]))
    have hmul (a b : List Pair) : prod g (a ++ b) = prod g a * prod g b := by
      simp only [prod, List.map_append, List.prod_append]
    simp only [List.flatMap_cons, hmul]
    exact ⟨congrArg₂ (· * ·) hr ht, hu.mul hv⟩

theorem sort_prod (l : List Pair) :
    prod g (sortedPairs l) = prod g (l.map normalize) :=
  ((sort_perm _).map (bracket g)).prod_eq

theorem sign_prod (l : List Pair) :
    prod g l = if parity l then -prod g (l.map normalize) else prod g (l.map normalize) := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    have hmul (a : Pair) (b : List Pair) : prod g (a :: b) = bracket g a * prod g b := by
      simp only [prod, List.map_cons, List.prod_cons]
    simp only [hmul, List.map_cons, parity, normalize]
    rw [ih]
    by_cases h : p.1 ≤ p.2 <;> cases hp : parity t <;> simp [h, swap_bracket]

/-- The algebraic obstruction of Proposition 4.2, valid over an arbitrary
commutative ring as soon as the geometric evaluation data exist. -/
theorem two_eq_zero (data : Evaluations R M N) : (2 : R) = 0 := by
  have valid : ∀ r ∈ rows, r.valid := fun r hr =>
    of_decide_eq_true ((List.all_eq_true.mp row_check) r hr)
  obtain ⟨he,hu⟩ := many_triangles data rows valid
  obtain ⟨hl,hr,hs⟩ := sign_check
  have hsigned : prod data (rows.flatMap Row.left) = -prod data (rows.flatMap Row.right) := by
    rw [sign_prod data (rows.flatMap Row.left), sign_prod data (rows.flatMap Row.right),
      hl, hr, ← sort_prod, ← sort_prod, hs]
    simp
  apply hu.mul_right_cancel
  rw [zero_mul, two_mul]
  exact neg_eq_iff_add_eq_zero.mp (by rw [← he] at hsigned; exact hsigned.symm)


instance (X : Block) (i : Label) : Decidable (onBlock X i) := by
  unfold onBlock
  infer_instance

def common (X Y : Block) : List Label :=
  (List.finRange 32).filter fun i => decide (onBlock X i ∧ onBlock Y i)
def through (i j : Label) : List Block :=
  (List.finRange 32).filter fun X => decide (onBlock X i ∧ onBlock X j)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem common_card : ∀ X Y, dir X ≠ dir Y → (common X Y).length = 2 := by
  decide +kernel

theorem dual : ∀ X i, onBlock X i ↔ onBlock i X := by decide +kernel

theorem through_card (i j : Label) (h : dir i ≠ dir j) : (through i j).length = 2 := by
  have he : through i j = common i j := by
    unfold through common
    congr 1
    funext X
    simp only [dual X i, dual X j]
  rw [he]
  exact common_card i j h

theorem mem_common {i X Y} : i ∈ common X Y ↔ onBlock X i ∧ onBlock Y i := by
  simp [common, List.mem_finRange]

theorem mem_through {i j X} : X ∈ through i j ↔ onBlock X i ∧ onBlock X j := by
  simp [through, List.mem_finRange]

theorem diff_group {i j X} (hi : onBlock X i) (hj : onBlock X j) (hne : i ≠ j) :
    dir i ≠ dir j := by
  intro h
  unfold dir at h
  unfold onBlock at hi hj
  rw [h] at hi
  apply hne
  exact Fin.ext (by omega)

theorem two_mem {l : List Label} {i j : Label} (hl : l.length = 2)
    (hi : i ∈ l) (hj : j ∈ l) (hne : i ≠ j) : l = [i,j] ∨ l = [j,i] := by
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp_all

theorem incident.through_pair {X Y i j} (h : incident X Y i j) :
    through i j = [X,Y] ∨ through i j = [Y,X] := by
  rcases h with ⟨hne,hd,hi,hj,h'i,h'j⟩
  exact two_mem (through_card _ _ (diff_group hi hj hne))
    (mem_through.mpr ⟨hi,hj⟩) (mem_through.mpr ⟨h'i,h'j⟩) (fun e => hd (congrArg dir e))

theorem incident.exists_pair {X Y} (h : dir X ≠ dir Y) : ∃ i j, incident X Y i j := by
  obtain ⟨i,j,he⟩ := List.length_eq_two.mp (common_card X Y h)
  have nd : (common X Y).Nodup := (List.nodup_finRange 32).filter _
  have hi : i ∈ common X Y := by simp [he]
  have hj : j ∈ common X Y := by simp [he]
  rw [he] at nd
  obtain ⟨h₁,h₂⟩ := mem_common.mp hi
  obtain ⟨h₃,h₄⟩ := mem_common.mp hj
  exact ⟨i,j,by simpa using nd,h,h₁,h₃,h₂,h₄⟩

theorem incident.exists_blocks {i j} (h : dir i ≠ dir j) : ∃ X Y, incident X Y i j := by
  obtain ⟨X,Y,he⟩ := List.length_eq_two.mp (through_card i j h)
  have nd : (through i j).Nodup := (List.nodup_finRange 32).filter _
  have hx : X ∈ through i j := by simp [he]
  have hy : Y ∈ through i j := by simp [he]
  rw [he] at nd
  obtain ⟨h₁,h₂⟩ := mem_through.mp hx
  obtain ⟨h₃,h₄⟩ := mem_through.mp hy
  exact ⟨X,Y,fun e => h (congrArg dir e),
    diff_group ((dual X i).mp h₁) ((dual Y i).mp h₃) (by simpa using nd),h₁,h₂,h₃,h₄⟩

/-- The side S omits the mark at infinity. Stability requires at least two
finite labels in S and at least one outside it. -/
def stable (S : Label → Prop) : Prop :=
  (∃ i j, S i ∧ S j ∧ i ≠ j) ∧ (∃ k, ¬S k)

/-- The fourth region always contains the mark at infinity. -/
def crosses (S : Label → Prop) (X : Block) : Prop :=
  (∃ i, S i ∧ onBlock X i) ∧ (∃ j, ¬S j ∧ onBlock X j) ∧ (∃ l, S l ∧ ¬onBlock X l)

theorem other_groups {S : Label → Prop} (h : stable S) :
    ∃ i j, S i ∧ ¬S j ∧ dir i ≠ dir j := by
  obtain ⟨⟨a,_,ha,_,_⟩,⟨b,hb⟩⟩ := h
  by_cases he : dir a = dir b
  · have ex : ∃ u, dir a ≠ dir u := by
      by_cases h0 : dir a = 0
      · exact ⟨4, by rw [h0]; decide⟩
      · exact ⟨0,h0⟩
    obtain ⟨u,hu⟩ := ex
    by_cases hs : S u
    · exact ⟨u,b,hs,hb, by rw [← he]; exact Ne.symm hu⟩
    · exact ⟨a,u,ha,hs,hu⟩
  · exact ⟨a,b,ha,hb,he⟩

/-- The combinatorial assertion in Corollary 4.3 holds for every split. -/
theorem crossing_block {S : Label → Prop} (h : stable S) : ∃ X, crosses S X := by
  obtain ⟨i,j,hi,hj,hd⟩ := other_groups h
  obtain ⟨X,Y,hne,hXY,hXi,hXj,hYi,hYj⟩ := incident.exists_blocks hd
  have ex : ∃ l, S l ∧ l ≠ i := by
    obtain ⟨u,v,hu,hv,huv⟩ := h.1
    by_cases he : u = i
    · exact ⟨v,hv, by rw [← he]; exact Ne.symm huv⟩
    · exact ⟨u,hu,he⟩
  obtain ⟨l,hl,hli⟩ := ex
  have hlj : l ≠ j := fun e => hj (e ▸ hl)
  by_cases hx : onBlock X l
  · refine ⟨Y,⟨i,hi,hYi⟩,⟨j,hj,hYj⟩,l,hl,?_⟩
    intro hy
    have hm := mem_common.mpr ⟨hx,hy⟩
    rcases two_mem (common_card X Y hXY) (mem_common.mpr ⟨hXi,hYi⟩)
      (mem_common.mpr ⟨hXj,hYj⟩) hne with eq | eq <;> simp [eq, hli, hlj] at hm
  · exact ⟨X,⟨i,hi,hXi⟩,⟨j,hj,hXj⟩,l,hl,hx⟩

theorem third_direction : ∀ X Y, ∃ Z, dir X ≠ dir Z ∧ dir Y ≠ dir Z := by decide +kernel

theorem differ : ∀ X Y, dir X ≠ dir Y → ∃ i, onBlock X i ∧ ¬onBlock Y i := by
  decide +kernel

theorem block_crossing {X Y} (h : dir X ≠ dir Y) : crosses (onBlock X) Y := by
  obtain ⟨i,_,_,_,hx,_,hy,_⟩ := incident.exists_pair h
  obtain ⟨j,hj,hj'⟩ := differ Y X h.symm
  exact ⟨⟨i,hx,hy⟩,⟨j,hj',hj⟩,differ X Y h⟩

section Points
variable {T : Type*} [TopologicalSpace T] [IrreducibleSpace T]

private theorem simultaneous {ι : Type*} [Fintype ι] (P : ι → T → Prop)
    (ho : ∀ i, IsOpen {t | P i t}) (hn : ∀ i, ∃ t, P i t) :
    ∃ t, ∀ i, P i t := by
  have aux (l : List ι) : IsOpen {t | ∀ i ∈ l, P i t} ∧ {t | ∀ i ∈ l, P i t}.Nonempty := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have he : {t | ∀ k ∈ i :: l, P k t} = {t | P i t} ∩ {t | ∀ k ∈ l, P k t} := by
        ext t
        simp
      rw [he]
      exact ⟨(ho i).inter ih.1, nonempty_preirreducible_inter (ho i) ih.1 (hn i) ih.2⟩
  obtain ⟨t,ht⟩ := (aux (Finset.univ : Finset ι).toList).2
  exact ⟨t, fun i => ht i (by simp)⟩

/-- Choose the two evaluations successively on the irreducible special
fiber. The given evaluations include an arbitrary lift and trivialization
at each point. Membership in a zero locus means that the lifted value is
a nonunit, so no lifting of a zero of a section is required. -/
theorem choose_evaluations [IsLocalRing R] (s : Block → M) (ev : T → M →ₗ[R] R)
    (ho : ∀ m : M, IsOpen {t | IsUnit (ev t m)})
    (hz : ∀ X, ∃ t, ¬ IsUnit (ev t (s X)))
    (hd : ∀ X Y, crosses (onBlock X) Y → ∀ t, ¬ IsUnit (ev t (s X)) → IsUnit (ev t (s Y))) :
    ∃ v w : M →ₗ[R] R, ∀ X Y, dir X ≠ dir Y →
      IsUnit (v (s X) * w (s Y) - w (s X) * v (s Y)) := by
  have hn (X : Block) : ∃ t, IsUnit (ev t (s X)) := by
    obtain ⟨Y,hy,_⟩ := third_direction X X
    obtain ⟨t,ht⟩ := hz Y
    exact ⟨t,hd Y X (block_crossing hy.symm) t ht⟩
  obtain ⟨p,hp⟩ := simultaneous (fun X t => IsUnit (ev t (s X))) (fun X => ho _) hn
  let test (k : Pair) (t : T) := dir k.1 ≠ dir k.2 →
    IsUnit (ev p (s k.1) * ev t (s k.2) - ev t (s k.1) * ev p (s k.2))
  have hop (k : Pair) : IsOpen {t | test k t} := by
    by_cases hk : dir k.1 ≠ dir k.2
    · have hi (P : Prop) : (dir k.1 ≠ dir k.2 → P) ↔ P := ⟨fun f => f hk,fun h _ => h⟩
      simpa only [test, hi, map_sub, map_smul, smul_eq_mul, mul_comm (ev p (s k.2))]
        using ho (ev p (s k.1) • s k.2 - ev p (s k.2) • s k.1)
    · simp [test, hk]
  have hnon (k : Pair) : ∃ t, test k t := by
    obtain ⟨t,ht⟩ := hz k.1
    refine ⟨t,fun hk => ?_⟩
    have hprod := (hp k.1).mul (hd _ _ (block_crossing hk) t ht)
    have aux : ∀ a b : R, IsUnit a → ¬ IsUnit b → IsUnit (a-b) := by
      intro a b ha hb
      exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add
        (show IsUnit (a-b+b) by simpa using ha)).resolve_right hb
    exact aux _ _ hprod (fun h => ht (isUnit_of_dvd_unit (dvd_mul_right _ _) h))
  obtain ⟨q,hq⟩ := simultaneous test hop hnon
  exact ⟨ev p,ev q,fun X Y => hq (X,Y)⟩
end Points

theorem characteristic_two [Nontrivial R] (data : Evaluations R M N) : ringChar R = 2 := by
  apply CharP.ringChar_of_prime_eq_zero Nat.prime_two
  simpa using two_eq_zero data

/-- The reduction modulo π^(e+1) used for a hypothetical mixed-characteristic
lift. The valuation hypothesis is given by 2 = π^e times a unit. -/
theorem two_ne_zero_mod [IsDomain R] (π : R) (hπ : π ≠ 0) (hn : ¬ IsUnit π) (e : ℕ)
    (u : Rˣ) (h : (2 : R) = π^e * (u : R)) :
    (2 : R ⧸ Ideal.span ({π^(e+1)} : Set R)) ≠ 0 := by
  intro ht
  have hm : (2 : R) ∈ Ideal.span ({π^(e+1)} : Set R) :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_ofNat]; exact ht)
  rw [Ideal.mem_span_singleton, h, pow_succ] at hm
  obtain ⟨a,ha⟩ := hm
  rw [mul_assoc] at ha
  exact hn (isUnit_of_dvd_unit ⟨a, mul_left_cancel₀ (pow_ne_zero _ hπ) ha⟩ u.isUnit)

section Divisors
variable {D Pic : Type*} [AddCommGroup D] [AddCommGroup Pic]

/-- The pair divisor computed using the stated support hypothesis. The
block and group pullbacks are E and G. Only unequal labels will be used. -/
def pairDiv (E : Block → D) (G : ℕ → D) (i j : Label) :=
  ((through i j).map E).sum + if dir i = dir j then G (dir i) else 0

theorem pair_symm (E : Block → D) (G : ℕ → D) (i j : Label) :
    pairDiv E G i j = pairDiv E G j i := by
  have h : through i j = through j i := by
    unfold through
    congr 1
    funext X
    simp only [and_comm]
  unfold pairDiv
  rw [h]
  by_cases hd : dir i = dir j
  · simp [hd]
  · simp [hd, Ne.symm hd]

theorem pair_sum (E : Block → D) (G : ℕ → D) {X Y i j} (h : incident X Y i j) :
    pairDiv E G i j = E X + E Y := by
  have hd := diff_group h.2.2.1 h.2.2.2.1 h.1
  rcases h.through_pair with he | he <;> simp [pairDiv,hd,he,add_comm]

/-- The geometric facts about Cartier divisors used before multiplying
the sections. D and Pic model the Cartier and Picard groups. Here rat i j
is div(z_i-z_j) in coordinates with z_a=0 and z_b=1. The nonconstant
map has a pair with nonempty divisor on the special fiber. -/
structure Boundary (D Pic : Type*) [AddCommGroup D] [AddCommGroup Pic] where
  E : Block → D
  G : ℕ → D
  rat : Label → Label → D
  cls : D →+ Pic
  deg : Pic →+ ℤ
  a : Label
  b : Label
  distinct : a ≠ b
  normalized : rat a b = 0
  symm : ∀ i j, i ≠ j → rat i j = rat j i
  principal : ∀ i j, i ≠ j → cls (rat i j) = 0
  cross_ratio : ∀ i j l, i ≠ j → i ≠ l →
    rat i j - rat i l = pairDiv E G i j - pairDiv E G i l
  positive : ∃ i j, i ≠ j ∧ 0 < deg (cls (pairDiv E G i j))

variable (d : Boundary D Pic)

def Boundary.ref (d : Boundary D Pic) := pairDiv d.E d.G d.a d.b

theorem chain_ratios (i j : Label) (hne : i ≠ j) :
    d.rat i j + d.ref = pairDiv d.E d.G i j := by
  let f (x y : Label) := d.rat x y - pairDiv d.E d.G x y
  have hs (x y z : Label) (xy : x ≠ y) (xz : x ≠ z) : f x y = f x z := by
    unfold f
    exact sub_eq_sub_iff_sub_eq_sub.mpr (d.cross_ratio x y z xy xz)
  have he : f i j = f d.a d.b := by
    by_cases ha : i = d.a
    · subst i
      exact hs _ _ _ hne d.distinct
    · rw [hs i j d.a hne ha, ← hs d.a i d.b (Ne.symm ha) d.distinct]
      unfold f
      rw [d.symm i d.a ha, pair_symm d.E d.G i d.a]
  unfold f at he
  rw [d.normalized, zero_sub] at he
  have hh := sub_eq_iff_eq_add.mp he
  unfold Boundary.ref
  rw [hh]
  abel

theorem pair_class (i j : Label) (hne : i ≠ j) :
    d.cls (pairDiv d.E d.G i j) = d.cls d.ref := by
  rw [← chain_ratios d i j hne, map_add, d.principal i j hne, zero_add]

/-- Comparing with a third direction produces the common block class
and shows that twice that class is the original line bundle. -/
theorem picard :
    (∀ X, d.cls (d.E X) = d.cls (d.E 0)) ∧
    d.cls (d.E 0) + d.cls (d.E 0) = d.cls d.ref ∧
    ∀ X, 0 < d.deg (d.cls (d.E X)) := by
  have sum (X Y : Block) (h : dir X ≠ dir Y) :
      d.cls (d.E X) + d.cls (d.E Y) = d.cls d.ref := by
    obtain ⟨i,j,hij⟩ := incident.exists_pair h
    rw [← map_add, ← pair_sum d.E d.G hij]
    exact pair_class d _ _ hij.1
  have eq (X : Block) : d.cls (d.E X) = d.cls (d.E 0) := by
    obtain ⟨Z,hX,h0⟩ := third_direction X 0
    exact add_right_cancel ((sum X Z hX).trans (sum 0 Z h0).symm)
  have sq : d.cls (d.E 0) + d.cls (d.E 0) = d.cls d.ref := by
    have he := sum 0 4 (by decide)
    rwa [eq 4] at he
  refine ⟨eq,sq,?_⟩
  intro X
  obtain ⟨i,j,hij,hpos⟩ := d.positive
  rw [pair_class d i j hij, ← sq, map_add] at hpos
  rw [eq X]
  omega

variable {T : Type*} [TopologicalSpace T]

/-- Ordinary facts about sections, used once the Picard class comparison
has been proved. The relation cuts records the Cartier divisor of a
section of ℒ. The section s X cuts out E X in the common class ℳ. The
map times X multiplies by s X. Its injectivity expresses regularity.
Sections of ℒ with identical divisors differ by a global unit.
The evaluations use lifts of special-fiber points and local frames. -/
structure Sections (R M N T : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [TopologicalSpace T] (d : Boundary D Pic) where
  z : Label → N
  s : Block → M
  times : Block → M →ₗ[R] N
  injective : ∀ X, Function.Injective (times X)
  comm : ∀ X Y, times X (s Y) = times Y (s X)
  cuts : N → D → Prop
  difference : ∀ i j, i ≠ j → cuts (z i - z j) (d.rat i j + d.ref)
  product : ∀ X Y, cuts (times X (s Y)) (d.E X + d.E Y)
  quotient : ∀ {u v A}, cuts u A → cuts v A → ∃ c : Rˣ, u = (c : R) • v
  ev : T → M →ₗ[R] R
  open_unit : ∀ m, IsOpen {t | IsUnit (ev t m)}
  zero : ∀ X, 0 < d.deg (d.cls (d.E X)) → ∃ t, ¬ IsUnit (ev t (s X))
  disjoint : ∀ X Y, crosses (onBlock X) Y → ∀ t, ¬ IsUnit (ev t (s X)) → IsUnit (ev t (s Y))

/-- Formula (4.4). The same unit works for either ordering of the blocks. -/
theorem factorization (g : Sections R M N T d) (i j : Label) :
    ∃ u : Rˣ, ∀ X Y, incident X Y i j → g.z i - g.z j = (u : R) • g.times X (g.s Y) := by
  by_cases he : ∃ X Y, incident X Y i j
  · obtain ⟨X,Y,h⟩ := he
    have hd := g.difference i j h.1
    rw [chain_ratios d i j h.1, pair_sum d.E d.G h] at hd
    obtain ⟨u,hu⟩ := g.quotient hd (g.product X Y)
    refine ⟨u,fun Z W hz => ?_⟩
    have hp : g.times X (g.s Y) = g.times Z (g.s W) := by
      rcases h.through_pair with a|a <;> rcases hz.through_pair with b|b <;>
        rw [a] at b <;> simp at b <;> obtain ⟨rfl,rfl⟩ := b
      · rfl
      · exact g.comm _ _
      · exact g.comm _ _
      · rfl
    rw [hu,hp]
  · exact ⟨1, fun X Y h => (he ⟨X,Y,h⟩).elim⟩

/-- Proposition 4.2, conditional on the geometric input explicitly given
in Boundary and Sections. There is no hypothesis about determinant units,
factorization coefficients or the characteristic of R. -/
theorem obstruction [IsLocalRing R] [IrreducibleSpace T]
    (sections : (∀ X, d.cls (d.E X) = d.cls (d.E 0)) →
      d.cls (d.E 0) + d.cls (d.E 0) = d.cls d.ref →
      Nonempty (Sections R M N T d)) : (2 : R) = 0 := by
  obtain ⟨hc,hs,hpos⟩ := picard d
  obtain ⟨g⟩ := sections hc hs
  choose lam hlam using factorization d g
  obtain ⟨v,w,hw⟩ := choose_evaluations g.s g.ev g.open_unit
    (fun X => g.zero X (hpos X)) g.disjoint
  exact two_eq_zero (M := M) (N := N)
    ⟨g.z,g.s,lam,g.times,g.injective,fun {X Y i j} h => hlam i j X Y h,
      v,w,fun {X Y} h => hw X Y h⟩

omit [Module R M] [Module R N] in
/-- A deformation over the indicated Artin quotient cannot supply the
geometric data above. Here the two modules carry the quotient action. -/
theorem no_lift [IsDomain R] [IrreducibleSpace T]
    (π : R) (hπ : π ≠ 0) (hn : ¬ IsUnit π) (e : ℕ) (u : Rˣ)
    (h : (2 : R) = π^e * (u : R))
    [IsLocalRing (R ⧸ Ideal.span ({π^(e+1)} : Set R))]
    [Module (R ⧸ Ideal.span ({π^(e+1)} : Set R)) M]
    [Module (R ⧸ Ideal.span ({π^(e+1)} : Set R)) N]
    (sections : (∀ X, d.cls (d.E X) = d.cls (d.E 0)) →
      d.cls (d.E 0) + d.cls (d.E 0) = d.cls d.ref →
      Nonempty (Sections (R ⧸ Ideal.span ({π^(e+1)} : Set R)) M N T d)) : False :=
  two_ne_zero_mod π hπ hn e u h (obstruction d sections)

/-- A curve on the given ray has nonzero intersection with every block
divisor. It is either contained in a boundary divisor (so disjoint from
incompatible ones), or supplies the geometric data by normalization. -/
theorem no_ray [IsLocalRing R] [IrreducibleSpace T] (hchar : ringChar R ≠ 2)
    (degree : Block → ℤ) (hne : ∀ X, degree X ≠ 0)
    (cases : (∃ S, stable S ∧ ∀ X, crosses S X → degree X = 0) ∨
      (∃ d : Boundary D Pic, (∀ X, d.cls (d.E X) = d.cls (d.E 0)) →
        d.cls (d.E 0) + d.cls (d.E 0) = d.cls d.ref →
        Nonempty (Sections R M N T d))) : False := by
  rcases cases with ⟨S,hS,hdis⟩ | ⟨d,hg⟩
  · obtain ⟨X,hX⟩ := crossing_block hS
    exact hne X (hdis X hX)
  · exact hchar (CharP.ringChar_of_prime_eq_zero Nat.prime_two (by simpa using obstruction d hg))

end Divisors
#print axioms obstruction
#print axioms no_lift
#print axioms no_ray
end FP.Obstruction
