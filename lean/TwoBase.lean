import TwoShuffle
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.OrderOfElement
namespace FP.Two
open Centers Seven.Packed
open scoped Classical
abbrev I := Fin 13
abbrev Table := I → Family
variable (T : Table)
abbrev Point := (i : I) × Fin (T i).n
abbrev Idx := (Option (Point T)) × Bool
def orient (b : Bool) (X : Set V) : Set V := if b then Xᶜ else X
def sub (i : Idx T) := orient i.2 (match i.1 with
  | none => ∅
  | some ⟨k,j⟩ => col (T k).x j)
def rad (i : Idx T) : ℤ := match i.1 with
  | none => 0
  | some ⟨k,_⟩ => (T k).r
def idx (i : Idx T) : ℕ := match i.1 with
  | none => 0
  | some ⟨k,_⟩ => k.val
noncomputable def cost : Cost V (Idx T) :=
  Cost.ofFamily (fun _ => 1) (sub T) (rad T) (by simp)
    (by rintro ⟨_|⟨i,j⟩,b⟩ <;> simp [rad])
    ⟨(none,false),rfl,rfl⟩ (by
      rintro ⟨u,b⟩
      refine ⟨(u,!b),?_,rfl⟩
      cases b <;> simp [sub,orient])
noncomputable abbrev h := (cost T).h

theorem pull_weight (p : Equiv.Perm V) (A : Set V) :
    weight (fun _ => 1) (pull p A) = weight (fun _ => 1) A := by
  unfold weight
  exact Equiv.sum_comp p (fun a => if a ∈ A then (1:ℤ) else 0)

theorem pull_d (p : Equiv.Perm V) (A B : Set V) :
    d (fun _ => 1) (pull p A) (pull p B) = d (fun _ => 1) A B :=
  pull_weight p (diff A B)

def Stable (p : Equiv.Perm V) := ∀ i j, j < (T i).n →
  ∃ l < (T i).n, pull p (col (T i).x j) = col (T i).x l

theorem stable_a (p q : Equiv.Perm V) (ht : ∀ i, (T i).ok p q) : Stable T p := by
  intro i j hj
  obtain ⟨l,hl,_,e⟩ := closed (ht i).2.1 hj
  exact ⟨l,hl,e⟩

theorem stable_b (p q : Equiv.Perm V) (ht : ∀ i, (T i).ok p q) : Stable T q := by
  intro i j hj
  obtain ⟨l,hl,_,e⟩ := closed (ht i).2.2.1 hj
  exact ⟨l,hl,e⟩

theorem invariant (p : Equiv.Perm V) (hp : Stable T p) (X : Set V) :
    h T (pull p X) = h T X := by
  have move (i : Idx T) : ∃ j, sub T j = pull p (sub T i) ∧ rad T j = rad T i := by
    rcases i with ⟨_|⟨k,l⟩,b⟩
    · exact ⟨(none,b),by cases b <;> rfl,rfl⟩
    · obtain ⟨z,hz,e⟩ := hp k l l.isLt
      refine ⟨(some ⟨k,⟨z,hz⟩⟩,b),?_,rfl⟩
      change orient b (col (T k).x z) = _
      rw [← e]
      cases b <;> rfl
  have le (A : Set V) : h T (pull p A) ≤ h T A := by
    obtain ⟨i,hi⟩ := (cost T).attain A
    obtain ⟨j,e,g⟩ := move i
    have u := (cost T).bound (pull p A) j
    change h T (pull p A) ≤ rad T j + d (fun _ => 1) (pull p A) (sub T j) at u
    rw [e,g,pull_d] at u
    exact u.trans_eq hi.symm
  have dec (n : ℕ) : h T (pull (p^n) (pull p X)) ≤ h T (pull p X) := by
    induction n with
    | zero => rw [pow_zero]; exact le_rfl
    | succ n ih =>
      rw [pow_succ]
      exact (le (pull (p^n) (pull p X))).trans ih
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos p).ne'
  have eq : p * p^n = 1 := by rw [← pow_succ', ← Nat.succ_eq_add_one, ← hn, pow_orderOf_eq_one]
  apply le_antisymm (le _)
  have e : pull (p^n) (pull p X) = X := by
    change pull (p * p^n) X = X
    rw [eq]
    rfl
  have h' := dec n
  rw [e] at h'
  exact h'


def Both (X Y : Set V) (r : ℤ) :=
    h T (X ∩ Y) + h T (X ∪ Y) ≤ r ∧ h T (X \ Y) + h T (Y \ X) ≤ r
def RowTests (i j : I) (X Y : Set V) :=
  Both T X Y ((T i).r + (T j).r) ∧
  ∀ k : I, j ≤ k → ∀ l < (T k).n, ∀ b : Bool,
    flags (h T) X Y ≤ (T i).r + (T j).r + (T k).r +
       d (fun _ => 1) (diff X Y) (orient b (col (T k).x l))

theorem reduceStep {i j : I} (p : Equiv.Perm V) (hp : Stable T p) (Y : Set V)
    (hY : ∀ a < (T i).n, RowTests T i j (col (T i).x a) (pull p Y)) :
    ∀ a < (T i).n, RowTests T i j (col (T i).x a) Y := by
  intro a ha
  obtain ⟨b,hb,e⟩ := hp i a ha
  have t := hY b hb
  rw [← e] at t
  generalize col (T i).x a = X at *
  have f (S : Set V) := invariant T p hp S
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [← f,← f (X ∪ Y)]
    exact t.1.1
  · rw [← f,← f (Y \ X)]
    exact t.1.2
  · intro k hj l hl z
    obtain ⟨r,hr,g⟩ := hp k l hl
    have u := t.2 k hj r hr z
    rw [← g] at u
    unfold flags
    rw [← f,← f (X \ Y),← f (Y \ X),← f (X ∪ Y),← pull_d p]
    cases z <;> exact u

theorem both_orient {X Y : Set V} {r : ℤ} (u : Both T X Y r) (a b : Bool) :
    h T (orient a X ∩ orient b Y) + h T (orient a X ∪ orient b Y) ≤ r ∧
    flags (h T) (orient a X) (orient b Y) = flags (h T) X Y := by
  have s (x : Set V) : h T xᶜ = h T x := (cost T).symm x
  have flip (x y : Set V) : flags (h T) xᶜ y = flags (h T) x y := by
    have a : xᶜ ∩ y = y \ x := by ext; simp; tauto
    have b : xᶜ \ y = (x ∪ y)ᶜ := by ext; simp
    have c : y \ xᶜ = x ∩ y := by ext; simp; tauto
    have d : xᶜ ∪ y = (x \ y)ᶜ := by ext; simp; tauto
    unfold flags
    rw [a,b,c,d,s,s]
    omega
  have swap (x y : Set V) : flags (h T) x y = flags (h T) y x := by
    unfold flags
    rw [Set.inter_comm x,Set.union_comm x]
    omega
  constructor
  · cases a <;> cases b <;> simp only [orient, Bool.false_eq_true, if_false, if_true]
    · exact u.1
    · have a : X ∩ Yᶜ = X \ Y := rfl
      have b : X ∪ Yᶜ = (Y \ X)ᶜ := by ext; simp; tauto
      rw [a,b,s]
      exact u.2
    · have a : Xᶜ ∩ Y = Y \ X := by ext; simp; tauto
      have b : Xᶜ ∪ Y = (X \ Y)ᶜ := by ext; simp; tauto
      rw [a,b,s,add_comm]
      exact u.2
    · rw [← Set.compl_union,← Set.compl_inter,s,s,add_comm]
      exact u.1
  · cases a <;> cases b <;> simp only [orient, Bool.false_eq_true, if_false, if_true,flip]
    all_goals rw [swap,flip,swap]

theorem third_orient (X Y Z : Set V) (a b e : Bool) :
    d (fun _ => 1) (diff (orient a X) (orient b Y)) (orient e Z) =
    d (fun _ => 1) (diff X Y) (orient (a ^^ b ^^ e) Z) := by
  unfold d
  congr 1
  ext v
  cases a <;> cases b <;> cases e <;> simp [diff,orient] <;> tauto

theorem conclusion (p q : Equiv.Perm V) (valid : ∀ i, (T i).ok p q)
    (cert : ∀ i j, i ≤ j → ∀ a < (T i).n, RowTests T i j (col (T i).x a) (col (T j).x 0)) :
    (cost T).PairTest ∧ (cost T).TripleTest (idx T) := by
  have all (i j : I) (hij : i ≤ j) (a : Fin (T i).n) (b : Fin (T j).n) :
      RowTests T i j (col (T i).x a) (col (T j).x b) :=
    Family.reduce (valid j) (fun Y => ∀ z < (T i).n, RowTests T i j (col (T i).x z) Y)
      (cert i j hij) (reduceStep T p (stable_a T p q valid))
      (reduceStep T q (stable_b T p q valid)) b b.isLt a a.isLt
  have trivial (b : Bool) : ¬Proper ((cost T).S (none,b)) := by
    change ¬ Proper (orient b ∅)
    cases b <;> simp [Proper,orient]
  constructor
  · apply (cost T).pair_of_proper
    rintro ⟨_|⟨i,a⟩,u⟩ ⟨_|⟨j,b⟩,v⟩ hi hj
    · exact (trivial u hi).elim
    · exact (trivial u hi).elim
    · exact (trivial v hj).elim
    rcases le_total i j with e|e
    · exact (both_orient T (all i j e a b).1 u v).1
    · rw [Set.inter_comm,Set.union_comm,add_comm ((cost T).r _)]
      exact (both_orient T (all j i e b a).1 v u).1
  · intro x y z hx hy hz xy yz
    rcases x with ⟨_|⟨i,a⟩,u⟩
    · exact (trivial u hx).elim
    rcases y with ⟨_|⟨j,b⟩,v⟩
    · exact (trivial v hy).elim
    rcases z with ⟨_|⟨k,c⟩,w⟩
    · exact (trivial w hz).elim
    have t := all i j xy a b
    let X := col (T i).x a
    let Y := col (T j).x b
    let Z := col (T k).x c
    change flags (h T) (orient u X) (orient v Y) ≤ (T i).r + (T j).r + (T k).r +
      d (fun _ => 1) (diff (orient u X) (orient v Y)) (orient w Z)
    rw [(both_orient T t.1 u v).2, third_orient]
    exact t.2 k yz c c.isLt _
end FP.Two
