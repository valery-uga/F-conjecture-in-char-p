import FiveWords
import Centers
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

/-! The 40 labels, the weight-preserving group and its indexed orbits. -/
namespace FP.Five
open Centers
set_option maxHeartbeats 5000000

def label (v : V) := (labelsWord >>> (6*v.val)) % 64
def single (v : V) := singlesWord.testBit v.val
def weightAt (v : V) : ℤ := if single v then 2162 else 1081
def act (g : G) (v : V) : V :=
  ⟨((actionsWord >>> (6*(40*g.val+v.val))) % 64) % 40, Nat.mod_lt _ (by decide)⟩
def inv (g : G) : G :=
  ⟨((inversesWord >>> (5*g.val)) % 32) % 24, Nat.mod_lt _ (by decide)⟩
def mul (g h : G) : G :=
  ⟨((productsWord >>> (5*(24*g.val+h.val))) % 32) % 24,Nat.mod_lt _ (by decide)⟩

theorem one_action : ∀ v, act 0 v = v := by decide +kernel
theorem inverse_action : ∀ g v,
    act (inv g) (act g v) = v ∧ act g (act (inv g) v) = v := by decide +kernel
theorem product_action : ∀ g h v, act (mul g h) v = act g (act h v) := by decide +kernel
theorem weighted_action : ∀ g v, weightAt (act g v) = weightAt v := by decide +kernel
theorem distinct : ∀ g h, g ≠ h → ∃ v, act g v ≠ act h v := by decide +kernel

def perm (g : G) : Equiv.Perm V where
  toFun := act g
  invFun := act (inv g)
  left_inv v := (inverse_action g v).1
  right_inv v := (inverse_action g v).2

def set (x : ℕ) : Set V := {v | x.testBit v.val}
def pull (g : G) (X : Set V) : Set V := {v | act g v ∈ X}
def orient (b : Bool) (X : Set V) : Set V := if b then Xᶜ else X
def orbit (i : I) (g : G) : Set V := pull g (set (rep i))
abbrev Index := Option (I × G) × Bool
def sub (j : Index) := orient j.2 (match j.1 with
  | none => ∅
  | some (i,g) => orbit i g)
def rad (j : Index) := match j.1 with
  | none => (0 : ℤ)
  | some (i,_) => radius i
def idx (j : Index) := match j.1 with
  | none => 0
  | some (i,_) => i.val

theorem positive (v : V) : 1081 ≤ weightAt v := by unfold weightAt; split <;> decide

noncomputable def cost : Cost V Index :=
  Cost.ofFamily weightAt sub rad (fun v => le_trans (by decide) (positive v))
    (by
      rintro ⟨_|⟨i,g⟩,b⟩
      · exact le_rfl
      · exact le_trans (by decide) (lower i))
    ⟨(none,false),rfl,rfl⟩
    (by rintro ⟨x,b⟩; refine ⟨(x,!b),?_,rfl⟩; cases b <;> simp [sub,orient])

noncomputable abbrev h := cost.h
noncomputable abbrev wt := weight weightAt
noncomputable abbrev dist := d weightAt

theorem pull_weight (g : G) (X : Set V) : wt (pull g X) = wt X := by
  classical
  have t := Equiv.sum_comp (perm g) (fun v => if v ∈ X then weightAt v else 0)
  change (∑ v, if act g v ∈ X then weightAt (act g v) else 0) = _ at t
  simp only [weighted_action] at t
  exact t

theorem pull_d (g : G) (X Y : Set V) : dist (pull g X) (pull g Y) = dist X Y :=
  pull_weight g (diff X Y)

theorem translate (g p : G) (i : I) : pull g (orbit i p) = orbit i (mul p g) := by
  ext v; simp [orbit,pull,product_action]

theorem pull_orient (g : G) (b : Bool) (X : Set V) :
    pull g (orient b X) = orient b (pull g X) := by cases b <;> rfl

theorem pull_inv (g : G) (X : Set V) : pull (inv g) (pull g X) = X := by
  ext v
  change act g (act (inv g) v) ∈ X ↔ v ∈ X
  rw [(inverse_action g v).2]

theorem invariant (g : G) (X : Set V) : h (pull g X) = h X := by
  have le (p : G) (Y : Set V) : h (pull p Y) ≤ h Y := by
    obtain ⟨j, hj⟩ := cost.attain Y
    obtain ⟨k, he, hr⟩ : ∃ k, sub k = pull p (sub j) ∧ rad k = rad j := by
      rcases j with ⟨_|⟨i,q⟩,b⟩
      · exact ⟨(none,b),by cases b <;> rfl,rfl⟩
      refine ⟨(some (i,mul q p),b),?_,rfl⟩
      change orient b (orbit i (mul q p)) = pull p (orient b (orbit i q))
      rw [pull_orient,translate]
    have s := cost.bound (pull p Y) k
    change h (pull p Y) ≤ rad k + dist (pull p Y) (sub k) at s
    rw [he,hr,pull_d] at s
    exact s.trans_eq hj.symm
  have k := le (inv g) (pull g X)
  rw [pull_inv] at k
  exact le_antisymm (le g X) k

end FP.Five
