import RankError
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Ring
namespace FP.Rank

/-- Coordinates of 1, θ, θ² with θ³ = θ − 1. -/
@[ext]
structure Cubic (R : Type*) where
  x : R
  y : R
  z : R
deriving DecidableEq, Fintype

namespace Cubic
variable {R : Type*} [CommRing R]
instance : Zero (Cubic R) := ⟨⟨0,0,0⟩⟩
instance : One (Cubic R) := ⟨⟨1,0,0⟩⟩
instance : Add (Cubic R) := ⟨fun a b => ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩⟩
instance : Neg (Cubic R) := ⟨fun a => ⟨-a.x,-a.y,-a.z⟩⟩
instance : Mul (Cubic R) := ⟨fun a b => ⟨a.x*b.x-a.y*b.z-a.z*b.y,
    a.x*b.y+a.y*b.x+a.y*b.z+a.z*b.y-a.z*b.z,
    a.x*b.z+a.y*b.y+a.z*b.x+a.z*b.z⟩⟩
@[simp] theorem zero_x  : (0 : Cubic R).x = 0 := rfl
@[simp] theorem zero_y  : (0 : Cubic R).y = 0 := rfl
@[simp] theorem zero_z  : (0 : Cubic R).z = 0 := rfl
@[simp] theorem one_x  : (1 : Cubic R).x = 1 := rfl
@[simp] theorem one_y  : (1 : Cubic R).y = 0 := rfl
@[simp] theorem one_z  : (1 : Cubic R).z = 0 := rfl
@[simp] theorem neg_x (a : Cubic R) : (-a).x = -a.x := rfl
@[simp] theorem neg_y (a : Cubic R) : (-a).y = -a.y := rfl
@[simp] theorem neg_z (a : Cubic R) : (-a).z = -a.z := rfl
@[simp] theorem add_x (a b : Cubic R) : (a+b).x = a.x+b.x := rfl
@[simp] theorem add_y (a b : Cubic R) : (a+b).y = a.y+b.y := rfl
@[simp] theorem add_z (a b : Cubic R) : (a+b).z = a.z+b.z := rfl
@[simp] theorem mul_x (a b : Cubic R) : (a*b).x = a.x*b.x-a.y*b.z-a.z*b.y := rfl
@[simp] theorem mul_y (a b : Cubic R) : (a*b).y = a.x*b.y+a.y*b.x+a.y*b.z+a.z*b.y-a.z*b.z := rfl
@[simp] theorem mul_z (a b : Cubic R) : (a*b).z = a.x*b.z+a.y*b.y+a.z*b.x+a.z*b.z := rfl

instance : CommRing (Cubic R) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := by intros; ext <;> simp <;> ring
  zero_add := by intros; ext <;> simp
  add_zero := by intros; ext <;> simp
  add_comm := by intros; ext <;> simp <;> ring
  mul_assoc := by intros; ext <;> simp <;> ring
  one_mul := by intros; ext <;> simp
  mul_one := by intros; ext <;> simp
  zero_mul := by intros; ext <;> simp
  mul_zero := by intros; ext <;> simp
  left_distrib := by intros; ext <;> simp <;> ring
  right_distrib := by intros; ext <;> simp <;> ring
  neg_add_cancel := by intros; ext <;> simp
  mul_comm := by intros; ext <;> simp <;> ring

abbrev F := Cubic (ZMod 3)
abbrev W := Cubic (ZMod 9)

set_option maxHeartbeats 3000000 in
theorem finite_inverses : ∀ a : F, a ≠ 0 → ∃ b : F, a * b = 1 := by decide +kernel

theorem isField : IsField F where
  exists_pair_ne := ⟨0,1,by decide +kernel⟩
  mul_comm := mul_comm
  mul_inv_cancel := fun {a} ha => finite_inverses a ha

noncomputable instance field : Field F := isField.toField

theorem card : Fintype.card F = 27 := by decide +kernel
theorem char3 : (3 : F) = 0 := by decide +kernel

def reduceScalar : ZMod 9 →+* ZMod 3 := ZMod.castHom (by decide) _

def reduction : W →+* F where
  toFun a := ⟨reduceScalar a.x, reduceScalar a.y, reduceScalar a.z⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' := by intros; ext <;> simp
  map_mul' := by intros; ext <;> simp

def digits (a : F) : W := ⟨a.x.val, a.y.val, a.z.val⟩

theorem theta_relation (S : Type*) [CommRing S] :
    let θ : Cubic S := ⟨0,1,0⟩
    θ^3 - θ + 1 = 0 := by
  dsimp
  rw [pow_succ, pow_two, sub_eq_add_neg]
  ext <;> simp

theorem reduce_digits : ∀ a : F, reduction (digits a) = a := by decide +kernel

def thirds (a : W) : F := ⟨↑(a.x.val / 3), ↑(a.y.val / 3), ↑(a.z.val / 3)⟩

private theorem divide_scalar : ∀ t : ZMod 9, reduceScalar t = 0 →
    t = 3 * (↑((↑(t.val / 3) : ZMod 3).val) : ZMod 9) := by decide +kernel

private theorem annihilator_scalar : ∀ t : ZMod 9, 3 * t = 0 → reduceScalar t = 0 :=
  by decide +kernel

theorem three_times (a : W) : (3 : W) * a = a + a + a := by ring

theorem divisible (a : W) (h : reduction a = 0) : a = 3 * digits (thirds a) := by
  have ex : reduceScalar a.x = 0 := congrArg Cubic.x h
  have ey : reduceScalar a.y = 0 := congrArg Cubic.y h
  have ez : reduceScalar a.z = 0 := congrArg Cubic.z h
  rw [three_times]
  ext
  · simp only [add_x, digits, thirds]
    convert divide_scalar _ ex using 1
    ring
  · simp only [add_y, digits, thirds]
    convert divide_scalar _ ey using 1
    ring
  · simp only [add_z, digits, thirds]
    convert divide_scalar _ ez using 1
    ring

theorem annihilator (a : W) (h : 3 * a = 0) : reduction a = 0 := by
  rw [three_times] at h
  have e (t : ZMod 9) (m : t + t + t = 0) : reduceScalar t = 0 :=
    annihilator_scalar t (by linear_combination m)
  ext
  · exact e _ (congrArg Cubic.x h)
  · exact e _ (congrArg Cubic.y h)
  · exact e _ (congrArg Cubic.z h)

/-- Coefficientwise lifts with digits 0, 1, 2 in the basis of powers of θ. -/
def chosen : Lift F W where
  red := reduction
  lift := digits
  section_eq := reduce_digits
  nine := by decide +kernel
  div := fun a h => ⟨_, divisible a h⟩
  ann := annihilator

/-- The exact numerator from nonlift.py divided coordinatewise by three. -/
noncomputable def errorColumn : Raw F := fun r => thirds (liftedNumerator chosen r)

theorem error_correct : IsError chosen errorColumn := by
  obtain ⟨u, h⟩ := chosen.error_exists char3
  intro r
  apply divisible
  rw [h, map_mul, map_ofNat, char3, zero_mul]

end Cubic
end FP.Rank
