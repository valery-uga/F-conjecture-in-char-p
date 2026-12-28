import TwoDegree
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Ring

/-! The degree-two sections over F₈ in §4.1. The finite code agrees with
the one used for the brackets and for the 32 blocks in the intersection sum. -/
namespace FP.Two
open Obstruction
set_option maxHeartbeats 15000000
set_option maxRecDepth 4096

structure K where
  code : Fin 8
deriving DecidableEq, Fintype

instance : Zero K := ⟨⟨0⟩⟩
instance : One K := ⟨⟨1⟩⟩
instance : Neg K := ⟨id⟩
instance : Add K := ⟨fun x y => ⟨Fin.ofNat 8 (x.code.val ^^^ y.code.val)⟩⟩
instance : Mul K := ⟨fun x y => ⟨Fin.ofNat 8 (mul8 x.code.val y.code.val)⟩⟩
instance : Inv K := ⟨fun x => (x*x*x)*(x*x*x)⟩
instance : Field K := Field.ofMinimalAxioms K
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨0,1,by decide⟩

def u : K := ⟨2⟩
def a (i : Fin 32) : K := ⟨Fin.ofNat 8 (i.val/4)⟩
def c (i : Fin 32) : K := ⟨Fin.ofNat 8 (2*(i.val%4))⟩
def L (x : K) := x^2+x
def value (i : Fin 32) (t : K) := L (a i*t)+c i

theorem field_data : Fintype.card K = 8 ∧ (2:K) = 0 ∧ u^3 = u+1 ∧ u ≠ 1 ∧ u ≠ 0 :=
  by decide +kernel

theorem image_L : ∀ z : K, (∃ x, L x = z) ↔ z.code.val % 2 = 0 := by decide +kernel

theorem member : ∀ i j : Fin 32, onBlock i j ↔ value j (a i) = c i := by decide +kernel
theorem same_group : ∀ i j : Fin 32, i.val / 4 = j.val / 4 ↔ a i = a j := by decide +kernel

theorem infinity : ∀ i j : Fin 32, i ≠ j →
    (a i = a j ∧ c i ≠ c j) ∨ (a i ≠ a j ∧ (a i)^2 ≠ (a j)^2) := by decide +kernel

theorem distinct_roots : ∀ i j : Fin 32, a i ≠ a j →
    ∃ r s : K, r ≠ s ∧ (a i)^2 - (a j)^2 ≠ 0 ∧
    -((a i)^2 - (a j)^2)*(r+s) = a i - a j ∧
    ((a i)^2 - (a j)^2)*r*s = c i - c j := by decide +kernel

end FP.Two
