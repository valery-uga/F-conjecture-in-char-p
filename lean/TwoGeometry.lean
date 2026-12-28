import Blocks
import TwoField

namespace FP.Two
set_option maxHeartbeats 4500000
open Obstruction

/-- The two selected ratios give an invertible linear fractional function. -/
theorem automorphism :
    u*u*1-u*1 ≠ 0 ∧
    ∀ t : K, L (u*t)*(t+1) = L t*(u*u*t+u) := by
  constructor
  · decide +kernel
  · intro t
    unfold L
    ring

variable {E : Type} [Field E] (ι : K →+* E)

def finiteSection (i : Fin 32) (t : E) := (ι (a i)*t)^2 + ι (a i)*t + ι (c i)
def infinitySection (i : Fin 32) (v : E) := ι (a i)^2 + ι (a i)*v + ι (c i)*v^2

theorem cross_ratio :
    ι u*ι u*1-ι u*1 ≠ 0 ∧ ∀ t : E,
      (finiteSection ι 8 t - finiteSection ι 0 t)*(t+1) =
      (finiteSection ι 4 t - finiteSection ι 0 t)*(ι u*ι u*t+ι u) := by
  constructor
  · simpa only [map_mul,map_sub,map_one] using (map_ne_zero_iff ι ι.injective).mpr automorphism.1
  · intro t
    have ea : a 8 = u ∧ a 4 = 1 ∧ a 0 = 0 := by decide +kernel
    have ec : c 8 = 0 ∧ c 4 = 0 ∧ c 0 = 0 := by decide +kernel
    simp only [finiteSection,ea.1,ea.2.1,ea.2.2,ec.1,ec.2.1,ec.2.2,map_zero,map_one]
    ring

theorem roots {i j : Fin 32} (h : a i ≠ a j) :
    ∃ r s : K, ι r ≠ ι s ∧ ι ((a i)^2-(a j)^2) ≠ 0 ∧
      ∀ t : E, finiteSection ι i t - finiteSection ι j t =
        ι ((a i)^2-(a j)^2)*(t-ι r)*(t-ι s) := by
  obtain ⟨r,s,rs,hn,h1,h2⟩ := distinct_roots i j h
  refine ⟨r,s,ι.injective.ne rs,(map_ne_zero_iff ι ι.injective).mpr hn,?_⟩
  intro t
  rw [show finiteSection ι i t - finiteSection ι j t =
    ι ((a i)^2-(a j)^2)*t^2 + ι (a i-a j)*t + ι (c i-c j) by
      simp only [finiteSection,map_sub,map_pow]; ring, ← h1,← h2]
  simp only [map_mul,map_neg,map_add]
  ring

theorem same_slope {i j : Fin 32} (h : i ≠ j) (e : a i = a j) :
    ι (c i-c j) ≠ 0 ∧
    (∀ t, finiteSection ι i t - finiteSection ι j t = ι (c i-c j)) ∧
    (∀ v, infinitySection ι i v - infinitySection ι j v = ι (c i-c j)*v^2) := by
  have ne : c i ≠ c j := ((infinity i j h).resolve_right (fun t => t.1 e)).2
  refine ⟨(map_ne_zero_iff ι ι.injective).mpr (sub_ne_zero.mpr ne),?_,?_⟩
  all_goals intro t; simp only [finiteSection,infinitySection,e,map_sub]; ring

theorem different_slope {i j : Fin 32} (h : a i ≠ a j) :
    infinitySection ι i 0 ≠ infinitySection ι j 0 := by
  have ne := ((infinity i j (fun he => h (congrArg a he))).resolve_left (fun t => h t.1)).2
  simpa [infinitySection] using ι.injective.ne ne

theorem recorded_block (i j : Fin 32) :
    j.castSucc ∈ block i ↔ finiteSection ι j (ι (a i)) = ι (c i) := by
  change (j.val < 32 ∧ onBlock i (Fin.ofNat 32 j.val)) ↔ _
  rw [and_iff_right j.isLt, show Fin.ofNat 32 j.val = j by
    apply Fin.ext; exact Nat.mod_eq_of_lt j.isLt,member, ← ι.injective.eq_iff]
  simp only [value,L,map_add,map_pow,map_mul,finiteSection]

theorem recorded_group (i j : Fin 32) :
    j.castSucc ∈ group (Fin.ofNat 8 (i.val/4)) ↔ a i = a j := by
  change j.val/4 = i.val/4 % 8 ↔ _
  rw [Nat.mod_eq_of_lt (by omega), ← same_group,eq_comm]

end FP.Two
