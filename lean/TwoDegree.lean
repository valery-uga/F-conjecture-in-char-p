import TwoSound
import TwoAll
import Obstruction
import Small
/-! Characteristic two. The lane numbers below order the 32 collision
blocks by their actual (t,z) indices. The identities check this reindexing
and the group incidence from the field formulas. -/
namespace FP.Two
open Centers Seven.Packed
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

theorem finite_checks : (cost D).PairTest ∧ (cost D).TripleTest (idx D) := by
  refine conclusion D P Q valid ?_
  intro i j hij
  obtain ⟨c,hc⟩ := certificates i j hij
  exact check_sound (fun t => (radii t).2) hc

theorem sides : (cost D).Sides :=
  (cost D).weighted finite_checks.1 (idx D) finite_checks.2

def number : Fin 32 → Fin 32 :=
  ![0,10,21,31,20,30,1,11,12,6,25,19,24,18,13,7,3,9,22,28,23,29,2,8,15,5,26,16,27,17,14,4]

def groupRow : Row := fun v => if v.val = 32 then 0 else 1 <<< (10 * (v.val / 4))

def finiteBlock (i : Fin 32) (v : V) :=
  v.val < 32 ∧ Obstruction.onBlock i (Fin.ofNat 32 v.val)

def group (i : Fin 8) := {v : V | v.val / 4 = i.val}
def block (i : Fin 32) := {v : V | finiteBlock i v}

theorem numbered : ∀ (i : Fin 32) (v : V),
    read (R0.x v) (number i).val = true ↔
    (v.val < 32 ∧ Obstruction.onBlock i (Fin.ofNat 32 v.val)) := by decide +kernel

theorem grouped : ∀ (i : Fin 8) (v : V),
    read (groupRow v) i.val = true ↔ v.val / 4 = i.val := by decide +kernel

theorem numbered_eq (i : Fin 32) : block i = col R0.x (number i).val := by
  ext v
  exact (numbered i v).symm

theorem block_size (i : Fin 32) : weight (fun _ => 1) (block i) = 8 := by
  have hh : allBits 32 R0.x = fill 32 8 := by decide +kernel
  rw [numbered_eq,← bits 32 _ (number i).isLt,hh,digit_fill (number i).isLt (by decide)]
  rfl

theorem group_size (i : Fin 8) : weight (fun _ => 1) (group i) = 4 := by
  have hg : group i = col groupRow i.val := Set.ext fun v => (grouped i v).symm
  have hh : allBits 8 groupRow = fill 8 4 := by decide +kernel
  rw [hg,← bits 8 _ i.isLt,hh,digit_fill i.isLt (by decide)]
  rfl

open scoped Classical
theorem lower (X : Set V) (a : ℤ) (ha : a ≤ 6)
    (u : a ≤ weight (fun _ => 1) X) (v : weight (fun _ => 1) X ≤ 33-a) :
    a ≤ h D X := by
  obtain ⟨⟨_|⟨i,k⟩,b⟩,he⟩ := (cost D).attain X
  · have h0 : d (fun _ => 1) X ∅ = weight (fun _ => 1) X := by simp [d,diff]
    have h1 := overall X ∅
    change h D X = 0 + d (fun _ => 1) X (orient b ∅) at he
    cases b <;> simp only [orient,Bool.false_eq_true,if_true,if_false] at he <;> omega
  · change h D X = (↑(D i).r : ℤ) + d (fun _ => 1) X (orient b (col (D i).x k)) at he
    have hd : 0 ≤ d (fun _ => 1) X (orient b (col (D i).x k)) := by
      unfold d weight
      exact Finset.sum_nonneg (by intro t _;split <;> norm_num)
    have := (radii i).1
    omega

theorem block_height (i : Fin 32) : h D (block i) = 6 := by
  apply le_antisymm _ (lower _ _ (by decide) (by rw [block_size]; decide) (by rw [block_size]; decide))
  have h0 := (cost D).bound (block i) (some ⟨0,number i⟩, false)
  change h D (block i) ≤ 6 + d (fun _ => 1) (block i) (col R0.x (number i).val) at h0
  rw [← numbered_eq,d_refl,add_zero] at h0
  exact h0

theorem group_height (i : Fin 8) : h D (group i) = 4 :=
  le_antisymm (((cost D).cap _).trans_eq (group_size i))
    (lower _ _ (by decide) (group_size i).ge (by rw [group_size]; decide))

theorem single_height (i : V) : h D {i} = 1 := by
  have h1 : weight (fun _ => 1) ({i} : Set V) = 1 := by simp [weight]
  exact le_antisymm (((cost D).cap _).trans_eq h1)
    (lower _ _ (by decide) h1.ge (by rw [h1]; decide))

theorem degree :
    (∑ i, h D (block i)) + 2*(∑ i, h D (group i)) -
      8*((∑ i, h D {i})-h D {32}) - 2*h D {32} = -2 := by
  norm_num [block_height,group_height,single_height,Finset.sum_const,V]

theorem characteristic_two {X : Numerical.Space} (data : Small.CenterPairing X (cost D))
    (pairing : X.degree data.D data.curve = ((∑ i, h D (block i)) + 2*(∑ i, h D (group i)) -
      8*((∑ i, h D {i})-h D {32}) - 2*h D {32} : ℤ)) : X.AtDegree (-2) := by
  exact ⟨data.D,data.curve,Small.on_centers data sides,by rw [pairing,degree]; norm_num⟩

end FP.Two
