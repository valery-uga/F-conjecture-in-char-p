import FiveGeometry
namespace FP.Five
open Centers Finset
set_option maxHeartbeats 8000000
abbrev Early := Fin 24
def embed (i : Early) : I := ⟨i.val,by have := i.isLt; omega⟩
def earlyMask (i : Early) (g : G) :=
  (orbitWord >>> (40*(i.val*24+g.val))) % 2^40

def flip (b : Bool) (x : ℕ) := if b then reverse x else x

theorem image_test : ∀ i g v, (earlyMask i g).testBit (Fin.val (n:=40) v) =
    (rep (embed i)).testBit (act g v).val := by decide +kernel

theorem early (i : Early) (g : G) (b : Bool) :
    set (flip b (earlyMask i g)) = orient b (orbit (embed i) g) := by
  have e : set (earlyMask i g) = orbit (embed i) g := by
    ext v
    change (earlyMask i g).testBit v.val = true ↔ (rep (embed i)).testBit (act g v).val = true
    rw [image_test]
  cases b <;> simp [flip,orient,reverse_set,e]

def pick (b : L) := (witnessWord >>> (11*b.val)) % 2048
def wi (b : L) : Early := ⟨pick b / 24 % 24,Nat.mod_lt _ (by decide)⟩
def wg (b : L) : G := ⟨pick b % 24,Nat.mod_lt _ (by decide)⟩
def wb (b : L) := decide (576 ≤ pick b)

theorem price_witness : ∀ b,
    flip (wb b) (earlyMask (wi b) (wg b)) = blockMask b ∧
    radius (embed (wi b)) = target b := by decide +kernel

theorem price_minimal : ∀ b i,
    radius (embed i) < target b → ∀ g u,
    flip u (earlyMask i g) % 2^40 ≠ blockMask b % 2^40 := by decide +kernel

theorem set_eq {x y : ℕ} (e : set x = set y) : x % 2^40 = y % 2^40 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases a : i < 40
  · have r : x.testBit i = true ↔ y.testBit i = true := Set.ext_iff.mp e ⟨i,a⟩
    simp only [Bool.eq_iff_iff.mpr r]
  · simp [a]

theorem dist_nonneg (X Y : Set V) : 0 ≤ dist X Y := by
  unfold dist d weight
  apply sum_nonneg
  intro i _
  split
  · exact le_trans (by decide) (positive i)
  · exact le_rfl

theorem dist_strict {X Y : Set V} (e : X ≠ Y) : 1081 ≤ dist X Y := by
  classical
  have ne : (diff X Y).Nonempty := by
    by_contra h
    apply e
    ext i
    have n : i ∉ diff X Y := fun hx => h ⟨i,hx⟩
    simp only [diff,Set.mem_union,Set.mem_sdiff] at n
    tauto
  obtain ⟨i,hi⟩ := ne
  let f := fun j => if j ∈ diff X Y then weightAt j else (0:ℤ)
  have nn (j) (_ : j ∈ (univ : Finset V)) : 0 ≤ f j := by
    unfold f
    split
    · exact le_trans (by decide) (positive _)
    · exact le_rfl
  have h : weightAt i = f i := (if_pos hi).symm
  exact (positive i).trans (h.le.trans (single_le_sum nn (mem_univ i)))

theorem dist_empty (X : Set V) (b : Bool) :
    dist X (orient b ∅) = wt (orient b X) := by
  have t : diff X (orient b ∅) = orient b X := by
    cases b <;> ext i <;> simp [diff,orient]
  exact congrArg wt t

theorem small_value (X : Set V) (a : wt X ≤ 14029) (b : wt X ≤ wt Xᶜ) :
    h X = wt X := by
  apply le_antisymm (cost.cap X)
  change wt X ≤ h X
  obtain ⟨⟨_|⟨i,g⟩,e⟩,ht⟩ := cost.attain X
  · change h X = 0 + dist X (orient e ∅) at ht
    rw [ht,dist_empty,zero_add]
    cases e
    · exact le_rfl
    · exact b
  · change h X = radius i + dist X (orient e (orbit i g)) at ht
    have := dist_nonneg X (orient e (orbit i g))
    have := lower i
    omega

theorem wt_compl (X : Set V) : wt X + wt Xᶜ = 56212 := by
  classical
  rw [← total]
  unfold wt weight
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases s : i ∈ X <;> simp [s]

theorem singleton (i : V) : h {i} = weightAt i := by
  have e : wt {i} = weightAt i := by simp [wt,weight]
  have t : weightAt i ≤ 2162 := by unfold weightAt; split <;> decide
  have := wt_compl {i}
  exact (small_value _ (by omega) (by omega)).trans e

theorem pair (z : Fin 26) : h (zeroPair z) = 2162 := by
  have e := pair_weight z
  have := wt_compl (zeroPair z)
  exact (small_value _ (by omega) (by omega)).trans e

theorem block_value (b : L) : h (block b) = target b := by
  apply le_antisymm
  · have a := cost.bound (block b) (some (embed (wi b),wg b),wb b)
    change h (block b) ≤ radius (embed (wi b)) +
      dist (block b) (orient (wb b) (orbit (embed (wi b)) (wg b))) at a
    rw [← early,(price_witness b).1,(price_witness b).2] at a
    change h (block b) ≤ target b + d weightAt (block b) (block b) at a
    rwa [d_refl,add_zero] at a
  obtain ⟨small,w1,w2⟩ := light_blocks b
  obtain ⟨⟨_|⟨i,g⟩,e⟩,ht⟩ := cost.attain (block b)
  · change h (block b) = 0 + dist (block b) (orient e ∅) at ht
    rw [ht,dist_empty,zero_add]
    cases e
    · exact le_trans small (le_trans w1.le (raw_eq _).ge)
    · change target b ≤ wt (set (blockMask b))ᶜ
      rw [← reverse_set,raw_eq]
      exact le_trans small w2.le
  · change h (block b) = radius i + dist (block b) (orient e (orbit i g)) at ht
    have := dist_nonneg (block b) (orient e (orbit i g))
    by_cases a : radius i < target b
    · have r := lower i
      have f : i.val < 24 := by
        by_contra! p
        have := later i p
        omega
      have t : block b ≠ orient e (orbit i g) := by
        intro y
        let j : Early := ⟨i.val,f⟩
        apply price_minimal b j a g e
        apply set_eq
        rw [early]
        exact y.symm
      have := dist_strict t
      omega
    · omega

theorem degree :
    (∑ b : L, h (block b)) +
    12 * (∑ z : Fin 26, if 2*z.val ∉ deleted ∧ 2*z.val+1 ∉ deleted then h (zeroPair z) else 0) -
    (∑ v : V, h {v} * if single v then 13 else 25) = -96 := by
  have a : (∑ z : Fin 26, if 2*z.val ∉ deleted ∧ 2*z.val+1 ∉ deleted then (2162:ℤ) else 0)
      = 30268 := by decide +kernel
  simp only [block_value,pair,singleton,a,counts.1,counts.2.1]
  decide

end FP.Five
