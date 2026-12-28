import FivePruning

/-! The explicit group of 24 permutations preserves the actual block
family. Every pair of directions gives four crossing splits. -/
namespace FP.Five
set_option maxHeartbeats 18000000

def gen (t : Fin 4) : G := [1,2,4,10].getD t.val 0

/-- The low six bits give the image of block 0 under generator 0, etc.
Every indicated image is checked bit by bit below. -/
def image (t : Fin 4) (b : L) : L :=
  let data := 0x964b6c411c701052099e6cf28e27de86065818775c38f493515baf5970c2040a2969baab34c2ca1c67debaf86028b30d9a769b8a3b6cc7071d9256193ce4d25544115d6a29aab0c2cf2040248144cf2b6cbeec70a68aea8e29649e67de8606586da75c5545d63ce4504d22ca34c1441c62480400c2144821bee619aea925554a2938fc3175c7de28bb2d4939e65974508a334c69b2480c2cf21c6040
  Fin.ofNat 52 ((data >>> (6*(52*t.val+b.val))) % 64)

theorem generators : ∀ i, i = 0 ∨ ∃ j : G, j < i ∧ ∃ t, i = mul j (gen t) := by
  decide +kernel

theorem base_action : ∀ t b, ∀ v : V,
    (blockMask b).testBit (act (gen t) v).val = (blockMask (image t b)).testBit v.val := by
  decide +kernel

theorem permutes (g : G) (b : L) : ∃ c, ∀ v : V,
    (blockMask b).testBit (act g v).val = (blockMask c).testBit v.val := by
  rcases generators g with rfl|⟨j,h,t,e⟩
  · exact ⟨b,by intro v; rw [one_action]⟩
  obtain ⟨a,ha⟩ := permutes j b
  refine ⟨image t a,?_⟩
  intro v
  rw [e,product_action,ha,base_action]
termination_by g.val
decreasing_by exact h

theorem maps_block (g : G) (b : L) : ∃ c, pull g (block b) = block c := by
  obtain ⟨c,h⟩ := permutes g b
  refine ⟨c,?_⟩
  ext v
  change (blockMask b).testBit (act g v).val = true ↔ (blockMask c).testBit v.val = true
  rw [h]

theorem nonempty_mask {x y : ℕ} (lt : x < 2^40) (nz : x &&& y ≠ 0) :
    (set x ∩ set y).Nonempty := by
  rw [← and_set,Set.nonempty_iff_ne_empty]
  intro h
  have e : set 0 = ∅ := by ext v; simp [set]
  have a := set_eq (h.trans e.symm)
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_left lt),Nat.zero_mod] at a
  exact nz a

theorem cross {b c : L} (ne : b.val/2 ≠ c.val/2) :
    (block b ∩ block c).Nonempty ∧ (block b ∩ (block c)ᶜ).Nonempty ∧
    ((block b)ᶜ ∩ block c).Nonempty ∧ ((block b)ᶜ ∩ (block c)ᶜ).Nonempty := by
  have h := crossing b c ne
  simp only [crossCheck,Bool.and_eq_true,bne_iff_ne] at h
  have a : blockMask b < 2^40 := Nat.mod_lt _ (by decide)
  have d : reverse (blockMask b) < 2^40 := Nat.xor_lt_two_pow a (by decide)
  unfold block
  rw [← reverse_set,← reverse_set]
  exact ⟨nonempty_mask a h.1.1.1,nonempty_mask a h.1.1.2,
         nonempty_mask d h.1.2,nonempty_mask d h.2⟩

theorem crossing_number :
    (∑ b : L, ∑ c : L, if b.val/2 < c.val/2 then (1:ℕ) else 0) = 1300 := by decide +kernel

end FP.Five
