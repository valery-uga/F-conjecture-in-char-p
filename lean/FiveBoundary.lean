import FiveRealization

/-! Each block of the actual restriction is a stable split and has
boundary degree one, which is the numerical birationality criterion. -/
namespace FP.Five
open Finset

def support (b : L) := univ.filter fun v => incident b v

theorem support_set (b : L) : (support b : Set V) = block b := by
  ext v
  simp [support,actual_block]

theorem stable : ∀ b, 13 ≤ (support b).card ∧ 13 ≤ ((support b)ᶜ).card := by
  decide +kernel

theorem split_test : ∀ b c,
    (blockMask b % 2^40 = blockMask c % 2^40 → b = c) ∧
    blockMask b % 2^40 ≠ reverse (blockMask c) % 2^40 := by decide +kernel

theorem distinct_splits (b c : L) :
    (block b = block c ∨ block b = (block c)ᶜ) ↔ b = c := by
  constructor
  · rintro (h|h)
    · exact (split_test b c).1 (set_eq h)
    · unfold block at h
      rw [← reverse_set] at h
      exact ((split_test b c).2 (set_eq h)).elim
  · exact fun e => Or.inl (congrArg block e)

theorem small_split (i : Dir) (b : L) :
    ¬ (zeroPair i = block b ∨ zeroPair i = (block b)ᶜ) := by
  have w := pair_weight i
  have a : 14053 < wt (block b) := by rw [block,raw_eq]; exact (light_blocks b).2.1
  have c : 14053 < wt (block b)ᶜ := by
    unfold block
    rw [← reverse_set,raw_eq]
    exact (light_blocks b).2.2
  rintro (e|e) <;> rw [e] at w <;> omega

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (e : Fin 25 ≃ F)

theorem occurs (he : Coordinates e) (p : Blocks.Contact F) (b : L) :
    (records e p = support b ∨ records e p = (support b)ᶜ) ↔
    p = ((contact e b).1,Sum.inl (contact e b).2) := by
  simp only [← Finset.coe_inj,coe_compl,support_set]
  rcases p with ⟨z,s|k⟩
  · change (↑(restricted e (Blocks.signedBlock (z,s))) = block b ∨
          ↑(restricted e (Blocks.signedBlock (z,s))) = (block b)ᶜ) ↔ _
    obtain ⟨a,ha⟩ := (contact e).surjective (z,s)
    rw [← ha,restriction e he,distinct_splits]
    rw [← (contact e).injective.eq_iff,ha]
    simp [Prod.ext_iff]
  · obtain ⟨i,rfl⟩ := (point e).surjective z
    unfold records
    rw [Blocks.recorded,restricted_zero,iff_false_intro (small_split i b)]
    simp

theorem boundary (he : Coordinates e) (b : L) :
    (∑ p : Blocks.Contact F, if records e p = support b ∨ records e p = (support b)ᶜ then
        (1:ℕ) else 0) = 1 := by
  simp_rw [occurs e he]
  simp

end FP.Five

