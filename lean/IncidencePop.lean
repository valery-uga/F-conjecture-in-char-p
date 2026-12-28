import Incidence
namespace FP.Uniform.Incidence

theorem pop_step (n x : ℕ) :
    pop (n+1) x = pop n (x/2) + (x.testBit 0).toNat := by
  unfold pop
  rw [List.range_succ_eq_map]
  cases hx : x.testBit 0 <;>
    simp [hx,List.filter_map,Function.comp_def,Nat.testBit_succ]

theorem drop_low (x : ℕ) : (dropBit x).testBit 0 = false := by
  rw [dropBit,Nat.testBit_and,Nat.testBit_zero,Nat.testBit_zero]
  by_cases h : x % 2 = 1
  · simp [h]; omega
  · simp [h]

theorem drop_half (x : ℕ) : dropBit x / 2 = (x/2) &&& ((x-1)/2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [dropBit,Nat.testBit_div_two,Nat.testBit_and,Nat.testBit_and,
    Nat.testBit_div_two,Nat.testBit_div_two]

theorem drop_count (n x : ℕ) (hx : x < 2^n) :
    pop n x = nonempty x + pop n (dropBit x) := by
  induction n generalizing x with
  | zero =>
    have hz : x = 0 := by simpa using hx
    subst x
    rfl
  | succ n ih =>
    by_cases h : x = 0
    · rw [h,show nonempty 0 = 0 by rfl,zero_add]
      rfl
    rw [pop_step,pop_step,drop_low,drop_half,show nonempty x = 1 by simp [nonempty,h]]
    by_cases he : x%2 = 1
    · rw [show (x-1)/2 = x/2 by omega,Nat.and_self,Nat.testBit_zero]
      simp [he,add_comm]
    · have hh : nonempty (x/2) = 1 := if_neg (by omega)
      rw [show (x-1)/2 = x/2-1 by omega,Nat.testBit_zero]
      rw [pow_succ] at hx
      have hv := ih (x/2) (by omega)
      rw [hh,dropBit] at hv
      simp [he,hv]

theorem pop4_ok (x : ℕ) (hx : x < 2^36) (hc : pop 36 x ≤ 4) : pop4 x = pop 36 x := by
  let a := dropBit x
  let b := dropBit a
  let c := dropBit b
  have ha : a < 2^36 := lt_of_le_of_lt Nat.and_le_left hx
  have hb : b < 2^36 := lt_of_le_of_lt Nat.and_le_left ha
  have hh : c < 2^36 := lt_of_le_of_lt Nat.and_le_left hb
  have hx' := drop_count _ _ hx
  have ha' := drop_count _ _ ha
  have hb' := drop_count _ _ hb
  have hc' := drop_count _ _ hh
  have hz : pop 36 0 = 0 := by decide +kernel
  have aux : ∀ t, nonempty t = 1 ∨ (nonempty t = 0 ∧ pop 36 t = 0) := by
    intro t
    by_cases h : t = 0
    · rw [h]; exact Or.inr ⟨rfl,hz⟩
    · exact Or.inl (if_neg h)
  have h1 := aux x
  have h2 := aux a
  have h3 := aux b
  have h4 := aux c
  change nonempty x + nonempty a + nonempty b + nonempty c = _
  change _ = _ + pop 36 a at hx'
  change _ = _ + pop 36 b at ha'
  change _ = _ + pop 36 c at hb'
  omega

end FP.Uniform.Incidence
