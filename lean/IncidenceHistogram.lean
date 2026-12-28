import IncidencePop
import IncidenceCoordinates

/-! The six-bit digit counts in the histogram are unambiguous because each
block in order 17 contains only 34 members of E. -/
namespace FP.Uniform.Incidence
open Finset FP.Uniform.Odd Blocks

def inBlock (x : ℕ) := E17.filter fun t => t &&& x == t
def signedRows := rows17.flatMap fun r => [r.1,r.2]
def col (xs : List ℕ) (j k : ℕ) := (xs.filter fun t => pop4 (t &&& j) == k).length

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
theorem thirtyfour : signedRows.all (fun x => (inBlock x).length == 34) := by decide +kernel

theorem pop4_small (x : ℕ) : pop4 x ≤ 4 := by
  have h (y) : nonempty y ≤ 1 := by unfold nonempty; split <;> decide
  unfold pop4
  have h₁ := h x
  have h₂ := h (dropBit x)
  have h₃ := h (dropBit (dropBit x))
  have h₄ := h (dropBit (dropBit (dropBit x)))
  omega

theorem pack (xs : List ℕ) (j : ℕ) :
    histogram xs j = col xs j 0 + 64 * col xs j 1 + 4096 * col xs j 2 +
      262144 * col xs j 3 + 16777216 * col xs j 4 := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    have hh := pop4_small (t &&& j)
    have h : pop4 (t &&& j) = 0 ∨ pop4 (t &&& j) = 1 ∨ pop4 (t &&& j) = 2 ∨
        pop4 (t &&& j) = 3 ∨ pop4 (t &&& j) = 4 := by omega
    unfold histogram col at *
    simp [Nat.shiftLeft_eq] at ih
    rcases h with h|h|h|h|h <;> simp [h,Nat.shiftLeft_eq] <;> omega

theorem good_iff (xs : List ℕ) (j : ℕ) (hx : xs.length = 34) :
    good xs j ↔ col xs j 0 = 2 ∧ col xs j 1 = 10 ∧ col xs j 2 = 12 ∧ col xs j 3 = 10 ∧
      col xs j 4 = 0 := by
  rw [good,beq_iff_eq,pack]
  have h (i) : col xs j i ≤ 34 := by
    rw [← hx]
    exact List.length_filter_le _ _
  have h₁ := h 0
  have h₂ := h 1
  have h₃ := h 2
  have h₄ := h 3
  omega

variable {α : Type} (ι : α ≃ Fin 36)

theorem below (T : Finset α) : code ι T < 2^36 := by
  have hh : code ι T % 2^36 = code ι T := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < 36
    · simp [hi]
    · simp [high ι T (le_of_not_gt hi)]
  exact hh ▸ Nat.mod_lt (code ι T) (show 0 < 2^36 by decide)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "V" => Label F

theorem sign_member {idx : V ≃ Fin 36} (hl : Layout idx rows17 z17 w17 m17) (i : V) :
    code idx (signedBlock i) ∈ signedRows := by
  rw [code_row]
  apply List.mem_flatMap.mpr
  refine ⟨_,hl.rows i.1,?_⟩
  cases i.2 <;> simp [rowBit]

theorem col_hist (hF : ringChar F ≠ 2) (ho : Fintype.card F = 17)
    {idx : V ≃ Fin 36} (ht : Table17 idx) (H J : Finset V) (hj : J.card = 4) (k : ℕ) :
    Odd.histogram H J k = col (inBlock (code idx H)) (code idx J) k := by
  have he : E17.length = (E F).card := by rw [table_sizes.1,(size_EK hF ho.ge).1,ho]
  unfold col inBlock Odd.histogram
  rw [List.filter_filter]
  apply count_filter idx E17 (E F) he ht.e
  intro T
  have hh : (T ∩ J).card ≤ 4 := (card_le_card inter_subset_right).trans_eq hj
  have hc : pop 36 (code idx (T ∩ J)) ≤ 4 := by rwa [population]
  rw [← code_and,pop4_ok _ (below idx _) hc,population]
  simp only [Bool.and_eq_true,code_sub]
  simp only [beq_iff_eq,and_comm]

theorem histogram_test (hF : ringChar F ≠ 2) (ho : Fintype.card F = 17)
    {idx : V ≃ Fin 36} (hl : Layout idx rows17 z17 w17 m17) (i : V) (J : Finset V)
    (hj : J.card = 4) :
    let H := signedBlock i
    (Odd.histogram H J 0 = 2 ∧ Odd.histogram H J 1 = 10 ∧ Odd.histogram H J 2 = 12 ∧
      Odd.histogram H J 3 = 10 ∧ Odd.histogram H J 4 = 0) ↔
      good (inBlock (code idx H)) (code idx J) := by
  have ht : Table17 idx := layout_encoded hF idx hl
  have hh := eq_of_beq (List.all_eq_true.mp thirtyfour _ (sign_member hl i))
  dsimp only
  rw [good_iff _ _ hh]
  simp only [col_hist hF ho ht _ _ hj]

end FP.Uniform.Incidence
