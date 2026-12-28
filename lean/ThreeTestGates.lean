import ThreeTestMasks
/-! The two bits certified per label and row are the finite deletion test
and its counterpart read on the complementary mask. -/
namespace FP.Three.Net
open Descent

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

def result (j : ℕ) := (gateValue false j,gateValue true j)

def gate0 : ℕ × ℕ := candidateGate 0
theorem gate0_eq : gate0 = result 0 := by decide +kernel
def gate1 : ℕ × ℕ := candidateGate 1
theorem gate1_eq : gate1 = result 1 := by decide +kernel
def gate2 : ℕ × ℕ := candidateGate 2
theorem gate2_eq : gate2 = result 2 := by decide +kernel
def gate3 : ℕ × ℕ := candidateGate 3
theorem gate3_eq : gate3 = result 3 := by decide +kernel
def gate4 : ℕ × ℕ := candidateGate 4
theorem gate4_eq : gate4 = result 4 := by decide +kernel
def gate5 : ℕ × ℕ := candidateGate 5
theorem gate5_eq : gate5 = result 5 := by decide +kernel
def gate6 : ℕ × ℕ := candidateGate 6
theorem gate6_eq : gate6 = result 6 := by decide +kernel
def gate7 : ℕ × ℕ := candidateGate 7
theorem gate7_eq : gate7 = result 7 := by decide +kernel
def gate8 : ℕ × ℕ := candidateGate 8
theorem gate8_eq : gate8 = result 8 := by decide +kernel
def gate9 : ℕ × ℕ := candidateGate 9
theorem gate9_eq : gate9 = result 9 := by decide +kernel
def gate10 : ℕ × ℕ := candidateGate 10
theorem gate10_eq : gate10 = result 10 := by decide +kernel
def gate11 : ℕ × ℕ := candidateGate 11
theorem gate11_eq : gate11 = result 11 := by decide +kernel
def gate12 : ℕ × ℕ := candidateGate 12
theorem gate12_eq : gate12 = result 12 := by decide +kernel
def gate13 : ℕ × ℕ := candidateGate 13
theorem gate13_eq : gate13 = result 13 := by decide +kernel
def gate14 : ℕ × ℕ := candidateGate 14
theorem gate14_eq : gate14 = result 14 := by decide +kernel
def gate15 : ℕ × ℕ := candidateGate 15
theorem gate15_eq : gate15 = result 15 := by decide +kernel
def gate16 : ℕ × ℕ := candidateGate 16
theorem gate16_eq : gate16 = result 16 := by decide +kernel
def gate17 : ℕ × ℕ := candidateGate 17
theorem gate17_eq : gate17 = result 17 := by decide +kernel
def gate18 : ℕ × ℕ := candidateGate 18
theorem gate18_eq : gate18 = result 18 := by decide +kernel
def gate19 : ℕ × ℕ := candidateGate 19
theorem gate19_eq : gate19 = result 19 := by decide +kernel
def gate20 : ℕ × ℕ := candidateGate 20
theorem gate20_eq : gate20 = result 20 := by decide +kernel
def gate21 : ℕ × ℕ := candidateGate 21
theorem gate21_eq : gate21 = result 21 := by decide +kernel
def gate22 : ℕ × ℕ := candidateGate 22
theorem gate22_eq : gate22 = result 22 := by decide +kernel
def gate23 : ℕ × ℕ := candidateGate 23
theorem gate23_eq : gate23 = result 23 := by decide +kernel
def gate24 : ℕ × ℕ := candidateGate 24
theorem gate24_eq : gate24 = result 24 := by decide +kernel
def gate25 : ℕ × ℕ := candidateGate 25
theorem gate25_eq : gate25 = result 25 := by decide +kernel
def gate26 : ℕ × ℕ := candidateGate 26
theorem gate26_eq : gate26 = result 26 := by decide +kernel

def cachedGate : ℕ → ℕ × ℕ
| 0 => gate0
| 1 => gate1
| 2 => gate2
| 3 => gate3
| 4 => gate4
| 5 => gate5
| 6 => gate6
| 7 => gate7
| 8 => gate8
| 9 => gate9
| 10 => gate10
| 11 => gate11
| 12 => gate12
| 13 => gate13
| 14 => gate14
| 15 => gate15
| 16 => gate16
| 17 => gate17
| 18 => gate18
| 19 => gate19
| 20 => gate20
| 21 => gate21
| 22 => gate22
| 23 => gate23
| 24 => gate24
| 25 => gate25
| 26 => gate26
| _ => (0,0)

theorem cachedGate_eq (j : ℕ) (hj : j < 27) : cachedGate j = result j := by
  interval_cases j
  · exact gate0_eq
  · exact gate1_eq
  · exact gate2_eq
  · exact gate3_eq
  · exact gate4_eq
  · exact gate5_eq
  · exact gate6_eq
  · exact gate7_eq
  · exact gate8_eq
  · exact gate9_eq
  · exact gate10_eq
  · exact gate11_eq
  · exact gate12_eq
  · exact gate13_eq
  · exact gate14_eq
  · exact gate15_eq
  · exact gate16_eq
  · exact gate17_eq
  · exact gate18_eq
  · exact gate19_eq
  · exact gate20_eq
  · exact gate21_eq
  · exact gate22_eq
  · exact gate23_eq
  · exact gate24_eq
  · exact gate25_eq
  · exact gate26_eq

def gate (b : Bool) (j : ℕ) :=
  if b then (cachedGate j).2 else (cachedGate j).1

def passed (b : Bool) : ℕ → ℕ
| 0 => valid
| n+1 => passed b n &&& gate b n

def positive (b : Bool) (X : S) : Prop := ∀ x : V, x.val < 27 →
  oriented b X < oriented b (X.erase x) + 373572660

theorem all_passed (b : Bool) (r : I) : (passed b 27).testBit r.val ↔ positive b (rep r) := by
  have aux (n : ℕ) (hn : n ≤ 27) : (passed b n).testBit r.val ↔
      ∀ x : V, x.val < n → oriented b (rep r) < oriented b ((rep r).erase x) + 373572660 := by
    induction n with
    | zero =>
      rw [passed, valid, Nat.testBit_two_pow_sub_one, decide_eq_true r.isLt]
      simp
    | succ n ih =>
      have gateN : gate b n = gateValue b n := by
        rw [gate, cachedGate_eq n hn]
        cases b <;> rfl
      let y : V := ⟨n,by omega⟩
      rw [passed, Nat.testBit_and, Bool.and_eq_true, ih (by omega), gateN,
        gateValue_eq b r y hn]
      constructor
      · rintro ⟨a,c⟩ x hx
        by_cases h : x.val < n
        · exact a x h
        · have e : x = y := Fin.ext (show x.val = n by omega)
          exact e.symm ▸ c
      · intro h
        exact ⟨fun x e => h x (by omega),h y (Nat.lt_succ_self n)⟩
  exact aux 27 le_rfl

def activeBits :=
  (valid ^^^ 1) &&& passed false 27 &&& route (steps reverseHints) (passed true 27) &&&
  marginGate cols opposite 86476120

open Lean Elab Term in
elab "candidateActive" : term => return mkRawNatLit activeBits

end FP.Three.Net
