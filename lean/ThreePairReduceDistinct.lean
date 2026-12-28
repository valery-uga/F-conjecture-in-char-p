import ThreePairReducePacked

/-! Check the strict lexicographic order of an entire batch at once.
Thus the tested ordered pairs are all distinct, even if the hints came
from a faulty enumeration program. -/
namespace FP.Three.PairCheck
open Descent Net

def adjacent (u : Wires) := u.map (fun a => a >>> 1)
def orderedRows (u : Wires) (n : ℕ) :=
  cmp (adjacent u) u 0 &&& (2^(n-1)-1) == 2^(n-1)-1

theorem adjacent_eq (u : Wires) (i : ℕ) :
    bitsAt i (adjacent u) = bitsAt (i+1) u := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [read_bit,read_bit,Net.get,Net.get,adjacent,List.getElem?_map]
  cases u[k]? <;> simp [Nat.testBit_shiftRight,Nat.add_comm]

theorem increasing {u : Wires} {n : ℕ} (h : orderedRows u n) :
    StrictMono (fun i : Fin n => bitsAt i.val u) := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have e := congrArg (fun v : ℕ => v.testBit i.val) (beq_iff_eq.mp h)
    have z : i.val < n+1-1 := i.isLt
    rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true z,Bool.and_true,
      cmp_eq,adjacent_eq] at e
    exact e.resolve_right (fun t => Bool.false_ne_true ((Nat.zero_testBit _).symm.trans t.2))

theorem bits_eq_of_pic {x : Wires} (hx : x.length = 27) {i j : ℕ}
    (e : picture x i = picture x j) : bitsAt i x = bitsAt j x := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [read_bit,read_bit]
  by_cases h : k < 27
  · let v : V := ⟨k,by omega⟩
    have u : v ∈ picture x i ↔ v ∈ picture x j := by rw [e]
    simp only [picture,Finset.mem_filter,Finset.mem_univ,true_and,v,h] at u
    exact Bool.eq_iff_iff.mpr u
  · simp [Net.get,List.getElem?_eq_none (show x.length ≤ k by omega)]

theorem bits_append (v u : Wires) (i : ℕ) :
    bitsAt i (v ++ u) = bitsAt i v + 2^v.length * bitsAt i u := by
  induction v with
  | nil => simp [bitsAt]
  | cons a v ih =>
    rw [List.cons_append,bitsAt,bitsAt,ih,List.length_cons,pow_succ]
    ring

theorem distinct {x y : Wires} (hx : x.length = 27) (hy : y.length = 27)
    {n : ℕ} (h : orderedRows (y ++ x) n) :
    Function.Injective (fun i : Fin n => (picture x i.val,picture y i.val)) := by
  intro i j e
  have ex := bits_eq_of_pic hx (congrArg Prod.fst e)
  have ey := bits_eq_of_pic hy (congrArg Prod.snd e)
  apply (increasing h).injective
  simp only [bits_append,ex,ey]

end FP.Three.PairCheck

