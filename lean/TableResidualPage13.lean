import TableSquares13
import TableRepLookup
import TableSquaresCode

/-! Fetch a height from a 2^24-bit page. -/
namespace FP.Table.Residual.Page13
open FP.Table.Count FP.Table.Prime FP.Table.Squares13 RepHeight Uniform
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

def slice (page : ℕ) (ps : List ℕ) :=
  ps.map (fun x => (x >>> (page*16777216)) % (2^16777216))

theorem slice_read (page k : ℕ) (hk : k < 16777216) (ps : List ℕ) :
    readBits k (slice page ps) = readBits (page*16777216+k) ps := by
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    rw [show slice page (x::xs) = ((x >>> (page*16777216)) % (2^16777216))::slice page xs from rfl,
      readBits,readBits,ih,Nat.testBit_mod_two_pow,decide_eq_true hk,Bool.true_and,Nat.testBit_shiftRight]

def pageAt (i : ℕ) := match i with
  | 0 => (slice 0 planes).map (splitWord 32768 9)
  | j+1 => (slice (j+1) planes).map (splitWord 32768 9)

theorem pageAt_eq (i : ℕ) : pageAt i = (slice i planes).map (splitWord 32768 9) := by
  cases i <;> rfl

def fast (m : ℕ) : ℤ := values (m%16777216) (pageAt (m/16777216))

theorem fast_read (X : Mask (Blocks.Label (ZMod 13))) :
    fast ((bits 13).code X) = Sq.readHeight planes X := by
  rw [fast,pageAt_eq,values_eq,slice_read _ _ (Nat.mod_lt _ (by decide)),Nat.div_add_mod']
  rfl
end FP.Table.Residual.Page13
