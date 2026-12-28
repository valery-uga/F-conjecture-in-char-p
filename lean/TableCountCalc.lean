import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Range
/-! Arithmetic circuits for the two orbit counts. Each bit-plane holds
one label of all candidate representatives. All evaluations are reduced
in the kernel. -/
namespace FP.Table.Count
structure Data where
  n : ℕ
  rows : ℕ
  num : ℕ
  planes : List ℕ
  tally : List ℕ
  sizes : List ℕ
  moves : ℕ
  aux : ℕ
  base : ℕ
  affine : ℕ
  whereAff : ℕ

def take (w x i : ℕ) := (x >>> (w*i)) % 2^w
def atPos := take 5

def comp (x y : ℕ) : ℕ → ℕ
| 0 => 0
| k+1 => comp x y k + (atPos y (atPos x k) <<< (5*k))

def gtBit (a b c : ℕ) := (a ^^^ b) &&& a ||| (c ^^^ ((a ^^^ b) &&& c))

def gt (x y : ℕ → ℕ) : ℕ → ℕ
| 0 => 0
| k+1 => gtBit (x k) (y k) (gt x y k)

def addOne (p : ℕ) : List ℕ → List ℕ
| [] => if p = 0 then [] else [p]
| a :: u => if p = 0 then a :: u else (a ^^^ p) :: addOne (a &&& p) u

def readBits (i : ℕ) : List ℕ → ℕ
| [] => 0
| a :: u => (if a.testBit i then 1 else 0) + 2*readBits i u

namespace Data
variable (d : Data)
def row := take 140 d.moves
def gen := take 140 d.base
def plane (i : ℕ) := d.planes[i]?.getD 0
def full := 2^d.rows - 1
def edge (i j : ℕ) := take 16 (take 112 d.aux i) j
def depth (i : ℕ) := d.edge i 6
def chkEdge (i j : ℕ) : Bool :=
  decide (d.edge i j < d.num) && comp (d.row i) (d.gen j) d.n == d.row (d.edge i j)
def chkParent (i : ℕ) : Bool :=
  let k := d.edge i 4
  let j := d.edge i 5
  decide (k < d.num) && decide (j < 4) && decide (d.depth k < d.depth i) && d.edge k j == i

def grp (i : ℕ) : Bool :=
  (decide (i = 0) || (decide (d.row i < d.row (i-1)) && d.chkParent i)) &&
    (List.range 4).all (d.chkEdge i)

def image (i k : ℕ) := d.plane (atPos (d.row i) k)
def negImage (i k : ℕ) := d.full ^^^ d.image i k
def least (i : ℕ) : Bool :=
  gt d.plane (d.image i) d.n == 0 && gt d.plane (d.negImage i) d.n == 0

def strict : Bool :=
  (gt (fun k => d.plane k >>> 1) d.plane d.n &&& (2^(d.rows-1)-1)) == 2^(d.rows-1)-1

def diff (i : ℕ) (neg : Bool) : ℕ → ℕ
| 0 => 0
| k+1 => ((d.plane k ^^^ (if neg then d.negImage i k else d.image i k)) ||| diff i neg k)
def fixed (i : ℕ) (neg : Bool) := d.full ^^^ d.diff i neg d.n
def update (i : ℕ) (a : List ℕ) := addOne (d.fixed i false) (addOne (d.fixed i true) a)
def counts (U : List ℕ) (a : List ℕ) := U.foldr d.update a

def passes (i : ℕ) : Bool := d.grp i && d.least i
def affCheck (i : ℕ) : Bool :=
  decide (take 16 d.whereAff i < d.num) &&
  take 140 d.affine i == d.row (take 16 d.whereAff i)
end Data
end FP.Table.Count

namespace FP.Table.Count.Data
def confirm (d : Data) (i n : ℕ) (a b : List ℕ) :=
  (List.range' i n).all d.passes = true ∧ d.counts (List.range' i n) a = b
instance (d : Data) (i n : ℕ) (a b : List ℕ) : Decidable (d.confirm i n a b) := by
  unfold confirm; infer_instance

theorem merge {d : Data} {i m n : ℕ} {a b c : List ℕ} (h : d.confirm i m b c)
    (k : d.confirm (i+m) n a b) : d.confirm i (m+n) a c := by
  unfold confirm
  rw [←List.range'_append_1, List.all_append, h.1,k.1]
  refine ⟨rfl,?_⟩
  rw [counts,List.foldr_append]
  exact (congrArg (d.counts (List.range' i m)) k.2).trans h.2
end FP.Table.Count.Data
