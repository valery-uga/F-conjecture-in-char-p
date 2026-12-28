import TableCountCalc

/-! Boolean circuits for dense submodularity and symmetry checks.
Each integer stores one bit of the height on all subsets. -/
namespace FP.Table.Sq

/-- At position x, the k-th bit of x. -/
def repeatMask (base : ℕ) : ℕ → ℕ
| 0 => ((1 <<< (2^base)) - 1) <<< (2^base)
| n+1 =>
  let a := repeatMask base n
  a ||| (a <<< (2^(base+1+n)))

def lane (width k : ℕ) := repeatMask k (width-(k+1))
def full (width : ℕ) := (1 <<< (2^width)) - 1

/-- All entries are shifted by an integer code difference. -/
def shifted (p : List ℕ) (k : ℕ) := p.map (fun a => a <<< k)

def add : List ℕ → List ℕ → ℕ → List ℕ
| a :: x, b :: y, c =>
  let z := a ^^^ b
  (z ^^^ c) :: add x y ((a &&& b) ||| (z &&& c))
| _, _, c => [c]

def compare : List ℕ → List ℕ → ℕ → ℕ
| a :: x, b :: y, c => compare x y (Count.gtBit a b c)
| _, _, c => c

def check (p : List ℕ) (w i j : ℕ) : ℕ :=
  let sum1 := add p (shifted p (2^i+2^j)) 0
  let sum2 := add (shifted p (2^i)) (shifted p (2^j)) 0
  compare sum1 sum2 0 &&& lane w i &&& lane w j

def trans (w : ℕ) (x : ℕ) (p : ℕ × ℕ) : ℕ :=
  let a := lane w p.1
  let b := lane w p.2
  let d := 2^p.2 - 2^p.1
  let t := a ^^^ b
  (x &&& (full w ^^^ t)) ||| ((x >>> d) &&& a &&& t) ||| ((x <<< d) &&& b &&& t)

def invert (w : ℕ) (x : ℕ) (k : ℕ) : ℕ :=
  let a := lane w k
  ((x <<< (2^k)) &&& a) ||| ((x >>> (2^k)) &&& (full w ^^^ a))

def wire (w : ℕ) (x : ℕ) (ops : List (ℕ × ℕ)) : ℕ := ops.foldl (trans w) x
def bar (w : ℕ) (x : ℕ) := (List.range w).foldl (invert w) x

end FP.Table.Sq
