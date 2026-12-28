/-!
Pure code for a full enumeration, compiled by the Lean toolchain.
A value of 0 means no entry. Every populated position stores height + 1.
All masks, indices and heights are unbounded natural numbers.
-/
namespace FP.Three.Fast

abbrev Data := Array Nat
structure Row where
  x : Nat
  h : Nat
  live : Bool

structure Grid where
  a : Data
  b : Data
  c : Data

@[inline] def value (v : Data) (x : Nat) := v[x]?.getD 0

def spread (f : Data) (shift x : Nat) : Nat → Nat
| 0 => 0
| n+1 => spread f shift x n |||
    (if x.testBit n then (1 <<< value f (shift+n)) else 0)

def planeMap (f : Data) (shift : Nat) : Data :=
  Array.ofFn (fun i : Fin 512 => spread f shift i.val 9)

def makeGrid (f : Data) : Grid := ⟨planeMap f 0, planeMap f 9, planeMap f 18⟩

@[inline] def image (t : Grid) (x : Nat) :=
  value t.a (x % 512) ||| value t.b ((x >>> 9)%512) ||| value t.c ((x >>> 18)%512)

def addRow (gs : Array Grid) (v : Data) (r : Row) :=
  gs.foldl (fun acc t => acc.setIfInBounds (image t r.x) (r.h+1)) v

def build (gs : Array Grid) (rows : Array Row) :=
  rows.foldl (addRow gs) (Array.replicate 134217728 0)

@[inline] def accepted (v : Data) (x y total : Nat) : Bool :=
  let s := x &&& y
  let a := value v s
  let b := value v (x ^^^ s)
  let c := value v (y ^^^ s)
  let d := value v (x ||| y)
  let z := value v (x ^^^ y)
  a != 0 && b != 0 && c != 0 && d != 0 && z != 0 &&
    decide (a+b+c+d ≤ total + z + 140)

def first (r : Row) : Bool := r.live && decide (3*r.h < 10172953340)

def rowCheck (v : Data) (gs : Array Grid) (left : Array Row) (r : Row) : Bool :=
  let ys := gs.map (fun t => image t r.x)
  left.all fun l =>
    if l.h ≤ r.h ∧ l.h + 2*r.h < 10172953340 then
      ys.all (fun y => accepted v l.x y (l.h + r.h))
    else true

def full (raw : Array Data) (rows : Array Row) : Bool :=
  let gs := raw.map makeGrid
  let v := build gs rows
  let left := rows.filter first
  (rows.filter Row.live).all (rowCheck v gs left)

end FP.Three.Fast
