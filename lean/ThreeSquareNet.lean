import ThreeSquareRead
import Three

/-!
A word encodes a single bit in up to 65,536 independent lanes. Routing
uses lane selection and shifts. The generators then relabel the target
masks separately in each lane. They are translations by basis elements,
powers of a nonzero multiplier and powers of Frobenius.
-/
namespace FP.Three.Net

abbrev Wires := List ℕ
def valid := 2^64200 - 1
def get (u : Wires) (i : ℕ) := u[i]?.getD 0
def select (p y x : ℕ) := x ^^^ ((x ^^^ y) &&& p)
abbrev Step := ℕ × ℕ × ℕ
def pass (s : Step) (x : ℕ) :=
  select s.2.2 (x <<< s.1) (select s.2.1 (x >>> s.1) x)
def steps (u : Wires) : List Step :=
  (List.range 78).map fun k =>
    let a := get u k
    if 31 ≤ k ∧ k < 47 then (2^(k-31),0,a)
    else
      let j := if k < 31 then k else k-47
      let d := 2^min j (30-j)
      (d,a,a <<< d)
def route (v : List Step) (x : ℕ) := v.foldl (fun y s => pass s y) x

def generators : List Triple :=
  [(1,1,0),(1,2,0),(1,3,0),(1,6,0),(1,9,0),(1,18,0),
   (3,0,0),(9,0,0),(15,0,0),(20,0,0),(7,0,0),(1,0,1),(1,0,2)]

def relabel (t : Triple) (p : ℕ) (u : Wires) :=
  (List.range 27).map fun i => select p (get u (action t.1 t.2.1 t.2.2 i)) (get u i)
def relabelAll (m : List (Triple × ℕ)) (u : Wires) :=
  m.foldl (fun v x => relabel x.1 x.2 v) u

def clear (j : ℕ) :=
  (List.range 27).map fun i =>
    if j = 27 then valid ^^^ plane i else if i = j then 0 else plane i

def routeOK (j : ℕ) (u : Wires) : Bool :=
  let v := steps u
  (route v valid &&& valid == valid) &&
  (((List.range 27).map (fun k => route v (plane k))) ==
    relabelAll (generators.zip (u.drop 78)) (clear j))

def cols : Wires := priceBits
def add : Wires → Wires → ℕ → Wires
| [], y, c => addOne c y
| x, [], c => addOne c x
| a::x,b::y,c => (a ^^^ b ^^^ c) :: add x y ((a &&& b) ||| ((a ^^^ b) &&& c))

def cmp : Wires → Wires → ℕ → ℕ
| [], [], p => p
| [], b::y, p => cmp [] y (gtBit 0 b p)
| a::x, [], p => cmp x [] (gtBit a 0 p)
| a::x,b::y,p => cmp x y (gtBit a b p)
termination_by x y _ => x.length + y.length
decreasing_by all_goals simp <;> omega

def counts27 := ((List.range 27).map plane).foldr addOne []
def sigmaWord (shift j : ℕ) : ℕ → ℕ
| 0 => 0
| n+1 => (if (sigma (n-shift)).toNat.testBit j then maskFor n counts27 else 0) |||
    sigmaWord shift j n
def margins (shift : ℕ) := (List.range 6).map (fun j => sigmaWord shift j 28)

def reverseHints : Wires := routeHints 27
def opposite := cols.map (route (steps reverseHints))
def imbalance := add opposite (cols.map (fun x => valid ^^^ x)) 0
def mixedCheck (j : ℕ) (u : Wires) : Bool :=
  routeOK j u &&
  (cmp imbalance (add (imbalance.map (route (steps u))) (margins 1) 0) 0 &&& plane j == 0)

end FP.Three.Net
