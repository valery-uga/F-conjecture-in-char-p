import compiled.FivePopFast
/-! Pure Lean executable for checking the characteristic-five pair tests.
The extra string supplies arbitrary candidate indices. The implication
from this program's output to the pair tests applies to every string. -/
namespace FP.Five.Compiled

def locate (a : Array Nat) (x l r : Nat) : Nat → Nat
  | 0 => l
  | n+1 =>
    if l ≥ r then r else
    let k := (l+r)/2
    if a.getD k 0 < x then locate a x (k+1) r n else locate a x l k n

structure Hints where
  keys : Array Nat
  ids : Array Nat
  starts : Array Nat

@[inline] def read6 (a : ByteArray) (k : Nat) := ((a[k]?.getD 32).toNat - 32)

def hints (s : String) : Hints := Id.run do
  let a := s.toUTF8
  let n := a.size / 12
  let mut xs := Array.emptyWithCapacity n
  let mut ys := Array.emptyWithCapacity n
  for i in [0:n] do
    let k := 12*i
    let x := read6 a k + (read6 a (k+1) <<< 6) + (read6 a (k+2) <<< 12) +
      (read6 a (k+3) <<< 18) + (read6 a (k+4) <<< 24) + (read6 a (k+5) <<< 30) +
      (read6 a (k+6) <<< 36)
    let y := read6 a (k+7) + (read6 a (k+8) <<< 6) + (read6 a (k+9) <<< 12) +
      (read6 a (k+10) <<< 18) + (read6 a (k+11) <<< 24)
    xs := xs.push x
    ys := ys.push y
  let starts := Array.ofFn fun p : Fin 1048577 => locate xs (p.val <<< 19) 0 n 32
  return ⟨xs,ys,starts⟩

structure Input where
  cells : Array Nat
  buckets : Array (Array Nat)
  keys : Array (Array Nat)
  low : Array Nat
  p0 : Array (Array Nat)
  p1 : Array (Array Nat)
  p2 : Array (Array Nat)
  p3 : Array (Array Nat)
  p4 : Array (Array Nat)
  key : Nat → Nat

abbrev Witness := Option (Fin 480070 × Fin 24) × Bool

def guess (book : Hints) (x : Nat) : Witness :=
  let b := decide (x ≥ 549755813888)
  let w := if b then x ^^^ 1099511627775 else x
  let p := w >>> 19
  let l := book.starts.getD p 0
  let r := book.starts.getD (p+1) 0
  let y := book.ids.getD (locate book.keys w l r 32) 0
  let u := y % 16777216
  (some (Fin.ofNat 480070 (u/24),Fin.ofNat 24 u),b ^^ decide (y ≥ 16777216))

@[inline] def charge (t : Input) (i : Nat) := (t.cells.getD i 0) >>> 40
@[inline] def repr40 (t : Input) (i : Nat) := (t.cells.getD i 0) % 1099511627776
@[inline] def turn (b : Bool) (x : Nat) := if b then x ^^^ 1099511627775 else x

@[inline] def slice (p : Array (Array Nat)) (g : Fin 24) (x : Nat) :=
  (p.getD g.val #[]).getD (x%256) 0

def applyPerm (t : Input) (x : Nat) (g : Fin 24) :=
  slice t.p0 g x ||| slice t.p1 g (x >>> 8) ||| slice t.p2 g (x >>> 16) |||
    slice t.p3 g (x >>> 24) ||| slice t.p4 g (x >>> 32)

def ask (t : Input) (x : Nat) (k : Witness) : Nat :=
  let base := match k.1 with
    | none => 0
    | some (i,_) => charge t i.val
  let y := match k.1 with
    | none => 0
    | some (i,g) => applyPerm t (repr40 t i.val) g
  base + 1081 * (pop (UInt64.ofNat (x ^^^ turn k.2 y))).toNat

def best (t : Input) (book : Hints) (x : Nat) :=
  min (min (ask t x (none,false)) (ask t x (none,true))) (ask t x (guess book x))

def accept (t : Input) (book : Hints) (i x a : Nat) (b : Bool)
    (r : Nat) (d : UInt64) :=
  let j := r >>> 40
  if j < i then true else
  let s := a + charge t j
  if 56212 ≤ s + 1081*d.toNat then true else
  let y := turn b (r % 1099511627776)
  if (x &&& y) = x ∨ (x &&& y) = y then true else
  decide (best t book (x &&& y) + best t book (x ||| y) ≤ s)

@[inline] def distance (query : UInt64) (r : Nat) :=
  pop (query ^^^ (UInt64.ofNat r &&& 1099511627775))

@[inline] def scan (t : Input) (book : Hints) (i x a : Nat) (b : Bool)
    (query limit : UInt64) (r : Nat) : Bool :=
  let d := distance query r
  if limit < d then true else accept t book i x a b r d

def visit (t : Input) (book : Hints) (i x a p : Nat) (b : Bool) : Bool :=
  let q := turn b x
  let k := t.key q
  let lim := (56211 - a - t.low.getD p 0) / 1081
  let query := UInt64.ofNat q
  let bound := UInt64.ofNat lim
  (t.keys.getD (lim/2) #[]).all fun f =>
    (t.buckets.getD (p*4096+(k ^^^ f)) #[]).all (scan t book i x a b query bound)

def row (t : Input) (book : Hints) (i : Nat) : Bool :=
  let a := charge t i
  let x := repr40 t i
  (List.range 14).all fun p =>
    if p < ((a-1)/1081)-12 ∨ a + t.low.getD p 0 + 2162 ≥ 56212 then true else
    visit t book i x a p false && visit t book i x a p true

def run (t : Input) (s : String) (n : Nat) : Bool :=
  let book := hints s
  (Array.range n).all (row t book)

end FP.Five.Compiled
