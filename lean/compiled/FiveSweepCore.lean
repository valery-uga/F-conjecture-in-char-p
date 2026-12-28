/-! The hot loops, with the mathematical data passed as an argument.
The application to the original input is definitionally the sweep. -/
namespace FP.Five.Sweep.Core

abbrev G := Fin 24
abbrev Band := Fin 14
structure Input where
  cells : Array Nat
  p0 : Array (Array Nat)
  p1 : Array (Array Nat)
  p2 : Array (Array Nat)
  p3 : Array (Array Nat)
  p4 : Array (Array Nat)
  w0 : Array Int
  w1 : Array Int
  w2 : Array Int
  keys : Array (Array Nat)
  known : List (Nat × Nat × Int)

def reverse (x : Nat) := x ^^^ (2^40 - 1)
def flip (b : Bool) (x : Nat) := if b then reverse x else x

def key (x : Nat) :=
  ((2^7-1) &&& x) ||| (((2^1-1) &&& (x >>> 19)) <<< 7) ||| (((2^1-1) &&& (x >>> 28)) <<< 8) |||
  (((2^2-1) &&& (x >>> 31)) <<< 9) ||| (((2^1-1) &&& (x >>> 39)) <<< 11)

def lo (b : Band) : Int :=
  [14029,15086,16167,17200,18281,19314,20371,21428,22533,23590,24659,25656,
    26713,27746].getD b.val 0

@[inline] def centre (ctx : Input) (k : Nat) := ctx.cells.getD k 0
@[inline] def mask40 (k : Nat) := k % 1099511627776
@[inline] def base (ctx : Input) (k : Nat) := mask40 (centre ctx k)
@[inline] def rad (ctx : Input) (k : Nat) := centre ctx k >>> 40

@[inline] def byte (p : Array (Array Nat)) (g : G) (x : Nat) :=
  (p.getD g.val #[]).getD (x%256) 0

@[inline] def image (ctx : Input) (x : Nat) (g : G) :=
  byte ctx.p0 g x ||| byte ctx.p1 g (x >>> 8) ||| byte ctx.p2 g (x >>> 16) |||
    byte ctx.p3 g (x >>> 24) ||| byte ctx.p4 g (x >>> 32)

@[inline] def low (ctx : Input) (x : Nat) := ctx.w0.getD (x%16384) 0
@[inline] def mid (ctx : Input) (x : Nat) := ctx.w1.getD ((x >>> 14)%8192) 0
@[inline] def top (ctx : Input) (x : Nat) := ctx.w2.getD ((x >>> 27)%8192) 0
@[inline] def price (ctx : Input) (x : Nat) := low ctx x + mid ctx x + top ctx x
@[inline] def near (ctx : Input) (x : Nat) := min (price ctx x) (56212-price ctx x)

def group (ctx : Input) (k : Nat) := ((rad ctx k - 1)/1081)-12

def indices := List.finRange 24
def labels := List.range 480070
def bands := List.finRange 14

def packCell (k m : Nat) := (k <<< 40) ||| m
abbrev Buckets := Array (Array Nat)
@[inline] def pos (b x : Nat) := b*4096+key x
@[inline] def addCell (ctx : Input) (a : Buckets) (k m : Nat) :=
  a.modify (pos (group ctx k) m) (fun xs => xs.push (packCell k m))
@[inline] def addRow (ctx : Input) (a : Buckets) (k : Nat) :=
  let x := base ctx k
  indices.foldl (fun t g => addCell ctx t k (image ctx x g)) a

def buckets (ctx : Input) := labels.foldl (addRow ctx) (Array.replicate (14*4096) #[])

@[inline] def found (ctx : Input) (x y : Nat) (t : Int) :=
  ctx.known.any (fun r => r.1 == x && r.2.1 == y && decide (r.2.2 ≤ t))

@[inline] def candidate (ctx : Input) (x y j : Nat) (a b d : Int) (s : Bool) (target : Nat)
    (budget : Int) (row : Nat) :=
  let k := row >>> 40
  let z := mask40 row
  let f := target ^^^ z
  let v := low ctx f
  if budget < v then true else
  let e := v + mid ctx f
  if budget < e then true else
  let u := e + top ctx f
  if budget < u then true else
  if k < j || k < 43 then true else
  let c := (rad ctx k : Int)
  let value := a+b+c+u
  if 56212 ≤ value ∨ d ≤ c+u then true else
  if near ctx (x ^^^ flip s z) ≤ b+u ∨ near ctx (y ^^^ flip s z) ≤ a+u then true else
  found ctx x y value

@[inline] def scan (ctx : Input) (vct : Buckets) (x y j : Nat) (a b d : Int) (s : Bool) (p : Band) :=
  if p.val < group ctx j then true else
  let t := 56211 - (a+b+lo p)
  if t < 0 then true else
  let target := flip s (x ^^^ y)
  let km := key target
  let ws := ctx.keys.getD (t.toNat/1081) #[]
  ws.all fun m => (vct.getD (p.val*4096 + (km ^^^ m)) #[]).all
    (candidate ctx x y j a b d s target t)

@[inline] def query (ctx : Input) (vct : Buckets) (x y j : Nat) (a b : Int) :=
  if (x &&& y) = 0 ∨ (x &&& reverse y) = 0 ∨ (y &&& reverse x) = 0 ∨
      reverse (x ||| y) = 0 then true else
  let d := near ctx (x ^^^ y)
  if d ≤ b then true else
  bands.all (fun p => scan ctx vct x y j a b d false p && scan ctx vct x y j a b d true p)

def pair (ctx : Input) (vct : Buckets) (i j : Nat) :=
  if j < i then true else
  let a := (rad ctx i : Int)
  let b := (rad ctx j : Int)
  if 56212 ≤ a+2*b then true else
  indices.all (fun q => query ctx vct (base ctx i) (image ctx (base ctx j) q) j a b)

def test (ctx : Input) (n : Nat) :=
  let vct := buckets ctx
  (List.range n).all (fun i => (List.range 3378).all (pair ctx vct i))

end FP.Five.Sweep.Core
