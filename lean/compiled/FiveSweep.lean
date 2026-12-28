import FiveTripleCombined

/-! Executable data structures for a pure Lean scan of the residual
characteristic-five coverage condition. The centre data, signed actions,
weight function and price book all come from the kernel development. -/
namespace FP.Five.Sweep
open FP.Five.Order FP.Five.Verify FP.Five.Test.Triple

def slices := Array.ofFn (fun p : Fin 235 => slab seed (2048*p.val) 2048)

def cells := Array.ofFn fun k : I =>
  digit (slices.getD (k.val/2048) 0) (k.val%2048)

@[inline] def centre (k : ℕ) := cells.getD k 0
@[inline] def mask40 (k : ℕ) := k % 1099511627776
@[inline] def base (k : ℕ) := mask40 (centre k)
@[inline] def rad (k : ℕ) := centre k >>> 40

def bytePerm (g : G) (j : ℕ) (x : ℕ) :=
  pack (fun i => (x <<< j).testBit (act g (Fin.ofNat 40 i)).val) 40

def byteTable (j : ℕ) :=
  Array.ofFn fun g : G => Array.ofFn fun a : Fin 256 => bytePerm g j a.val

def p0 := byteTable 0
def p1 := byteTable 8
def p2 := byteTable 16
def p3 := byteTable 24
def p4 := byteTable 32

@[inline] def byte (p : Array (Array ℕ)) (g : G) (x : ℕ) :=
  (p.getD g.val #[]).getD (x%256) 0

@[inline] def image (x : ℕ) (g : G) :=
  byte p0 g x ||| byte p1 g (x >>> 8) ||| byte p2 g (x >>> 16) |||
    byte p3 g (x >>> 24) ||| byte p4 g (x >>> 32)

def w0 := Array.ofFn (fun i : Fin 16384 => rawWeight i.val)
def w1 := Array.ofFn (fun i : Fin 8192 => rawWeight (i.val <<< 14))
def w2 := Array.ofFn (fun i : Fin 8192 => rawWeight (i.val <<< 27))

@[inline] def low (x : ℕ) := w0.getD (x%16384) 0
@[inline] def mid (x : ℕ) := w1.getD ((x >>> 14)%8192) 0
@[inline] def top (x : ℕ) := w2.getD ((x >>> 27)%8192) 0
@[inline] def price (x : ℕ) := low x + mid x + top x
@[inline] def near (x : ℕ) := min (price x) (56212-price x)

def group (k : ℕ) := ((rad k - 1)/1081)-12

def keys := Array.ofFn (fun d : Fin 14 =>
  ((List.range 4096).filter (fun m => decide (bits12 m ≤ (d.val:ℤ)/2))).toArray)

def indices := List.finRange 24
def labels := List.range 480070
def bands := List.finRange 14

def packCell (k m : ℕ) := (k <<< 40) ||| m
abbrev Buckets := Array (Array ℕ)
@[inline] def pos (b x : ℕ) := b*4096+key x
@[inline] def addCell (a : Buckets) (k m : ℕ) :=
  a.modify (pos (group k) m) (fun xs => xs.push (packCell k m))
@[inline] def addRow (a : Buckets) (k : ℕ) :=
  let x := base k
  indices.foldl (fun t g => addCell t k (image x g)) a

def buckets := labels.foldl addRow (Array.replicate (14*4096) #[])

def known := (List.finRange 1055).map (fun i =>
  (Book.fst i,Book.snd i,Book.limit i))

@[inline] def found (x y : ℕ) (t : ℤ) :=
  known.any (fun r => r.1 == x && r.2.1 == y && decide (r.2.2 ≤ t))

@[inline] def candidate (x y j : ℕ) (a b d : ℤ) (s : Bool) (query : ℕ)
    (budget : ℤ) (row : ℕ) :=
  let k := row >>> 40
  let z := mask40 row
  let f := query ^^^ z
  let v := low f
  if budget < v then true else
  let e := v + mid f
  if budget < e then true else
  let u := e + top f
  if budget < u then true else
  if k < j || k < 43 then true else
  let c := (rad k : ℤ)
  let t := a+b+c+u
  if 56212 ≤ t ∨ d ≤ c+u then true else
  if near (x ^^^ flip s z) ≤ b+u ∨ near (y ^^^ flip s z) ≤ a+u then true else
  found x y t

@[inline] def scan (x y j : ℕ) (a b d : ℤ) (s : Bool) (p : Band) :=
  if p.val < group j then true else
  let t := 56211 - (a+b+lo p)
  if t < 0 then true else
  let query := flip s (x ^^^ y)
  let km := key query
  let ws := keys.getD (t.toNat/1081) #[]
  ws.all fun m => (buckets.getD (p.val*4096 + (km ^^^ m)) #[]).all
    (candidate x y j a b d s query t)

@[inline] def query (x y j : ℕ) (a b : ℤ) :=
  if (x &&& y) = 0 ∨ (x &&& reverse y) = 0 ∨ (y &&& reverse x) = 0 ∨
      reverse (x ||| y) = 0 then true else
  let d := near (x ^^^ y)
  if d ≤ b then true else
  bands.all (fun p => scan x y j a b d false p && scan x y j a b d true p)

def pair (i j : ℕ) :=
  if j < i then true else
  let a := (rad i : ℤ)
  let b := (rad j : ℤ)
  if 56212 ≤ a+2*b then true else
  indices.all (fun q => query (base i) (image (base j) q) j a b)

def test (n : ℕ) := (List.range n).all (fun i => (List.range 3378).all (pair i))

end FP.Five.Sweep
