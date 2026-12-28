import TwoUpper
namespace FP.Two
open Centers Seven.Packed

def last (n : ℕ) (x y : Row) := neg n (fun v => x v ||| y v)

def checkDist (n t : ℕ) (x z : Row) : Bool :=
  let d := allBits n (xorRow x z)
  ge n d (fill n t) == unit n && ge n (fill n (33-t)) d == unit n

def trial (n w r : ℕ) (x : Row) (k : Family) : Bool :=
  if 33 ≤ r+k.r then true else
  (List.range n).all fun a =>
    let u := digit w a
    if u ≤ r+k.r then true else checkDist k.n (u-(r+k.r)) (repeatCol k.n x a) k.x

structure Cert where
  a : List Patch
  b : List Patch
  c : List Patch
  d : List Patch

def equations (T : Table) (n r : ℕ) (x y : Row) (j : I) (A B : ℕ) : Bool :=
  ge n (fill n r) A == unit n && ge n (fill n r) B == unit n &&
  decide (∀ k : I, j ≤ k → trial n (A+B) r (xorRow x y) (T k) = true)

def check (T : Table) (i j : I) (c : Cert) :=
  let n := (T i).n
  let x := (T i).x
  let y := repeatCol n (T j).x 0
  equations T n ((T i).r+(T j).r) x y j
    (ub T n (meet x y) c.a + ub T n (last n x y) c.d)
    (ub T n (minus x y) c.b + ub T n (minus y x) c.c)

end FP.Two
