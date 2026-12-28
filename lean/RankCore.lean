import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace FP.Rank

abbrev Vec := List ℕ

def axpy (c : ℕ) : Vec → Vec → Vec
| [], y => y
| a :: x, [] => (c * a % 3) :: axpy c x []
| a :: x, b :: y => ((c * a + b) % 3) :: axpy c x y

def atN (v : Vec) (i : ℕ) := v[i]?.getD 0

def lead : Vec → Option ℕ
| [] => none
| a :: x => if a % 3 = 0 then (lead x).map Nat.succ else some 0

def kill (i : ℕ) (v w : Vec) : Vec :=
  let c := (2 * atN v i * atN w i) % 3
  if c = 0 then w else axpy c v w

def rankN : ℕ → List Vec → ℕ
| 0, _ => 0
| _+1, [] => 0
| n+1, x :: xs =>
  match lead x with
  | none => rankN n xs
  | some i => 1 + rankN n (xs.map (kill i x))

def rank (xs : List Vec) := rankN xs.length xs

def mono (n : ℕ) : Vec := List.replicate n 0 ++ [1]

def series : ℕ → Vec
| 0 => [1]
| n + 1 => let x := series n; axpy 2 x (0 :: x)

def reduced (x : Vec) := axpy 1 (0 :: x.drop 27) (x.take 27)

def base (k t : ℕ) := reduced (List.replicate t 0 ++ series k)

def extra (d : ℕ) := axpy 2 (series (27 - d)) (mono (27 - d))

def error : Vec := axpy 2 (mono 1) (axpy 1 (mono 2) (axpy 2 (mono 9) (mono 18)))

def sections (w : ℕ) : List Vec :=
  (List.range 27).flatMap fun k =>
    ((List.range 13).filter fun t => (k + t) % 26 == w).map fun t => base k t

def denominators (w : ℕ) : List Vec :=
  (List.range 27).flatMap fun k =>
    ([0, 13, 25, 12, 23, 10].filter fun r => (k + r) % 26 == w).map fun _ => mono k

def extras (w : ℕ) : List Vec :=
  ((List.range 11).filter fun k => 25 - k == w).map fun k => extra (k+1)

def rows (w : ℕ) : List Vec :=
  denominators w ++ sections w ++ extras w

def augmented (w : ℕ) : List Vec :=
  if w = 13 then error :: rows w else rows w

def total (A : ℕ → List Vec) := ((List.range 26).map (fun i => rank (A i))).sum

end FP.Rank
