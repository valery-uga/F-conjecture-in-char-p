import ThreeMinimal

/-!
Compute the sizes of the 64,200 stabilizers in parallel. Each bit plane
of a partial sum represents one binary digit of all 64,200 counts.
-/
namespace FP.Three

abbrev Triple := ℕ × ℕ × ℕ

def differences : ℕ → Triple → ℕ
| 0, _ => 0
| n+1, t =>
  (plane n ^^^ plane (action t.1 t.2.1 t.2.2 n)) ||| differences n t

def fixedRows (t : Triple) : ℕ := (2^64200 - 1) ^^^ differences 27 t

def addOne (p : ℕ) : List ℕ → List ℕ
| [] => if p = 0 then [] else [p]
| a :: u => if p = 0 then a :: u else (a ^^^ p) :: addOne (a &&& p) u

def counts (l : List Triple) := l.foldr (fun t u => addOne (fixedRows t) u) []

def groupList : List Triple :=
  (List.range 3).flatMap fun m => (List.range 26).flatMap fun a =>
    (List.range 27).map fun b => (a+1,b,m)

def bitsAt (i : ℕ) : List ℕ → ℕ
| [] => 0
| a :: u => ((a >>> i) % 2) + 2 * bitsAt i u

end FP.Three
