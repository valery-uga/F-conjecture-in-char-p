import SevenPacked

namespace FP.Seven.Packed
open Finset

def width : ℕ := 65536
def cut (k x : ℕ) := x &&& ((1 <<< (10*k)) - 1)
def glue (k x y : ℕ) := cut k x ||| (y <<< (10*k))

def col (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let v := col j k
    if k = j then glue (2^k) 0 (unit (2^k)) else glue (2^k) v v

def count (I : Sub) : ℕ := ∑ j ∈ I, col j.val 16

def maxi (f : Label → ℕ) :=
  (List.finRange 16).foldr (fun i m => mx width (f i) m) 0
def mVal := count univ
def aVal := maxi (fun i => count (block i))
def bVal := maxi (fun i => count (block i)ᶜ)
def cVal := maxi (fun i => maxi (fun j =>
  if (block i ∩ block j).card = 3 then count (block i ∪ block j) else 0))

def aggregate (m a b c : ℕ) :=
  let M := mx width
  let cst := fill width
  M (cst 43) (M (5*m) (M (3*m+2*c+cst 2) (M (5*a+cst 15)
    (M (3*a+2*b+cst 13) (M (m+3*a+c+cst 11) (M (a+c+cst 31) (b+cst 37)))))))

def table := aggregate mVal aVal bVal cVal

def expand (select : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, x => cut 1 x
  | k+1, x =>
    let lo := expand select k x
    let hi := expand select k (x >>> (10*2^k))
    let pick := fun i => if select i then hi else lo
    let l := 4^k
    glue (2*l) (glue l (pick 0) (pick 1)) (glue l (pick 2) (pick 3))

def fetch (k hi : ℕ) (sel : ℕ → Bool) :=
  match hi with
  | 0 => expand sel k (cut (2^k) table)
  | h+1 => expand sel k (cut (2^k) (table >>> (10*(2^k)*(h+1))))
def test (k a b c : ℕ) :=
  let n := 4^k
  let p := fetch k (a+b+c) (· != 3) + fetch k a (· == 0) + fetch k b (· == 1) + fetch k c (· == 2)
  let q := fetch k (a+b) (· < 2) + fetch k (a+c) (fun j => j==0 || j==2) +
    fetch k (b+c) (fun j => j==1 || j==2)
  ge n p (q + fill n 43) == fill n 1 && ge n (q + fill n 61) p == fill n 1

end FP.Seven.Packed
