import TableResidualForest
/-! Normalizing small indices before a recursive step bounds the size of the reduction. -/
namespace FP.Table.Residual.Tree
def force (x : ℕ) (f : ℕ → Bool) := match x with
  | 0 => f 0
  | n+1 => f (n+1)

theorem force_eq (x : ℕ) (f : ℕ → Bool) : force x f = f x := by cases x <;> rfl

def eval (f : ℕ → ℤ) (width b tape : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | depth+1, pc, l, r, e =>
    force pc fun pc => force l fun l => force r fun r => force e fun e =>
    force ((tape >>> (24*pc)) % (2^24)) fun u =>
    let op := u%8
    let k := 2^((u/8%32)%width)
    if op = 0 then decide (score f b l ≤ 0) else
    if op = 1 then decide (score f b r ≤ 0) else
    if op = 2 then decide (score f b l + score f b r ≤ score f b e) else
    if op = 3 then (l == r) &&
      eval f width b tape depth (pc+1) (erase l k) r e else
    if op = 4 then
      eval f width b tape depth (pc+1) (erase l k) r e &&
      eval f width b tape depth (u/256) l (erase r k) (e ||| k)
    else
      eval f width b tape depth (pc+1) (erase r k) l e &&
      eval f width b tape depth (u/256) r (erase l k) (e ||| k)

theorem eval_eq (f : ℕ → ℤ) (width b tape depth pc l r e : ℕ) :
    eval f width b tape depth pc l r e = test f width b tape depth pc l r e := by
  induction depth generalizing pc l r e with
  | zero => rfl
  | succ depth ih =>
    rw [eval,test]
    simp only [force_eq,ih]

def eager (f : ℕ → ℤ) (w z cap : ℕ) (cases : List (ℕ × List (ℕ × ℕ))) :=
  cases.all fun a => (subs w a.1 cap).all fun b => b == 0 || a.2.any fun t =>
    let u := start w z a.1 b
    b == t.1 && force b (fun x => eval f w x t.2 64 0 u u 0)

theorem eager_eq (f : ℕ → ℤ) (w z cap : ℕ) (cases : List (ℕ × List (ℕ × ℕ))) :
    eager f w z cap cases = forest f w z cap cases := by
  simp only [eager,forest,node,force_eq,eval_eq]
end FP.Table.Residual.Tree
