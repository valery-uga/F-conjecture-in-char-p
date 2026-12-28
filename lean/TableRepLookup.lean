import TableCountOrder

/-! Read a bit in a large truth table without repeatedly shifting the
entire word. Subtrees are addressed by their numerical offsets. -/
namespace FP.Table.RepHeight
open FP.Table.Count Finset

inductive Pages
  | leaf (w : ℕ)
  | node (k : ℕ) (left right : Pages)

def splitWord (w : ℕ) : ℕ → ℕ → Pages
  | 0, x => .leaf x
  | n+1, x =>
    let m := w <<< n
    .node m (splitWord w n (x % 2^m)) (splitWord w n (x >>> m))

def Pages.lookup : Pages → ℕ → Bool
  | .leaf w, i => w.testBit i
  | .node k a b, i => if i < k then a.lookup i else b.lookup (i-k)

theorem splitWord_lookup (w n x i : ℕ) : (splitWord w n x).lookup i = x.testBit i := by
  induction n generalizing x i with
  | zero => rfl
  | succ n ih =>
    rw [splitWord, Pages.lookup]
    split
    · rename_i h
      rw [ih,Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and]
    · rename_i h
      rw [ih,Nat.testBit_shiftRight,Nat.add_sub_of_le (not_lt.mp h)]

def values (i : ℕ) : List Pages → ℕ
  | [] => 0
  | a::b => (if a.lookup i then 1 else 0) + 2*values i b

theorem values_eq (w n i : ℕ) (l : List ℕ) :
    values i (l.map (splitWord w n)) = readBits i l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons,values,readBits,splitWord_lookup,ih]

def code (f : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => code f i n + if (f n).testBit i then 2^n else 0

theorem code_eq (d : Data) (i : ℕ) : code d.plane i d.n = d.value i := by
  unfold Data.value number
  generalize d.n = n
  induction n with
  | zero => simp [code]
  | succ n ih => rw [code,sum_range_succ,ih]

def fits (d : Data) (l : List Pages) (r : List ℕ) (i : ℕ) : Bool :=
  values (code d.plane i d.n) l == readBits i r

theorem certified {d : Data} {w n : ℕ} {t r : List ℕ}
    (h : (List.range d.rows).all (fits d (t.map (splitWord w n)) r) = true)
    (i : Fin d.rows) : readBits (d.value i) t = readBits i r := by
  have ok := List.all_eq_true.mp h i (List.mem_range.mpr i.isLt)
  rw [fits,code_eq,values_eq,beq_iff_eq] at ok
  exact ok

end FP.Table.RepHeight
