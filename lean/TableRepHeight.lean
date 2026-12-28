import TableEndpoint
import TableRepBits
/-! Compute the minimum cost on every row of the two orbit tables at
once. All distances are evaluated on the actual labeled centers. -/
namespace FP.Table.RepHeight
open FP.Table.Count FP.Table.Prime Blocks Uniform Uniform.Odd Ties
variable {p : ℕ} [Fact p.Prime]
local notation "V" => Label (ZMod p)
variable (d : Data) (xs : List (Label (ZMod p)))

def allLabels (p : ℕ) [Fact p.Prime] : List (Label (ZMod p)) :=
  ((none :: (List.range p).map (fun k => some (k : ZMod p)))).flatMap fun z =>
    [(z,true),(z,false)]

def fromMask (f : Mask V) : List ℕ :=
  counts xs (fun x => d.plane (pos x) ^^^ (if f x then d.full else 0))

def plus (w n : ℕ) (x : List ℕ) := (List.replicate n w).foldr addOne x

def near (z : V) (b : Bool) :=
  plus d.full (p/2+1) (fromMask d xs (Endpoint.side z b))

def costs :=
  xs.foldr (fun z a => minRows (minRows (near d xs z false) (near d xs z true)) a)
    (minRows (fromMask d xs (fun _ => false)) (fromMask d xs (fun _ => true)))

theorem full (i : Fin d.rows) : d.full.testBit i = true := by
  rw [Data.full,Nat.testBit_two_pow_sub_one,decide_eq_true i.isLt]

theorem plus_val (i : Fin d.rows) (n : ℕ) (x : List ℕ) :
    readBits i (plus d.full n x) = n + readBits i x := by
  induction n with
  | zero => simp [plus]
  | succ n ih =>
    unfold plus at *
    rw [List.replicate_succ,List.foldr_cons,carry,full,ih]
    simp; omega

theorem fromMask_eq (hd : xs.Nodup) (ha : ∀ x, x ∈ xs) (i : Fin d.rows) (f : Mask V) :
    readBits i (fromMask d xs f) = dist (Data.rep d i) f := by
  have eq : xs.toFinset = Finset.univ := by ext; simp [ha]
  rw [fromMask,counts_eq,dist,countLabels,← eq,List.sum_toFinset _ hd]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  rw [Nat.testBit_xor,Data.rep]
  cases f x <;> simp [full]

theorem folding (i n : ℕ) (l : List V) (f : V → List ℕ) (a : List ℕ) :
    n ≤ readBits i (l.foldr (fun z a => minRows (f z) a) a) ↔
    n ≤ readBits i a ∧ ∀ z ∈ l, n ≤ readBits i (f z) := by
  induction l with
  | nil => simp
  | cons z l ih =>
    rw [List.foldr_cons,minRows_eq,le_min_iff,ih]
    simp only [List.forall_mem_cons]
    tauto

theorem cost_eq (hd : xs.Nodup) (ha : ∀ x, x ∈ xs) (hc : ringChar (ZMod p) ≠ 2)
    (ht : (-1 : ZMod p) ≠ 1) (hq : 7 ≤ Fintype.card (ZMod p)) (i : Fin d.rows) :
    (Odd.metric hc hq).r (Data.rep d i) = readBits i (costs d xs) := by
  let e := Odd.metric hc hq
  let X : Mask V := Data.rep d i
  have a : dist X (fun _ => false) = countLabels X := by
    simp [dist]
  have b : dist X (fun _ => true) = countLabels (opposite X) := by
    simp [dist]; rfl
  have he (n : ℕ) : n ≤ readBits i (costs d xs) ↔
      n ≤ countLabels X ∧ n ≤ countLabels (opposite X) ∧
      ∀ z l, n ≤ e.k + dist X (sideAt z l) := by
    rw [costs,folding]
    have k : e.k = p/2+1 := by simp [e,Odd.metric,ZMod.card]
    simp only [minRows_eq,le_min_iff,near,plus_val,fromMask_eq d xs hd ha,
      ← show X = Data.rep d i from rfl,a,b,ha,true_implies,k,Endpoint.side_eq hc ht,
      Bool.forall_bool,and_assoc]
  apply le_antisymm
  · rw [he]
    refine ⟨e.bound X,e.other_bound X,fun z l => e.near X _ ?_⟩
    exact (mem_center _).mpr ⟨z,l,rfl⟩
  · obtain ⟨l,r,m⟩ := (he _).mp le_rfl
    change _ ≤ e.r X
    rcases e.attains X with t|t|⟨Z,hz,t⟩
    · exact l.trans_eq t.symm
    · exact r.trans_eq t.symm
    obtain ⟨z,c,rfl⟩ := (mem_center _).mp hz
    exact (m z c).trans_eq t.symm

end FP.Table.RepHeight
