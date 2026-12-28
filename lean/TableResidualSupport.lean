import TableEndpoint

/-! Small masks with nonzero correction in §8.4.
Every orbit leader is read from the certified bit planes.
The population count across all rows is computed in parallel. -/
namespace FP.Table.Residual
open Uniform Uniform.Odd Ties Blocks FP.Table.Count Moves Lookup Final FP.Table.Prime Digits Finset
variable {p : ℕ} [Fact p.Prime]
local notation "V" => Label (ZMod p)

def columns (d : Data) : ℕ → List ℕ
  | 0 => []
  | k+1 => addOne (d.plane k) (columns d k)

theorem read_columns (d : Data) (i k : ℕ) :
    readBits i (columns d k) = ∑ j ∈ range k, ((d.plane j).testBit i).toNat := by
  induction k with
  | zero => simp [columns,readBits]
  | succ k ih =>
    rw [columns,carry,sum_range_succ,ih]
    cases (d.plane k).testBit i <;> simp

variable {d : Data} (v : d.Verified p)
include v in
theorem population (i : Fin d.rows) :
    countLabels (Data.rep d i : Mask V) = readBits i (columns d d.n) := by
  rw [read_columns]
  exact sum_bij (fun x _ => pos x) (fun x _ => mem_range.mpr (v.len ▸ pos_lt x))
    (fun _ _ _ _ he => pos_inj he)
    (fun j hj => by
      rw [mem_range,v.len] at hj
      obtain ⟨x,rfl⟩ := pos_onto j (p:=p) hj
      exact ⟨x,mem_univ _,rfl⟩)
    (fun _ _ => rfl)

def small (d : Data) (coeff : ℕ → ℤ) (bound : ℕ) (keep : List ℕ) (i : ℕ) :=
  let k := readBits i (columns d d.n)
  decide (bound < k ∧ k + bound < d.n) || coeff i == 0 ||
    (decide (bound < d.n - k) && keep.contains i)

def batch (d : Data) (coeff : ℕ → ℤ) (bound : ℕ) (keep : List ℕ) (m l : ℕ) :=
  (List.range' m l).all (small d coeff bound keep) = true

instance (d : Data) (coeff : ℕ → ℤ) (bound : ℕ) (keep : List ℕ) (m l : ℕ) :
    Decidable (batch d coeff bound keep m l) := by unfold batch; infer_instance

theorem glue {d : Data} {coeff : ℕ → ℤ} {bound : ℕ} {keep : List ℕ} {m k l : ℕ}
    (h : batch d coeff bound keep m k) (h' : batch d coeff bound keep (m+k) l) :
    batch d coeff bound keep m (k+l) := by
  unfold batch at *
  rw [←List.range'_append_1,List.all_append,h,h'];rfl

theorem reach {d : Data} (v : d.Verified p) (hn : d.rows ≤ 32000) (hs : d.sizes.Nodup)
    (hc : d.certifiedSum = 2^d.n) {coeff : ℕ → ℤ} {bound : ℕ} {keep : List ℕ}
    (all : batch d coeff bound keep 0 d.rows)
    {X : Mask V} (hx : countLabels X ≤ bound)
    (nonzero : coeff (rank (bits p) Gen X) ≠ 0) :
    ∃ σ : Perm V, Word Gen σ ∧ ∃ i : Fin d.rows, i.val ∈ keep ∧ move σ X = Data.rep d i := by
  obtain ⟨σ,hw,hl⟩ := best_global (bits p) Gen X
  have cnt := move_size σ X
  have rule (i : Fin d.rows) (h : coeff i ≠ 0) :
      (bound < countLabels (Data.rep d i : Mask V) ∨ i.val ∈ keep) ∧
      bound < countLabels (opposite (Data.rep d i : Mask V)) := by
    have hb := List.all_eq_true.mp all i.val (by rw [←List.range_eq_range']; exact List.mem_range.mpr i.isLt)
    simp [small,h] at hb
    have eq := complements (Data.rep d i : Mask V)
    rw [label_card,ZMod.card,←v.len] at eq
    rw [population v] at eq ⊢
    unfold opposite
    rcases hb with hb|hb
    · exact ⟨Or.inl hb.1,by omega⟩
    · exact ⟨Or.inr hb.2,by omega⟩
  rw [←rank_move _ _ X hw] at nonzero
  rcases hl with hl | hl
  · obtain ⟨i,hi⟩ := Data.representative v hn hs hc _ hl
    rw [←hi,Endpoint.at_rank v hn hs hc] at nonzero
    exact ⟨σ,hw,i,(rule i nonzero).1.resolve_left (by rw [hi,cnt];omega),hi.symm⟩
  · obtain ⟨i,hi⟩ := Data.representative v hn hs hc _ hl
    rw [←rank_opposite _ _ (move σ X),←hi,Endpoint.at_rank v hn hs hc] at nonzero
    have hh := (rule i nonzero).2
    rw [hi,Metric.double,cnt] at hh
    omega

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
def list11 : List ℕ := [259]
def list13 : List ℕ := [3275,3277,3278,3284,3293,5497,5499]
theorem support11 : batch P11.d coeff11 6 list11 0 P11.d.rows := by decide +kernel
theorem part0 : batch P13.d coeff13 8 list13 0 2048 := by decide +kernel
theorem part1 : batch P13.d coeff13 8 list13 2048 2048 := by decide +kernel
theorem part2 : batch P13.d coeff13 8 list13 4096 2048 := by decide +kernel
theorem part3 : batch P13.d coeff13 8 list13 6144 2048 := by decide +kernel
theorem part4 : batch P13.d coeff13 8 list13 8192 2048 := by decide +kernel
theorem part5 : batch P13.d coeff13 8 list13 10240 2048 := by decide +kernel
theorem part6 : batch P13.d coeff13 8 list13 12288 2048 := by decide +kernel
theorem part7 : batch P13.d coeff13 8 list13 14336 2048 := by decide +kernel
theorem part8 : batch P13.d coeff13 8 list13 16384 2048 := by decide +kernel
theorem part9 : batch P13.d coeff13 8 list13 18432 2048 := by decide +kernel
theorem part10 : batch P13.d coeff13 8 list13 20480 2048 := by decide +kernel
theorem part11 : batch P13.d coeff13 8 list13 22528 2048 := by decide +kernel
theorem part12 : batch P13.d coeff13 8 list13 24576 2048 := by decide +kernel
theorem part13 : batch P13.d coeff13 8 list13 26624 2048 := by decide +kernel
theorem part14 : batch P13.d coeff13 8 list13 28672 2048 := by decide +kernel
theorem part15 : batch P13.d coeff13 8 list13 30720 1162 := by decide +kernel
theorem support13 : batch P13.d coeff13 8 list13 0 P13.d.rows :=
  (glue (k:=2048) (m:=0) (l:=29834) part0 (glue (k:=2048) (m:=2048) (l:=27786) part1 (glue (k:=2048) (m:=4096) (l:=25738) part2 (glue (k:=2048) (m:=6144) (l:=23690) part3 (glue (k:=2048) (m:=8192) (l:=21642) part4 (glue (k:=2048) (m:=10240) (l:=19594) part5 (glue (k:=2048) (m:=12288) (l:=17546) part6 (glue (k:=2048) (m:=14336) (l:=15498) part7 (glue (k:=2048) (m:=16384) (l:=13450) part8 (glue (k:=2048) (m:=18432) (l:=11402) part9 (glue (k:=2048) (m:=20480) (l:=9354) part10 (glue (k:=2048) (m:=22528) (l:=7306) part11 (glue (k:=2048) (m:=24576) (l:=5258) part12 (glue (k:=2048) (m:=26624) (l:=3210) part13 (glue (k:=2048) (m:=28672) (l:=1162) part14 part15)))))))))))))))
#print axioms support11
#print axioms support13
end FP.Table.Residual
