import TableLoopConcrete
import TableCountTotals
namespace FP.Table.Endpoint
open Uniform Uniform.Odd Ties Blocks FP.Table.Count Moves Lookup Final FP.Table.Prime Digits
variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "V" => Label F
def side (i : V) (l : Bool) (x : V) : Bool :=
  ((decide (i.1 ≠ x.1) && decide (eps x.2 * eps (powerSign (ev i.1 x.1)) = eps i.2)) != l)

theorem side_eq (hc : ringChar F ≠ 2) (ht : (-1 : F) ≠ 1) (i : V) (l : Bool) :
    sideAt i l = side i l := by
  funext x
  by_cases h : i.1 = x.1
  · have ht' := (zero_pair x.1 x).mpr rfl
    cases l <;> simp [sideAt,mask,center,signedBlock,mem,ht',side,h,Ne.symm (eps_sign i.2).ne]
  have hu : val i.1 x = eps x.2 * eps (powerSign (ev i.1 x.1)) := by
    rw [val,←sign_formula hc ht]
    rcases off_pair h with hh|hh <;> simp [sign,hh,eps]
  cases l <;> simp [sideAt,mask,center,signedBlock,mem,hu,side,h]

def Bounds (X : Mask V) (n : ℕ) :=
  n ≤ countLabels X ∧ n ≤ countLabels (opposite X) ∧
  (n = countLabels X ∨ n = countLabels (opposite X)) ∧
  ∀ i : V, ∀ l : Bool, n ≤ p/2+1 + dist X (side i l)
instance (X : Mask V) (n : ℕ) : Decidable (Bounds X n) := by unfold Bounds;infer_instance

theorem ordinary (hc : ringChar F ≠ 2) (ht : (-1 : F) ≠ 1) (hq : 7 ≤ Fintype.card F)
    (X : Mask V) (n : ℕ) (b : Bounds X n) : (Odd.metric hc hq).r X = n := by
  let e := Odd.metric hc hq
  apply le_antisymm
  · rcases b.2.2.1 with h|h
    · exact (e.bound _).trans_eq h.symm
    exact (e.other_bound _).trans_eq h.symm
  rcases e.attains X with h|h|⟨Z,hz,hh⟩
  · exact b.1.trans_eq h.symm
  · exact b.2.1.trans_eq h.symm
  obtain ⟨i,l,rfl⟩ := (mem_center _).mp hz
  apply le_trans _ hh.ge
  change n ≤ Fintype.card F /2+1 + _
  rw [ZMod.card,side_eq hc ht]
  exact b.2.2.2 i l


variable {d : Data} (v : d.Verified p) (hn : d.rows ≤ 32000)
  (hs : d.sizes.Nodup) (hc : d.certifiedSum = 2^d.n)

include v hn hs hc in
theorem at_rank (i : Fin d.rows) :
    rank (bits p) Gen (Data.rep d i) = i.val := by
  rw [rank_leader _ _ _ (Data.minimal v i),Data.rep_code v]
  exact Data.exact_count v hn hs hc i i.isLt _ rfl

def Match (a : Data) (r j : ℕ) (neg : Bool) (X : Mask V) :=
  ∀ x, (X x != neg) = (a.plane (atPos (a.row j) (pos x))).testBit r
instance (a : Data) (r j : ℕ) (neg : Bool) (X : Mask V) : Decidable (Match a r j neg X) := by
  unfold Match;infer_instance

include v in
theorem transfer {e : Metric V} {t : Metric.Correction V}
    (sym : (system F).Symmetry e t)
    {i : Fin d.rows} {n : ℤ} (ha : e.h t (Data.rep d i) = n)
    (X : Mask V) (j : Fin d.num) (neg : Bool) (h : Match d i j neg X) : e.h t X = n := by
  let Y : Mask V := fun x => (X x != neg)
  have he : move (Data.perm v j) Y = Data.rep d i := by
    funext y
    obtain ⟨x,rfl⟩ := (Data.perm v j).surjective y
    have hh := h x
    rw [Data.name v j x] at hh
    simpa only [Y,Data.rep,move,Function.comp_apply,Equiv.symm_apply_apply] using hh
  have hh := (sym.motion (Data.word v j)).height Y
  rw [he,ha] at hh
  cases neg
  · simpa [Y] using hh.symm
  · have he' : Y = opposite X := by funext; simp [opposite,Y]
    rw [he',e.h_symm] at hh
    exact hh.symm


omit [Fact (Nat.Prime p)] in
theorem packed {h : Mask V → ℤ} {Z W : Mask V} {a b c u r z w : ℤ}
    (ha : h (join (minus Z W) (minus W Z)) = a) (hb : h (minus Z W) = b)
    (h₁ : h (minus W Z) = c)
    (hu : h (join (meet Z W) (join (minus Z W) (minus W Z))) = u)
    (hr : h (meet Z W) = r)
    (hz : h (join (meet Z W) (minus Z W)) = z)
    (hw : h (join (meet Z W) (minus W Z)) = w)
    (ok : a = b + c ∧ u+r = z+w) : Loop.Global.Endpoints h Z W := by
  unfold Loop.Global.Endpoints
  simpa only [ha,hb,h₁,hu,hr,hz,hw] using ok

theorem explicit (hd : ringChar F ≠ 2) (ht : (-1 : F) ≠ 1)
    {h : Mask V → ℤ} 
    (step : ∀ i j l, Loop.Global.Endpoints h (side (none,!i) i) (side (some 0,j) l)) :
    ∀ i j l, Loop.Global.Endpoints h ((system F).N i) ((system F).P j l) := by
  intro i j l
  change Loop.Global.Endpoints h (sideAt (none,!i) i) (sideAt (some 0,j) l)
  rw [side_eq hd ht,side_eq hd ht]
  exact step i j l
end FP.Table.Endpoint

