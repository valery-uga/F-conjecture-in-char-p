import TableResidualTrees
import TableResidualPull
/-! Finite normalization of the feasible positions of the two centers.
Each 16-bit entry contains a verified permutation index, a reversal
bit and a two-bit index into the four trees. -/
namespace FP.Table.Residual.Q13
open Uniform Uniform.Odd Ties Blocks FP.Table.Count Moves Lookup Final FP.Table.Prime Digits
open FP.Table.Count.P13 Endpoint
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local notation "V" => Label (ZMod 13)
local notation "E" => Odd.metric odd13 enough
local notation "T" => table13 (bits 13)
local notation "S" => system (ZMod 13)
local notation "H" => Metric.h E T

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000

def routes : ℕ := 0x300030000000000000000000000000007000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071427142714671460000000000000000000000000000000000000000000000001c521c521c561c560000000000000000000000000bf60bf60000000000000000000000000000000000000000000000000bf20bf20000000000000000000000001d521d521d561d5600000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c541c54000000001c541c511c511c511c551c55000000001c551c501c501c50405e405e000000000000000000000000000000000000000000000000405a405a71447144000000007144714171417141714571450000000071457140714071400bf40bf4000000000bf40bf10bf10bf10bf50bf5000000000bf50bf00bf00bf0405d405d00000000405d405840584058405c405c00000000405c4059405940591d551d55000000001d551d501d501d501d541d54000000001d541d511d511d51000600060000000000000000000000000000000000000000000000000002000200050005000000000005000000000000000400040000000000040001000100010000000000000000000000000000000000000000000000000000000000000000
def key (r : ℕ) (y : V) (i j wide : Bool) :=
  (if r = 3278 then 224 else 0)+8*pos y+4*i.toNat+2*j.toNat+wide.toNat
def route (r : ℕ) (y : V) (i j wide : Bool) :=
  FP.Table.Count.take 16 routes (key r y i j wide)
def base (w : ℕ) :=
  if w%4 = 1 then 106602768 else if w%4 = 2 then 90865734 else 161761378
def mid (w : ℕ) := if w%4 = 3 then 71309 else 71305

theorem seed (sq : ∀ X, Loop.Global.Squares H X) (w : ℕ) :
    Atomic H (point (base w)) (point (mid w)) := by
  rcases show w%4=0 ∨ w%4=1 ∨ w%4=2 ∨ w%4=3 from by omega with hk|hk|hk|hk
  · simpa only [base,mid,hk,show (0:ℕ) ≠ 1 by decide,show (0:ℕ) ≠ 2 by decide,
      show (0:ℕ) ≠ 3 by decide,↓reduceIte] using seed0 sq
  · simpa [base,mid,hk] using seed1 sq
  · simpa [base,mid,hk] using seed2 sq
  · simpa [base,mid,hk] using seed3 sq

def Valid (w : ℕ) (A R : Mask V) :=
  w / 8 < d.num ∧ ∀ x : V, 
    let k := atPos (d.row (w/8)) (pos x)
    R x = (mid w).testBit k ∧
      (if w.testBit 2 then other A R x else A x) = (base w).testBit k
instance (w : ℕ) (A R : Mask V) : Decidable (Valid w A R) := by unfold Valid;infer_instance

theorem reduce (sq : ∀ X, Loop.Global.Squares H X) {w : ℕ} {A R : Mask V}
    (ha : Apart A R) (hv : Valid w A R) : Atomic H A R := by
  let j : Fin d.num := ⟨w/8,hv.1⟩
  let σ := Data.perm verify j
  let Y := if w.testBit 2 then other A R else A
  have h₁ : move σ Y = point (base w) := by
    funext t
    obtain ⟨x,rfl⟩ := σ.surjective t
    have hh := (hv.2 x).2
    change (if w.testBit 2 then other A R x else A x) =
      (base w).testBit (atPos (d.row j) (pos x)) at hh
    rw [Data.name verify j x] at hh
    simpa only [move,Function.comp_apply,Equiv.symm_apply_apply,Y,ite_apply,point,σ] using hh
  have h₂ : move σ R = point (mid w) := by
    funext t
    obtain ⟨x,rfl⟩ := σ.surjective t
    have hh := (hv.2 x).1
    change R x = (mid w).testBit (atPos (d.row j) (pos x)) at hh
    rw [Data.name verify j x] at hh
    simpa only [move,Function.comp_apply,Equiv.symm_apply_apply,point,σ] using hh
  have hstep : Atomic H Y R := pull (sym.motion (Data.word verify j)).height
    (by rw [h₁,h₂];exact seed sq w)
  unfold Y at hstep
  split at hstep
  · exact reversed ((E).h_symm T) ha hstep
  exact hstep

def Checked (r : ℕ) (R : Mask V) :=
  ∀ i j : Bool, ∀ y : V, possible R y i j →
    coeff13 r = 1 ∧ countLabels (meet R (good y i)) = budget 13 i ∧
    countLabels (minus R (good y j)) = budget 13 (!j) ∧
    (∀ x z, Free (good y i) (good y j) R x → Free (good y i) (good y j) R z → x=z) ∧
    Valid (route r y i j false) (minus (good y i) R) R ∧
    Valid (route r y i j true) (minus (good y j) R) R
instance (r : ℕ) (R : Mask V) : Decidable (Checked r R) := by unfold Checked;infer_instance

theorem check3275 : Checked 3275 (Data.rep d ⟨3275,by decide⟩) := by decide +kernel
theorem check3277 : Checked 3277 (Data.rep d ⟨3277,by decide⟩) := by decide +kernel
theorem check3278 : Checked 3278 (Data.rep d ⟨3278,by decide⟩) := by decide +kernel
theorem check3284 : Checked 3284 (Data.rep d ⟨3284,by decide⟩) := by decide +kernel
theorem check3293 : Checked 3293 (Data.rep d ⟨3293,by decide⟩) := by decide +kernel
theorem check5497 : Checked 5497 (Data.rep d ⟨5497,by decide⟩) := by decide +kernel
theorem check5499 : Checked 5499 (Data.rep d ⟨5499,by decide⟩) := by decide +kernel

theorem checked (r : Fin d.rows) (hr : r.val ∈ list13) : Checked r (Data.rep d r) := by
  obtain ⟨r,hr'⟩ := r
  simp [list13] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check3275
  · exact check3277
  · exact check3278
  · exact check3284
  · exact check3293
  · exact check5497
  · exact check5499

#print axioms checked

end FP.Table.Residual.Q13
