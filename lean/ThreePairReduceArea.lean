import ThreePairReduceSizes

/-! Constant-time evaluation of the rectangle bound. The four corners
are read from the second running sum of the elementary-square errors. -/
namespace FP.Three.PairCheck
open Finset

def area (n : ℕ) := ∑ j ∈ range n, ∑ k ∈ range j, sigma k

def tri (n : ℕ) : ℤ :=
  if n < 29 then ([
    0,0,0,0,1,4,8,16,32,54,87,142,218,330,457,595,748,937,1147,1379,
    1622,1871,2128,2389,2651,2915,3180,3445,3710] : List ℕ)[n]?.getD 0
  else area n

theorem tri_eq (n : ℕ) : tri n = area n := by
  by_cases hn : n < 29
  · exact (by decide +kernel : ∀ i : Fin 29, tri i.val = area i.val) ⟨n,hn⟩
  · rw [tri,if_neg hn]

def rect (k m n : ℕ) := tri (k+m+n) - tri (k+m) - tri (k+n) + tri k

theorem rect_eq (k m n : ℕ) : rect k m n = rectangle k m n := by
  simp only [rect,tri_eq]
  induction m with
  | zero => simp [rectangle]
  | succ m ih =>
    have h : (∑ j ∈ range (k+m+n), sigma j) =
        (∑ j ∈ range (k+m), sigma j) + strip (k+m) n := by
      rw [sum_range_add,strip]
    unfold area rectangle at *
    rw [show k + (m+1) + n = k+m+n+1 by omega,show k + (m+1) = k+m+1 by omega,
      sum_range_succ,sum_range_succ,sum_range_succ]
    omega

def roof (x y k : ℕ) : ℤ :=
  min (rect k (x-k) (y-k) + hi (x-k) + hi (y-k))
    (rect (x-k) k (28-(x+y-k)) + hi k + hi (x+y-k))

theorem roof_eq (x y k : ℕ) : roof x y k = region x y k := by
  simp only [roof,region,rect_eq]

end FP.Three.PairCheck

