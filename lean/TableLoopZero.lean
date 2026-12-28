import TableLoopCross

/-!
# Reduction of the no-center family to squares and sparse triples

If X is ordinary, all its submasks are ordinary. Thus the linear
cost cancels. The elementary square inequalities imply the inequality
for any partition in which at least one two-part correction vanishes.
Only triples with all three two-part corrections positive remain.
-/
namespace FP.Table.Loop
open Uniform Ties Finset
variable {α : Type} [Fintype α] (e : Metric α) (t : Metric.Correction α)

theorem hereditary {Y X : Mask α} (ord : e.Ordinary X) (hs : sub Y X) : e.Ordinary Y := by
  unfold Metric.Ordinary at *
  apply le_antisymm (e.bound _)
  have hc : countLabels Y ≤ countLabels X := by
    refine sum_le_sum (fun x _ => ?_)
    have h := hs x
    cases hx : X x <;> cases hy : Y x <;> simp [hx,hy] at h ⊢
  rcases e.attains Y with h|h|⟨Z,hz,h⟩
  · exact h.ge
  · have h₁ := e.other_bound X
    have h₂ : countLabels (opposite X) ≤ countLabels (opposite Y) := by
      refine sum_le_sum (fun x _ => ?_)
      have hh := hs x
      cases hx : X x <;> cases hy : Y x <;> simp [opposite,hx,hy] at hh ⊢
    omega
  · unfold Metric.At at h
    have h₁ := e.near X Z hz
    have h₂ : dist X Z + countLabels Y ≤ dist Y Z + countLabels X := by
      unfold dist countLabels
      rw [← sum_add_distrib,← sum_add_distrib]
      apply sum_le_sum
      intro x _
      have hh := hs x
      cases hx : X x <;> cases hy : Y x <;> cases hz : Z x <;> simp [hx,hy,hz] at hh ⊢
    omega

variable [DecidableEq α]

def Squares (X : Mask α) :=
  ∀ i j : α, X i → X j → i ≠ j →
    let I := mask {i}
    let J := mask {j}
    t.g (minus X I) + t.g (minus X J) ≤ t.g X + t.g (minus (minus X I) J)

theorem squares_global {o : Packing α} {s : System α} (sym : s.Symmetry e t)
    (steps : ∀ X, e.Ordinary X → (Leader o s.G X ∨ Leader o s.G (opposite X)) → Squares t X)
    (X : Mask α) (ord : e.Ordinary X) : Squares t X := by
  obtain ⟨σ,hw,lead⟩ := best_global o s.G X
  have motion := sym.motion hw
  intro i j hi hj hij
  have hh := steps _ (motion.ordinary ord) lead (σ i) (σ j)
    (by simpa [move] using hi) (by simpa [move] using hj) (σ.injective.ne hij)
  have erase (Y : Mask α) (x : α) : minus (move σ Y) (mask {σ x}) = move σ (minus Y (mask {x})) := by
    funext z
    obtain ⟨w,rfl⟩ := σ.surjective z
    simp [move,mask,minus]
  simpa only [erase,motion.correction] using hh

variable (sq : ∀ X, e.Ordinary X → Squares t X)

include sq in
theorem marginal (X Y : Finset α) (i : α) (hi : i ∈ X) (hsub : X ⊆ Y)
    (ord : e.Ordinary (mask Y)) :
    t.g (mask (Y.erase i)) + t.g (mask X) ≤ t.g (mask Y) + t.g (mask (X.erase i)) := by
  have erase (S : Finset α) (x : α) : minus (mask S) (mask {x}) = mask (S.erase x) := by
    funext y
    simp [minus,mask,Bool.and_comm]
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    by_cases hy : Y ⊆ X
    · rw [Subset.antisymm hsub hy,add_comm]
    obtain ⟨j,hj,hjx⟩ := not_subset.mp hy
    have hne : i ≠ j := fun h => hjx (h ▸ hi)
    have hs : X ⊆ Y.erase j := subset_erase.mpr ⟨hsub,hjx⟩
    have step := ih _ (erase_ssubset hj) hs
      (hereditary e ord (sub_mask (erase_subset _ _)))
    have h := sq _ ord i j (decide_eq_true (hsub hi)) (decide_eq_true hj) hne
    simp only [erase] at h
    rw [Finset.erase_right_comm] at h
    omega

include sq in
theorem supermodular (U V : Finset α) (ord : e.Ordinary (mask (U ∪ V))) :
    t.g (mask U) + t.g (mask V) ≤ t.g (mask (U ∪ V)) + t.g (mask (U ∩ V)) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hu : U ⊆ V
    · rw [union_eq_right.mpr hu,inter_eq_left.mpr hu,add_comm]
    obtain ⟨i,hi,hv⟩ := not_subset.mp hu
    have hs := marginal e t sq U (U ∪ V) i hi subset_union_left ord
    have he : U.erase i ∪ V = (U ∪ V).erase i := by
      ext x
      by_cases hx : x = i <;> simp [hx,hv]
    have hf : U.erase i ∩ V = U ∩ V := by
      ext x
      by_cases hx : x = i <;> simp [hx,hv]
    have step := ih _ (erase_ssubset hi) (hereditary e ord
      (sub_mask (show U.erase i ∪ V ⊆ U ∪ V by rw [he]; exact erase_subset _ _)))
    rw [he,hf] at step
    omega

theorem mask_form (X : Mask α) : ∃ S : Finset α, X = mask S := by
  refine ⟨univ.filter fun i => X i,?_⟩
  funext i
  simp [mask]

include sq in
theorem two_parts (U V : Mask α) (ord : e.Ordinary (join U V)) :
    t.g U + t.g V ≤ t.g (join U V) + t.g (meet U V) := by
  obtain ⟨S,rfl⟩ := mask_form U
  obtain ⟨T,rfl⟩ := mask_form V
  have hu : join (mask S) (mask T) = mask (S ∪ T) := (mask_union _ _).symm
  have hi : meet (mask S) (mask T) = mask (S ∩ T) := by
    funext x
    simp [mask,meet]
  rw [hu] at ord
  rw [hu,hi]
  exact supermodular e t sq _ _ ord


private theorem zero_bits : ∀ x r b : Bool, (r → x) → (b → r) →
    let a := x && !r
    let c := r && !b
    let u := x && !b
    let v := x && !c
    (a → x) ∧ (b → x) ∧ (c → x) ∧ (u → x) ∧ (v → x) ∧
    (u || v) = x ∧ (u || r) = x ∧ (v || r) = x ∧
    (u && v) = a ∧ (u && r) = c ∧ (v && r) = b ∧
    (!x || a) = !r ∧ (!x || b) = !u ∧ (!x || c) = !v ∧
    x.toNat + a.toNat + b.toNat + c.toNat = r.toNat + u.toNat + v.toNat := by
  decide +kernel

/-- Positive support of all three pair corrections. -/
def Sparse (o : Packing α) (X : Mask α) :=
  ∀ R, Live R → sub R X → ¬ R (o.low X) →
    ∀ B, Live B → sub B R → ¬ B (o.low R) →
      let U := minus X B
      let V := minus X (minus R B)
      0 < t.g R → 0 < t.g U → 0 < t.g V →
        t.g R + t.g U + t.g V ≤ t.g X + t.g (minus X R) + t.g B + t.g (minus R B)

include sq in
theorem zero (o : Packing α) {X : Mask α} (ord : e.Ordinary X) (tests : Sparse t o X) :
    ZeroLoop o (e.h t) X := by
  intro R liveR hr hr' B liveB hb hb'
  let A := minus X R
  let C := minus R B
  let U := minus X B
  let V := minus X C
  have pt (i : α) := zero_bits (X i) (R i) (B i) (hr i) (hb i)
  have oa : e.Ordinary A := hereditary e ord (fun i => (pt i).1)
  have ob : e.Ordinary B := hereditary e ord (fun i => (pt i).2.1)
  have oc : e.Ordinary C := hereditary e ord (fun i => (pt i).2.2.1)
  have or' : e.Ordinary R := hereditary e ord hr
  have ou : e.Ordinary U := hereditary e ord (fun i => (pt i).2.2.2.1)
  have ov : e.Ordinary V := hereditary e ord (fun i => (pt i).2.2.2.2.1)
  have joinUV : join U V = X := funext fun i => (pt i).2.2.2.2.2.1
  have joinUR : join U R = X := funext fun i => (pt i).2.2.2.2.2.2.1
  have joinVR : join V R = X := funext fun i => (pt i).2.2.2.2.2.2.2.1
  have meetUV : meet U V = A := funext fun i => (pt i).2.2.2.2.2.2.2.2.1
  have meetUR : meet U R = C := funext fun i => (pt i).2.2.2.2.2.2.2.2.2.1
  have meetVR : meet V R = B := funext fun i => (pt i).2.2.2.2.2.2.2.2.2.2.1
  have pa : join (opposite X) A = opposite R :=
    funext fun i => (pt i).2.2.2.2.2.2.2.2.2.2.2.1
  have pb : join (opposite X) B = opposite U :=
    funext fun i => (pt i).2.2.2.2.2.2.2.2.2.2.2.2.1
  have pc : join (opposite X) C = opposite V :=
    funext fun i => (pt i).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have size : countLabels X + countLabels A + countLabels B + countLabels C =
      countLabels R + countLabels U + countLabels V := by
    simp only [countLabels,← sum_add_distrib]
    exact sum_congr rfl fun i _ => (pt i).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have corr : t.g R + t.g U + t.g V ≤ t.g X + t.g A + t.g B + t.g C := by
    have ha := t.lo A
    have hb₀ := t.lo B
    have hc := t.lo C
    by_cases r : 0 < t.g R
    · by_cases u : 0 < t.g U
      · by_cases v : 0 < t.g V
        · exact tests R liveR hr hr' B liveB hb hb' r u v
        · have hh := two_parts e t sq U R (by rwa [joinUR])
          rw [joinUR,meetUR] at hh
          omega
      · have hh := two_parts e t sq V R (by rwa [joinVR])
        rw [joinVR,meetVR] at hh
        omega
    · have hh := two_parts e t sq U V (by rwa [joinUV])
      rw [joinUV,meetUV] at hh
      omega
  change check (e.h t) (opposite X) A B C
  rw [check,pa,pb,pc]
  unfold Metric.Ordinary at *
  simp only [e.h_symm t]
  simp only [Metric.h,ord,oa,ob,oc,or',ou,ov]
  have hc := congrArg (fun y : ℕ => t.M * (y : ℤ)) size
  simp only [Nat.cast_add,mul_add] at hc
  omega

end FP.Table.Loop
