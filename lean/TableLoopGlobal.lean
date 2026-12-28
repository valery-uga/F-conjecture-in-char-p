import TableLoopCross

/-!
# Global elementary squares for §8.4

The corrected height is submodular if the two-singleton tests hold.
Once this is checked, any partition for which one two-part height is
at least the sum on its flags already satisfies the F-inequality. This
reduces all four loop families at once.
-/
namespace FP.Table.Loop.Global
open Uniform Ties Finset
variable {α : Type} [Fintype α] [DecidableEq α]
variable (h : Mask α → ℤ)

def Squares (X : Mask α) :=
  ∀ i j : α, X i → X j → i ≠ j →
    let I := mask {i}
    let J := mask {j}
    h X + h (minus (minus X I) J) ≤ h (minus X I) + h (minus X J)

theorem squares_global {o : Packing α} {s : System α} {e : Metric α}
    {t : Metric.Correction α} (sym : s.Symmetry e t)
    (steps : ∀ X, (Leader o s.G X ∨ Leader o s.G (opposite X)) → Squares (e.h t) X)
    (X : Mask α) : Squares (e.h t) X := by
  obtain ⟨σ,hw,lead⟩ := best_global o s.G X
  have motion := sym.motion hw
  intro i j hi hj hij
  have hh := steps _ lead (σ i) (σ j)
    (by simpa [move] using hi) (by simpa [move] using hj) (σ.injective.ne hij)
  have trans (Y : Mask α) (x : α) : minus (move σ Y) (mask {σ x}) = move σ (minus Y (mask {x})) := by
    funext z
    obtain ⟨w,rfl⟩ := σ.surjective z
    simp [move,mask,minus]
  simpa only [trans,motion.height] using hh

variable (sq : ∀ X, Squares h X)

include sq in
omit [Fintype α] in
theorem marginal (X Y : Finset α) (i : α) (hi : i ∈ X) (hsub : X ⊆ Y) :
    h (mask Y) + h (mask (X.erase i)) ≤ h (mask (Y.erase i)) + h (mask X) := by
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
    have h := sq (mask Y) i j (decide_eq_true (hsub hi)) (decide_eq_true hj) hne
    simp only [erase] at h
    rw [Finset.erase_right_comm] at h
    omega

include sq in
omit [Fintype α] in
theorem lattice (U V : Finset α) :
    h (mask (U ∪ V)) + h (mask (U ∩ V)) ≤ h (mask U) + h (mask V) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hu : U ⊆ V
    · rw [union_eq_right.mpr hu,inter_eq_left.mpr hu,add_comm]
    obtain ⟨i,hi,hv⟩ := not_subset.mp hu
    have hs := marginal h sq U (U ∪ V) i hi subset_union_left
    have he : U.erase i ∪ V = (U ∪ V).erase i := by
      ext x
      by_cases hx : x = i <;> simp [hx,hv]
    have hf : U.erase i ∩ V = U ∩ V := by
      ext x
      by_cases hx : x = i <;> simp [hx,hv]
    have step := ih _ (erase_ssubset hi)
    rw [he,hf] at step
    omega

theorem mask_form (X : Mask α) : ∃ S : Finset α, X = mask S := by
  refine ⟨univ.filter fun i => X i,?_⟩
  funext i
  simp [mask]

include sq in
theorem two_parts (U V : Mask α) :
    h (join U V) + h (meet U V) ≤ h U + h V := by
  obtain ⟨S,rfl⟩ := mask_form U
  obtain ⟨T,rfl⟩ := mask_form V
  have hu : join (mask S) (mask T) = mask (S ∪ T) := (mask_union _ _).symm
  have hi : meet (mask S) (mask T) = mask (S ∩ T) := by
    funext x
    simp [mask,meet]
  rw [hu,hi]
  exact lattice h sq _ _

def Partition4 (A B C D : Mask α) :=
  ∀ x, (A x).toNat+(B x).toNat+(C x).toNat+(D x).toNat = 1

/-- Only three strict gains can leave an inequality to check.
The last three flags here are B,C,D. -/
def Residual (A B C D : Mask α) :=
  h (join A B) < h C+h D → h (join A C) < h B+h D →
    h (join A D) < h B+h C → check h A B C D

private theorem bits : ∀ a b c d : Bool, a.toNat+b.toNat+c.toNat+d.toNat = 1 →
    ((a || b) || (a || c)) = !d ∧ ((a || b) && (a || c)) = a ∧
    ((a || b) || (a || d)) = !c ∧ ((a || b) && (a || d)) = a ∧
    ((a || c) || (a || d)) = !b ∧ ((a || c) && (a || d)) = a := by
  decide +kernel

include sq in
theorem resolve (sym : ∀ I, h (opposite I) = h I)
    {A B C D : Mask α} (hp : Partition4 A B C D) (hr : Residual h A B C D) :
    check h A B C D := by
  have pt (x) := bits _ _ _ _ (hp x)
  have h₁ := two_parts h sq (join A B) (join A C)
  have h₂ := two_parts h sq (join A B) (join A D)
  have h₃ := two_parts h sq (join A C) (join A D)
  rw [show join (join A B) (join A C) = opposite D from funext fun x => (pt x).1,
    show meet (join A B) (join A C) = A from funext fun x => (pt x).2.1,sym] at h₁
  rw [show join (join A B) (join A D) = opposite C from funext fun x => (pt x).2.2.1,
    show meet (join A B) (join A D) = A from funext fun x => (pt x).2.2.2.1,sym] at h₂
  rw [show join (join A C) (join A D) = opposite B from funext fun x => (pt x).2.2.2.2.1,
    show meet (join A C) (join A D) = A from funext fun x => (pt x).2.2.2.2.2,sym] at h₃
  unfold Residual check at hr
  unfold check
  omega

private theorem parts0 : ∀ x r b : Bool, (r → x) → (b → r) →
    (!x).toNat+(x && !r).toNat+b.toNat+(r && !b).toNat = 1 := by decide +kernel

private theorem parts1 : ∀ a b c : Bool, (b → !a) → (c → !(a || b)) →
    a.toNat+b.toNat+c.toNat+(!(a || b) && !c).toNat = 1 := by decide +kernel

private theorem parts2 : ∀ a x b : Bool, (a → x) → (b → (x && !a)) →
    a.toNat+b.toNat+((x && !a) && !b).toNat+(!x).toNat = 1 := by decide +kernel

variable (o : Packing α) (s : System α) (e : Metric α) (t : Metric.Correction α)

/-- These checks use the same masks and outer tests as System.Tests.
The inner tests are conditional on the three strict gains. For
different directions we use the additive cubes of TableLoopCross. -/
structure Remaining : Prop where
  squares : ∀ X, (Leader o s.G X ∨ Leader o s.G (opposite X)) → Squares (e.h t) X
  zero : ∀ X, e.Ordinary X → 3 ≤ countLabels X → countLabels X ≤ countLabels (opposite X) →
    (Leader o s.G X ∨ Leader o s.G (opposite X)) →
    ∀ R, Live R → sub R X → ¬ R (o.low X) →
      ∀ B, Live B → sub B R → ¬ B (o.low R) →
        Residual (e.h t) (opposite X) (minus X R) B (minus R B)
  one : ∀ i A, e.At A (s.N i) → Local o s.H A →
    ∀ B, Live B → sub B (minus (s.N i) A) →
    let R := opposite (join A B)
    ∀ C, sub C R → C ≠ R → o.code R / 2 < o.code C → Residual (e.h t) A B C (minus R C)
  nested : ∀ i j, (i = false ∨ j = true) → ∀ A X, e.At A (s.N i) → Local o s.H A →
    e.At X (s.N j) → sub A X →
    let R := minus X A
    ∀ B, Live B → sub B R → B ≠ R → Residual (e.h t) A B (minus R B) (opposite X)

/-- For the two prime fields, Endpoints plus squares prove the cross condition. -/
structure Reduced : Prop extends Remaining o s e t where
  cross : ∀ i j l, Separated (e.h t) (s.N i) (s.P j l)

theorem tests (sym : s.Symmetry e t) (u : Reduced o s e t) : System.Tests o s e t := by
  have sq := squares_global sym u.squares
  refine ⟨?_,?_,?_,fun i j l => cross _ (e.h_symm t) (u.cross i j l)⟩
  · intro X ho hsize hhalf hlead R r hr hr' B b hb hb'
    apply resolve _ sq (e.h_symm t) _ (u.zero X ho hsize hhalf hlead R r hr hr' B b hb hb')
    exact fun x => parts0 _ _ _ (hr x) (hb x)
  · intro i A ha hl B b hb R C hc hn hu
    apply resolve _ sq (e.h_symm t) _ (u.one i A ha hl B b hb C hc hn hu)
    exact fun x => parts1 (A x) (B x) (C x) (fun h => ((Bool.and_eq_true _ _).mp (hb x h)).2) (hc x)
  · intro i j hij A X ha hl hx hax R B b hb hn
    apply resolve _ sq (e.h_symm t) _ (u.nested i j hij A X ha hl hx hax B b hb hn)
    exact fun x => parts2 (A x) (X x) (B x) (hax x) (hb x)

#print axioms tests
end FP.Table.Loop.Global
