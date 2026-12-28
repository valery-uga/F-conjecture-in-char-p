import TableResidualSubs
/-!
# From normalized sets of lost labels to the one-center family

The lost set L=Z∖A is small. A verified permutation fixing Z moves
L to one of the roots below. For each nonempty B contained in L
the two other flags can be any disjoint subsets of (Zᶜ ∪ L)∖B.
-/
namespace FP.Table.Residual.Tree
open Uniform Ties FP.Table.Prime FP.Table.Count Loop.Global
variable {p : ℕ} [Fact p.Prime]
local notation "V" => Blocks.Label (ZMod p)
local notation "n" => 2*(p+1)
local notation "code" => Packing.code (bits p)

def start (w z l b : ℕ) := erase (flip w z ||| l) b

def node (f : ℕ → ℤ) (w z cap l : ℕ) (trees : List (ℕ × ℕ)) :=
  (subs w l cap).all fun b => b == 0 || trees.any fun t =>
    let u := start w z l b
    b == t.1 && test f w b t.2 64 0 u u 0

def forest (f : ℕ → ℤ) (w z cap : ℕ) (cases : List (ℕ × List (ℕ × ℕ))) :=
  cases.all fun t => node f w z cap t.1 t.2

def mapped (d : Data) (z cap tape : ℕ) (cases : List (ℕ × List (ℕ × ℕ))) :=
  reaches d z (cases.map Prod.fst) tape 0 (subs d.n z cap)

variable {f : ℕ → ℤ} {h : Mask (Blocks.Label (ZMod p)) → ℤ}
variable (hf : ∀ X : Mask (Blocks.Label (ZMod p)), f ((bits p).code X) = h X)

theorem nonempty {L : Mask V} (hl : Live L) : code L ≠ 0 := by
  intro he
  have hh := (bits p).unique (he.trans code_empty.symm)
  obtain ⟨x,hx⟩ := hl
  rw [hh] at hx
  contradiction

include hf in
theorem covered (sq : ∀ X, Squares h X) {Z L B : Mask V}
    {cap : ℕ} {trees : List (ℕ × ℕ)}
    (hb : sub B L) (hl : Live B) (hm : countLabels L ≤ cap)
    (ok : node f n (code Z) cap (code L) trees) :
    let U := minus (join (opposite Z) L) B
    Cover h B U U (fun _ => false) := by
  have step := List.all_eq_true.mp ok _ (included hb ((mono hb).trans hm))
  simp only [Bool.or_eq_true,beq_iff_eq,nonempty hl,false_or,List.any_eq_true,
    Bool.and_eq_true] at step
  obtain ⟨t,_,_,ht⟩ := step
  have ha : Apart B (minus (join (opposite Z) L) B) := by
    intro i hi; simp [minus,hi]
  apply sound hf sq B t.2 64 _ _ _ ha ha 0
  rw [code_minus,code_join,code_compl,code_empty]
  exact ht

omit [Fact p.Prime] in
theorem invariant {σ : Perm V} (hh : ∀ X, h (move σ X) = h X) {B Y W : Mask V}
    (ok : Triple h (move σ B) (move σ Y) (move σ W)) : Triple h B Y W := by
  change h (move σ (join (join B Y) W)) + h (move σ B) + h (move σ Y) + h (move σ W) ≤
    h (move σ (join B Y)) + h (move σ (join B W)) + h (move σ (join Y W)) at ok
  rw [hh,hh,hh,hh,hh,hh,hh] at ok
  exact ok

omit [Fact p.Prime] in
theorem check_of {A B Y : Mask V} (hs : ∀ X, h (opposite X) = h X)
    (hb : Apart A B) (hy : sub Y (opposite (join A B)))
    (ok : Triple h B Y (minus (opposite (join A B)) Y)) :
    check h A B Y (minus (opposite (join A B)) Y) := by
  let D := minus (opposite (join A B)) Y
  have bit : ∀ a b y : Bool, (a → b → False) → (y → !(a || b)) →
      let d := !(a || b) && !y
      ((b || y) || d) = !a ∧ (b || y) = !(a || d) ∧
      (b || d) = !(a || y) ∧ (y || d) = !(a || b) := by decide
  have pt i := bit (A i) (B i) (Y i) (hb i) (hy i)
  change Triple h B Y D at ok
  unfold Triple at ok
  rw [show join (join B Y) D = opposite A from funext fun i => (pt i).1,
    show join B Y = opposite (join A D) from funext fun i => (pt i).2.1,
    show join B D = opposite (join A Y) from funext fun i => (pt i).2.2.1,
    show join Y D = opposite (join A B) from funext fun i => (pt i).2.2.2,
    hs,hs,hs,hs] at ok
  change check h A B Y D
  unfold check
  omega

include hf in
theorem one {d : Data} (v : d.Verified p) (sq : ∀ X, Squares h X)
    (motion : ∀ σ, Word Moves.Gen σ → ∀ X, h (move σ X) = h X)
    (hs : ∀ X, h (opposite X) = h X)
    {Z A : Mask V} {cap z tape : ℕ} {cases : List (ℕ × List (ℕ × ℕ))}
    (hz : code Z = z) (bound : countLabels (minus Z A) ≤ cap)
    (normalized : mapped d z cap tape cases)
    (trees : forest f n z cap cases) :
    OneLoop (bits p) h A Z := by
  subst z
  intro B live hb R Y hy _ _
  let L := minus Z A
  have has : Live L := by
    obtain ⟨x,hx⟩ := live
    exact ⟨x,hb x hx⟩
  have hz : sub L Z := fun i hi => ((Bool.and_eq_true _ _).mp hi).1
  unfold mapped at normalized
  rw [v.len] at normalized
  obtain ⟨σ,hw,fixed,mem⟩ := normalize v (included hz bound) has normalized
  obtain ⟨⟨l,t⟩,ht,he⟩ := List.mem_map.mp mem
  have hn := List.all_eq_true.mp trees _ ht
  change l = code (move σ L) at he
  change node f n (code Z) cap l t at hn
  rw [he] at hn
  have live' : Live (move σ B) := by
    obtain ⟨x,hx⟩ := live
    exact ⟨σ x,by simpa [move] using hx⟩
  have cov := covered hf sq (move_sub σ hb) live' ((move_size σ L).trans_le bound) hn
  have ha : Apart A B := fun i hi hbi => by
    have := hb i hbi; simp [minus,hi] at this
  apply check_of hs ha hy
  apply invariant (motion σ hw)
  have ss : sub R (minus (join (opposite Z) L) B) := by
    intro i
    exact (show ∀ a b z : Bool, (!(a || b)) → ((!z || (z && !a)) && !b) by decide) _ _ _
  have cover : sub (move σ R) (minus (join (opposite Z) (move σ L)) (move σ B)) := by
    have hsub := move_sub σ ss
    change sub (move σ R) (minus (join (opposite (move σ Z)) (move σ L)) (move σ B)) at hsub
    rwa [fixed] at hsub
  have hh : sub (move σ Y) (move σ R) := move_sub σ hy
  apply cov (move σ Y) (move σ (minus R Y))
  · exact fun i hi => cover i (hh i hi)
  · exact fun i hi => cover i ((Bool.and_eq_true _ _).mp hi).1
  · intro i h₁ h₂; have := cover i (hh i h₂); simp [minus,h₁] at this
  · intro i h₁ h₂
    have hh' := cover i ((Bool.and_eq_true _ _).mp h₂).1
    simp [minus,h₁] at hh'
  · intro i h₁ h₂
    have h₃ : (!(move σ Y i)) = true := ((Bool.and_eq_true _ _).mp h₂).2
    simp [h₁] at h₃
  · simp [sub]

end FP.Table.Residual.Tree
