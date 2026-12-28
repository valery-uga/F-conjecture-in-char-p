import TableSquaresMove
import TableCountCover

/-! From a generator test to arbitrary mask coordinates. The two ordered
pair orbits are represented at infinity and at zero. -/

namespace FP.Table.Sq
open Uniform Ties Moves Lookup FP.Table.Prime FP.Table.Count Finset

def Generated (d : FP.Table.Count.Data) (ps : List ℕ) (j : ℕ) :=
  ∃ ops : List (ℕ × ℕ), valid d.n ops ∧
    (∀ i : Fin d.n, atPos (d.gen j) i = target ops i) ∧
    ps.map (fun x => wire d.n x ops) = ps

variable {p : ℕ} [Fact p.Prime] {d : FP.Table.Count.Data}
local notation "V" => Blocks.Label (ZMod p)
local notation "W" => 2*(p+1)

theorem invariant (v : d.Verified p) (ps : List ℕ) (hg : ∀ j < 4, Generated d ps j)
    {σ : Perm V} (hw : Word Gen σ) (X : Mask V) :
    readHeight ps (move σ X) = readHeight ps X := by
  have step : ∀ i < d.num, ∀ τ : Perm V, Names (d.row i) τ →
      readHeight ps (move τ X) = readHeight ps X := by
    intro i
    induction i using WellFounded.induction (measure d.depth).wf with
    | h i ih =>
      intro hi τ ht
      by_cases hn : i = 0
      · subst i
        rw [ht.unique v.root];rfl
      obtain ⟨_,k,hk,j,hj,hl,he⟩ := Data.back v hi hn
      obtain ⟨μ,_,hm⟩ := Data.reach v hk
      obtain ⟨ops,ho,hpos,heq⟩ := hg j hj
      rw [v.len] at ho heq
      have ha : Names (d.gen j) (applyOps p ops) := by
        intro x
        rw [apply_pos ops ho]
        exact hpos ⟨pos x,by rw [v.len];exact pos_lt x⟩
      rw [←he,←(Data.edge_ok v hk hj).2] at ht
      rw [ht.unique (hm.comp ha v.len),move_trans,wire_height ops ho ps heq]
      exact ih k hl hk μ hm
  obtain ⟨i,rfl⟩ := Data.full_group v hw
  exact step _ i.isLt _ (Data.name v i)

theorem all_values (v : d.Verified p) (ps : List ℕ) (hg : ∀ j < 4, Generated d ps j)
    (hb : ps.map (bar d.n) = ps) (hn : d.rows ≤ 32000) (hs : d.sizes.Nodup)
    (hc : d.certifiedSum = 2^d.n) (h : Mask V → ℤ)
    (hf : ∀ σ : Perm V, Word Gen σ → ∀ X, h (move σ X) = h X)
    (ho : ∀ X, h (opposite X) = h X)
    (hr : ∀ i : Fin d.rows, h (Data.rep d i) = (readBits (d.value i) ps : ℤ)) (X : Mask V) :
    h X = readHeight ps X := by
  have hx : X ∈ univ.biUnion (Data.orbit v) := by
    rw [Data.covered v hn hs hc];exact mem_univ _
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp hi
  have hj := Data.inverse_word (Data.word v j)
  have he : h (Data.rep d i) = readHeight (p := p) ps (Data.rep d i) := by
    rw [readHeight,Data.rep_code v,hr]
  rw [v.len] at hb
  cases b <;> simp only [Data.act,FP.Table.Count.toggled,Bool.false_eq_true,↓reduceIte,
    ho,bar_height ps hb,hf _ hj,invariant v ps hg hj,he]

def pairCheck (h : Mask V → ℤ) (a b : V) :=
  ∀ X : Mask V, X a → X b → a ≠ b →
    h X + h (minus (minus X (mask {a})) (mask {b})) ≤
      h (minus X (mask {a})) + h (minus X (mask {b}))

omit [Fact p.Prime] in
theorem transport {h : Mask V → ℤ} {σ : Perm V}
    (hf : ∀ X, h (move σ X) = h X) {a b : V} (ht : pairCheck h a b) :
    pairCheck h (σ a) (σ b) := by
  intro X hx hy hn
  have undo' : move σ (move σ.symm X) = X := undo σ.symm X
  have trans (Y : Mask V) (i : V) :
      move σ (minus Y (mask {i})) = minus (move σ Y) (mask {σ i}) := by
    funext x
    obtain ⟨y,rfl⟩ := σ.surjective x
    simp [move,mask,minus]
  have hh := ht (move σ.symm X) hx hy (fun he => hn (congrArg σ he))
  have he (Y : Mask V) : h Y = h (move σ Y) := (hf Y).symm
  rw [he (move σ.symm X),he (minus (minus _ _) _),he (minus (move σ.symm X) (mask {a})),
    he (minus (move σ.symm X) (mask {b}))] at hh
  simpa only [trans,undo'] using hh

theorem suffices_two (hF : ringChar (ZMod p) ≠ 2) {h : Mask V → ℤ}
    (hf : ∀ σ : Perm V, Word Gen σ → ∀ X, h (move σ X) = h X)
    (h₁ : pairCheck h (none,true) (none,false))
    (h₂ : pairCheck h (none,true) (some 0,true)) :
    ∀ X, Loop.Global.Squares h X := by
  intro X a b ha hb hab
  by_cases hs : a.1 = b.1
  · obtain ⟨σ,hw,hx,hσ⟩ := one_label hF a
    have hy : σ (none,false) = b := by
      have ht : (σ (none,false)).2 ≠ a.2 := by
        intro he
        have h' := σ.injective ((Prod.ext hσ he).trans hx.symm)
        simp at h'
      have hu : a.2 ≠ b.2 := fun he => hab (Prod.ext hs he)
      apply Prod.ext (hσ.trans hs)
      cases he : a.2 <;> cases hf : b.2 <;> cases hg : (σ (none,false)).2 <;>
        simp [he,hf,hg] at ht hu ⊢
    have check := transport (hf _ hw) h₁
    rw [hx,hy] at check
    exact check X ha hb hab
  obtain ⟨σ,hw,hx,hy⟩ := two_labels hF a b hs
  have check := transport (hf _ hw) h₂
  rw [hx,hy] at check
  exact check X ha hb hab

theorem from_dense (hF : ringChar (ZMod p) ≠ 2) {h : Mask V → ℤ}
    (hf : ∀ σ : Perm V, Word Gen σ → ∀ X, h (move σ X) = h X)
    (ps : List ℕ) (hh : ∀ X, h X = readHeight ps X)
    (c₁ : Sq.check ps (W) (2*p) (2*p+1) = 0)
    (c₂ : Sq.check ps (W) (2*p) 0 = 0) : ∀ X, Loop.Global.Squares h X := by
  have eq : h = readHeight ps := funext hh
  apply suffices_two hF hf
  · rw [eq]
    apply elementary
    simpa [pos,direction] using c₁
  · rw [eq]
    apply elementary
    simpa [pos,direction] using c₂

end FP.Table.Sq
