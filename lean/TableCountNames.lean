import TableCountGroup

namespace FP.Table.Count
open Uniform Ties Moves FP.Table.Prime Finset

variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
local notation "V" => Blocks.Label (ZMod p)

def powerSign (x : F) := decide (x^(p/2) = 1)

theorem sign_formula (hc : ringChar F ≠ 2) (ht : (-1 : F) ≠ 1) (x : F) :
    sign x = powerSign x := by
  have h := quadraticChar_eq_pow_of_char_ne_two' hc x
  rw [ZMod.card] at h
  unfold sign powerSign
  rw [←h]
  by_cases hx : x = 0
  · subst x; simp
  rcases quadraticChar_dichotomy hx with h'|h' <;> simp [h',ht]

def atAffine (a b : F) (x : V) : V :=
  (x.1.map (fun t => a*t+b),twist (powerSign (ag a x.1)) x.2)
def atInv (x : V) : V := (invDirFn x.1, twist (powerSign (invG x.1)) x.2)
def affKey (a b : F) : ℕ := (a.val - 1)*p + b.val

def names (w : ℕ) (f : V → V) := ∀ x : V, atPos w (pos x) = pos (f x)
instance (w : ℕ) (f : V → V) : Decidable (names w f) := by unfold names;infer_instance

variable {d : Data}
theorem identify
    (hc : ringChar F ≠ 2) (ht : (-1 : F) ≠ 1) (h2 : (2 : F) ≠ 0)
    (hn : d.n = 2*(p+1)) (hg : 0 < d.num) (hr : 0 < d.rows)
    (hs : d.strict = true) (hj : d.confirm 0 d.num [] d.tally)
    (hb : d.row 0 < 2^(5*d.n)) (he : names (d.row 0) (id : V → V))
    (h₀ : names (d.gen 0) (atAffine (1 : F) 1))
    (h₁ : names (d.gen 1) (atAffine (2 : F) 0))
    (hᵢ : names (d.gen 2) (atInv (p := p)))
    (hf : names (d.gen 3) (Uniform.Odd.signFlip F))
    (ha : ∀ a b : F, a ≠ 0 → names (take 140 d.affine (affKey a b)) (atAffine a b))
    (hacks : (List.range ((p-1)*p)).all d.affCheck = true)
    (mi mf : ℕ) (him : mi < d.num) (hfm : mf < d.num)
    (hie : d.row mi = d.gen 2) (hfe : d.row mf = d.gen 3) :
    d.Verified p := by
  have affineOK (e : ℕ) (a b : F) (hn : a ≠ 0) (h : names e (atAffine a b)) :
      Names e (Moves.affine a b hn) := by
    intro x
    rw [h x]
    simp [atAffine,Moves.affine,lift,affineDir,sign_formula hc ht]
  have invOK : Names (d.gen 2) (inversion F) := by
    intro x
    rw [hᵢ x]
    simp only [atInv,inversion,lift,Function.comp_apply,sign_formula hc ht]
    rfl
  refine ⟨hn,hg,hr,hs,hj,hb,he,?_,?_⟩
  · intro j h
    rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 from by omega with rfl|rfl|rfl|rfl
    · exact ⟨_,Or.inl ⟨1,1,one_ne_zero,rfl⟩,affineOK _ _ _ one_ne_zero h₀⟩
    · exact ⟨_,Or.inl ⟨2,0,h2,rfl⟩,affineOK _ _ _ h2 h₁⟩
    · exact ⟨_,Or.inr (Or.inl rfl),invOK⟩
    · exact ⟨_,Or.inr (Or.inr rfl),hf⟩
  · intro σ hσ
    rcases hσ with ⟨a,b,hne,rfl⟩|rfl|rfl
    · have hl : a.val ≠ 0 := by
        intro hh
        exact hne (ZMod.val_injective _ (hh.trans ZMod.val_zero.symm))
      have lim : affKey a b < (p-1)*p := by
        have hp := a.val_lt
        have hu := Nat.mul_le_mul_right p (show (a.val-1)+1 ≤ p-1 from by omega)
        rw [Nat.add_mul,one_mul] at hu
        unfold affKey; have := b.val_lt;omega
      have h := List.all_eq_true.mp hacks (affKey a b) (List.mem_range.mpr lim)
      simp only [Data.affCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
      exact ⟨_,h.1,by rw [←h.2]; exact affineOK _ _ _ hne (ha a b hne)⟩
    · exact ⟨mi,him,by rw [hie];exact invOK⟩
    · exact ⟨mf,hfm,by rw [hfe];exact hf⟩
end FP.Table.Count
