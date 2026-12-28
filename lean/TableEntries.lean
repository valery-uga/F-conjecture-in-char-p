import TableLookup

/-! All small values of the two tables reduce to five lookups. The two
different-sign choices over a pair of distinct directions can be made
independently. -/
namespace FP.Table.Lookup
open Ties Uniform Uniform.Odd Blocks Finset Moves
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "V" => Label F
local notation "q" => Fintype.card F

theorem preimage {σ : Perm V} {d : Perm (Option F)} {u : Option F → Bool}
    (hs : Sends σ d u) {z : Option F} {x : V} (hx : d z = x.1) :
    (σ.symm x).1 = z := by
  by_contra hne
  have hn : Blocks.val z (σ.symm x) ≠ 0 := mt (zero_pair _ _).mp (Ne.symm hne)
  have hh : ∃ b, Blocks.val z (σ.symm x) = eps b := by
    rcases Blocks.value_cases z (σ.symm x) with h|h|h
    · contradiction
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  obtain ⟨b,hb⟩ := hh
  have hm : move σ (sideAt (z,b) false) x = true := by
    simpa [move,sideAt,mask,center,signedBlock,Blocks.mem] using hb
  rw [hs] at hm
  have hzero := (zero_pair _ _).mpr hx
  simp [sideAt,mask,center,signedBlock,Blocks.mem,hzero,Ne.symm (eps_sign (twist (u z) b)).ne] at hm

theorem independent_signs (hF : ringChar F ≠ 2) (b c : Bool) :
    ∃ τ : Perm V, Word Gen τ ∧ τ (none,true) = (none,b) ∧ τ (some 0,true) = (some 0,c) := by
  obtain ⟨a,ha,hχ⟩ := sign_factor hF (twist c b)
  let σ := affine a⁻¹ 0 (inv_ne_zero ha)
  have hσ : Word Gen σ := .next .empty (show Gen σ from Or.inl ⟨a⁻¹,0,inv_ne_zero ha,rfl⟩)
  have h₁ : σ (none,true) = (none,twist c b) := by
    change (none,twist (sign (a⁻¹)⁻¹) true) = _
    rw [inv_inv]
    simp only [sign,hχ]
    cases twist c b <;> rfl
  have h₂ : σ (some 0,true) = (some 0,true) := by
    change (some (a⁻¹ * 0 + 0),twist (sign (1 : F)) true) = _
    simp [twist,sign]
  cases c
  · refine ⟨σ.trans (signFlip F),hσ.next (Or.inr (Or.inr rfl)),?_,?_⟩
    · rw [Equiv.trans_apply,h₁];cases b <;> rfl
    · rw [Equiv.trans_apply,h₂];rfl
  · exact ⟨σ,hσ,by rw [h₁];cases b <;> rfl,h₂⟩

theorem two_labels (hF : ringChar F ≠ 2) (x y : V) (hxy : x.1 ≠ y.1) :
    ∃ σ, Word Gen σ ∧ σ (none,true) = x ∧ σ (some 0,true) = y := by
  obtain ⟨σ,d,u,hw,hs,hx,hy⟩ := transitive hxy
  obtain ⟨τ,ht,h₁,h₂⟩ := independent_signs hF (σ.symm x).2 (σ.symm y).2
  refine ⟨τ.trans σ,ht.trans hw,?_,?_⟩
  · rw [Equiv.trans_apply,h₁,←preimage hs hx,Prod.mk.eta,Equiv.apply_symm_apply]
  · rw [Equiv.trans_apply,h₂,←preimage hs hy,Prod.mk.eta,Equiv.apply_symm_apply]


theorem same_pair {σ : Perm V} (hw : Word Gen σ) {x y : V} (h : x.1 = y.1) : (σ x).1 = (σ y).1 := by
  induction hw with
  | empty => exact h
  | @next σ τ _ hg ih =>
    rcases hg with ⟨a,b,ha,rfl⟩|rfl|rfl
    · exact congrArg (affineDir a b ha) ih
    · exact congrArg invDir ih
    · exact ih

theorem one_label (hF : ringChar F ≠ 2) (x : V) :
    ∃ σ, Word Gen σ ∧ σ (none,true) = x ∧ (σ (none,false)).1 = x.1 := by
  have hex : ∃ y : Option F, x.1 ≠ y := by
    cases x.1
    · exact ⟨some 0,by simp⟩
    · exact ⟨none,by simp⟩
  obtain ⟨y,hy⟩ := hex
  obtain ⟨σ,hw,hx,_⟩ := two_labels hF x (y,true) hy
  refine ⟨σ,hw,hx,?_⟩
  rw [←hx]
  exact same_pair hw rfl

variable (o : Packing (Label F)) (coeff : ℕ → ℤ)

structure Five : Prop where
  empty : coeff (rank o Gen (mask ∅)) = 0
  singleton : coeff (rank o Gen (mask {(none,true)})) = 0
  pair : coeff (rank o Gen (mask {(none,true),(none,false)})) = 0
  distinct : coeff (rank o Gen (mask {(none,true),(some 0,true)})) = 0
  block : coeff (rank o Gen (mask (signedBlock (none,true)))) = 1

omit [Field F] [Fintype F] in
theorem single_mask (σ : Perm V) (x : V) : move σ (mask {x}) = mask {σ x} := by
  funext y
  simp [move,mask,Equiv.symm_apply_eq]

omit [Field F] [Fintype F] in
theorem pair_mask (σ : Perm V) (x y : V) :
    move σ (mask {x,y}) = mask {σ x,σ y} := by
  funext z
  simp [move,mask,Equiv.symm_apply_eq]

theorem single (hF : ringChar F ≠ 2) (h : Five o coeff) (x : V) :
    coeff (rank o Gen (mask {x})) = 0 := by
  obtain ⟨σ,hw,rfl,_⟩ := one_label hF x
  rw [←single_mask,rank_move o Gen _ hw]
  exact h.singleton

theorem double (hF : ringChar F ≠ 2) (h : Five o coeff) (x y : V) (hne : x ≠ y) :
    coeff (rank o Gen (mask {x,y})) = 0 := by
  by_cases hh : x.1 = y.1
  · obtain ⟨σ,hw,hx,hσ⟩ := one_label hF x
    have hy : σ (none,false) = y := by
      have ht : (σ (none,false)).2 ≠ x.2 := by
        intro he
        have h' := σ.injective ((Prod.ext hσ he).trans hx.symm)
        simp at h'
      have hu : x.2 ≠ y.2 := fun he => hne (Prod.ext hh he)
      apply Prod.ext (hσ.trans hh)
      cases he : x.2 <;> cases hf : y.2 <;> cases hg : (σ (none,false)).2 <;>
        simp [he,hf,hg] at ht hu ⊢
    rw [←hx,←hy,←pair_mask,rank_move o Gen _ hw]
    exact h.pair
  obtain ⟨σ,hw,rfl,rfl⟩ := two_labels hF x y hh
  rw [←pair_mask,rank_move o Gen _ hw]
  exact h.distinct

theorem block_lookup (h : Five o coeff) (i : V) :
    coeff (rank o Gen (mask (signedBlock i))) = 1 := by
  obtain ⟨z,b⟩ := i
  have hex : ∃ w : Option F, z ≠ w := by
    cases z
    · exact ⟨some 0,by simp⟩
    · exact ⟨none,by simp⟩
  obtain ⟨w,hw⟩ := hex
  obtain ⟨σ,d,u,hσ,hmove,hz,_,hb⟩ := orient hw b
  have he : move σ (mask (signedBlock (none,true))) = mask (signedBlock (z,b)) := by
    have hh := hmove none true false
    rw [hz,hb,show twist b true = b from by cases b <;> rfl] at hh
    exact hh
  rw [←he,rank_move o Gen _ hσ]
  exact h.block

theorem small (hF : ringChar F ≠ 2) (h : Five o coeff) (S : Finset V) (hs : S.card ≤ 2) :
    coeff (rank o Gen (mask S)) = 0 := by
  rcases show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 from by omega with he|he|he
  · rw [card_eq_zero.mp he]
    exact h.empty
  · obtain ⟨x,rfl⟩ := card_eq_one.mp he
    exact single o coeff hF h _
  · obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp he
    exact double o coeff hF h x y hne

theorem formula (hF : ringChar F ≠ 2) (hq : 7 ≤ q) (M : ℤ) (positive : 0 < M)
    (lo : ∀ i, 0 ≤ coeff i) (hi : ∀ i, 3 * coeff i ≤ M)
    (h : Five o coeff)
    (loops : System.Tests o (system F) (Odd.metric hF hq) (correction o Gen M coeff positive lo hi)) :
    Odd.Result ((Odd.metric hF hq).divisor (correction o Gen M coeff positive lo hi)) :=
  Moves.tables hF hq ⟨small o coeff hF h,block_lookup o coeff h⟩
    (invariant o Gen M coeff positive lo hi) loops

end FP.Table.Lookup
