import IncidenceProof

namespace FP.Uniform.Incidence
open Finset FP.Uniform.Odd Blocks
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {n q : ℕ}
local notation "V" => Label F

def rowBit (r : Row) (b : Bool) := if b then r.1 else r.2

theorem orient_mem {x y : Row} (b c : Bool) :
    rowBit x b &&& rowBit y c ∈ orientations x y := by
  cases b <;> cases c <;> simp [orientations,rowBit]

theorem pairs_mem (R : List Row) {x y : Row} (b c : Bool)
    (hx : x ∈ R) (hy : y ∈ R) (hne : x ≠ y) :
    rowBit x b &&& rowBit y c ∈ pairs R := by
  induction R with
  | nil => simp at hx
  | cons a R ih =>
    rw [pairs,List.mem_append]
    rcases List.mem_cons.mp hx with rfl|hx₀
    · exact Or.inl (List.mem_flatMap.mpr
        ⟨y,(List.mem_cons.mp hy).resolve_left hne.symm,orient_mem b c⟩)
    rcases List.mem_cons.mp hy with rfl|hy
    · rw [Nat.and_comm]
      exact Or.inl (List.mem_flatMap.mpr ⟨x,hx₀,orient_mem c b⟩)
    · exact Or.inr (ih hx₀ hy)

noncomputable def row (idx : V ≃ Fin n) (x : Option F) : Row :=
  (code idx (signedBlock (x,true)),code idx (signedBlock (x,false)))

theorem code_row (idx : V ≃ Fin n) (i : V) :
    code idx (signedBlock i) = rowBit (row idx i.1) i.2 := by
  rcases i with ⟨x,b⟩
  cases b <;> rfl

theorem row_neq (hF : ringChar F ≠ 2) (idx : V ≃ Fin n)
    {x y : Option F} (hne : x ≠ y) : row idx x ≠ row idx y := by
  intro he
  have hv : code idx (signedBlock (x,true)) = code idx (signedBlock (y,true)) :=
    congrArg Prod.fst he
  exact hne ((block_eq hF (eps_sign true) (eps_sign true)).mp ((code_inj idx) hv)).1

theorem large_neq (m : ℕ) : Function.Injective (large m) := by
  intro x y he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  apply Prod.ext
  · exact (by simpa [large,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] using congrArg (fun x => m ^^^ x) h₁)
  · exact (by simpa [large,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] using congrArg (fun x => m ^^^ x) h₂)

theorem code_large (idx : V ≃ Fin n) (i : V) :
    code idx (signedBlock i)ᶜ = rowBit (large (2^n-1) (row idx i.1)) i.2 := by
  rcases i with ⟨x,b⟩
  rw [code_compl]
  cases b <;> rfl

structure Layout (idx : Label F ≃ Fin n) (R : List Row) (z w m : ℕ) : Prop where
  full : m = 2^n - 1
  first : z = code idx (signedBlock (firstBlock F))
  last : w = code idx (signedBlock (lastBlock F))
  rows : ∀ x : Option F, row idx x ∈ R

theorem axis (idx : V ≃ Fin n) (i : V) (v : V → Ties.State)
    (p : Ties.State → Bool) (hp : p ∘ v = sideAt i false) :
    side idx v p = code idx (signedBlock i) := by
  unfold side
  congr 1
  ext x
  simp only [Ties.traceOn,mem_filter,mem_univ,true_and]
  rw [show p (v x) = sideAt i false x from congrFun hp x]
  simp [sideAt,center,mask]

theorem layout_encoded (hF : ringChar F ≠ 2) (idx : V ≃ Fin n)
    {R : List Row} {z w m : ℕ} (h : Layout idx R z w m) :
    Encoded idx z w m (pairs R) (pairs (R.map (large m))) := by
  refine ⟨h.full,h.first.trans (axis idx _ _ _ rfl).symm,
    h.last.trans (axis idx _ _ _ rfl).symm,?_,?_⟩
  · intro T ht
    obtain ⟨i,j,hij,rfl⟩ := (family _).mp ht
    rw [code_and,code_row,code_row]
    exact pairs_mem _ _ _ (h.rows i.1) (h.rows j.1) (row_neq hF idx hij)
  · intro T ht
    obtain ⟨i,j,hij,rfl⟩ := (K_def _).mp ht
    rw [code_and,code_large,code_large,h.full]
    exact pairs_mem _ _ _ (List.mem_map.mpr ⟨_,h.rows i.1,rfl⟩)
      (List.mem_map.mpr ⟨_,h.rows j.1,rfl⟩) ((large_neq _).ne (row_neq hF idx hij))

def line (e : Fin q ≃ F) : Option F → Fin (q+1)
  | none => ⟨q,by omega⟩
  | some x => ⟨(e.symm x).val,by omega⟩

omit [Field F] [Fintype F] [DecidableEq F] in
theorem line_inj (e : Fin q ≃ F) : Function.Injective (line e) := by
  intro x y he
  have h := congrArg Fin.val he
  cases x <;> cases y <;> simp [line] at h ⊢
  · omega
  · omega
  · exact e.symm.injective (Fin.ext h)

def number (e : Fin q ≃ F) (x : V) : Fin (2*(q+1)) :=
  ⟨2*(line e x.1).val + x.2.toNat,by have := (line e x.1).isLt; cases x.2 <;> simp <;> omega⟩

omit [Field F] [DecidableEq F] in
theorem number_bij (e : Fin q ≃ F) : Function.Bijective (number e) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨x,b⟩ ⟨y,c⟩ h
    have he := congrArg Fin.val h
    cases b <;> cases c <;> simp [number] at he ⊢ <;>
      first | exact line_inj e (Fin.ext (by omega)) | omega
  · rw [label_card,Fintype.card_fin,← Fintype.card_congr e,Fintype.card_fin]

noncomputable def numbering (e : Fin q ≃ F) := Equiv.ofBijective (number e) (number_bij e)

def table (t : Fin q → Fin q → ℤ) (i j : Fin (q+1)) : ℤ :=
  if hi : i.val < q then
    if hj : j.val < q then t ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 1
  else if j.val < q then 1 else 0

theorem field_table (e : Fin q ≃ F) (t : Fin q → Fin q → ℤ)
    (he : ∀ i j, quadraticChar F (e i - e j) = t i j) (x y : Option F) :
    quadraticChar F (ev x y) = table t (line e x) (line e y) := by
  cases x <;> cases y <;> simp [ev,coeff,pt,Four.atPoint,table,line,← he,sub_eq_neg_add]

def reflects (t : Fin q → Fin q → ℤ) (R : List Row) : Prop :=
  ∀ i : Fin (q+1), ∀ s : Bool,
    let m := rowBit (R[i.val]?.getD (0,0)) s
    m < 2^(2*(q+1)) ∧ ∀ j : Fin (q+1), ∀ b : Bool,
      m.testBit (2*j.val+b.toNat) = decide (eps b * table t i j = eps s)

theorem reflected (e : Fin q ≃ F) (t : Fin q → Fin q → ℤ)
    (he : ∀ i j, quadraticChar F (e i - e j) = t i j) (R : List Row) (hr : reflects t R)
    (x : Option F) (s : Bool) :
    code (numbering e) (signedBlock (x,s)) =
      rowBit (R[(line e x).val]?.getD (0,0)) s := by
  apply Nat.eq_of_testBit_eq
  intro i
  obtain ⟨hb,hv⟩ := hr (line e x) s
  by_cases hi : i < 2*(q+1)
  · obtain ⟨⟨y,b⟩,hh⟩ := (numbering e).surjective ⟨i,hi⟩
    have hv' : (numbering e (y,b)).val = i := congrArg Fin.val hh
    rw [← hv',Bool.eq_iff_iff,code_mem,show (numbering e (y,b)).val = 2*(line e y).val + b.toNat by rfl,hv (line e y) b,decide_eq_true_eq]
    exact (Blocks.mem _ _ _).trans (by simp [Blocks.val,field_table e t he])
  · rw [high _ _ (by omega),Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]


theorem make_layout [NeZero q] (e : Fin q ≃ F) (t : Fin q → Fin q → ℤ)
    (he : ∀ i j, quadraticChar F (e i - e j) = t i j) (hz : e 0 = 0)
    (R : List Row) (hr : reflects t R) (hl : R.length = q+1)
    (z w m : ℕ) (h₁ : z = (R[0]?.getD (0,0)).1) (h₂ : w = (R[q]?.getD (0,0)).1)
    (hm : m = 2^(2*(q+1)) - 1) : Layout (numbering e) R z w m := by
  have hz' : (line e (some 0)).val = 0 := by
    change (e.symm 0).val = 0
    rw [← hz,e.symm_apply_apply]
    rfl
  refine ⟨hm,?_,?_,?_⟩
  · unfold firstBlock
    rw [reflected e t he R hr,hz']
    exact h₁
  · unfold lastBlock
    rw [reflected e t he R hr]
    exact h₂
  · intro x
    rw [row,reflected e t he R hr,reflected e t he R hr]
    have hv : (line e x).val < R.length := by rw [hl]; exact (line e x).isLt
    rw [List.getElem?_eq_getElem hv]
    exact List.getElem_mem hv

end FP.Uniform.Incidence
