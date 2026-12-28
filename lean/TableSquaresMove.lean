import TableSquaresCode

/-! A wire is a list of exchanges of two label positions. The exchange
moves bits of a truth table by the difference of the corresponding powers
of two. The inversion network complements all labels. -/
namespace FP.Table.Sq
open Uniform Ties FP.Table.Prime FP.Table.Count Finset

variable {p : ℕ} [Fact p.Prime]
local notation "V" => Blocks.Label (ZMod p)
local notation "w" => 2*(p+1)
local notation "C" => Packing.code (bits p)

omit [Fact p.Prime] in
theorem swap_eq (X : Mask V) (a b : V) (h : a ≠ b) :
    move (Equiv.swap a b) X = edit (edit X a (X b)) b (X a) := by
  funext y
  by_cases ha : y = a
  · subst y; simp [move,edit,h]
  by_cases hb : y = b
  · subst y; simp [move,edit]
  simp [move,edit,ha,hb,Equiv.swap_apply_of_ne_of_ne ha hb]

theorem trans_bit (x : ℕ) (X : Mask V) (a b : V) (h : pos a < pos b) :
    (trans (w) x (pos a,pos b)).testBit (C X) = x.testBit (C (move (Equiv.swap a b) X)) := by
  have hn : a ≠ b := fun he => h.ne (congrArg pos he)
  have ha := code_edit X a (X b)
  have hb := code_edit (edit X a (X b)) b (X a)
  rw [show edit X a (X b) b = X b from by simp [edit,hn.symm]] at hb
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) h.le
  rw [swap_eq X a b hn]
  simp only [trans,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,
    lane_bit (pos_lt a) (code_lt X),lane_bit (pos_lt b) (code_lt X),
    full_bit (code_lt X),code_bit,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  cases hx : X a <;> cases hy : X b <;> simp [hx,hy] at ha hb ⊢
  all_goals first
    | exact congrArg x.testBit (by omega)
    | rw [decide_eq_true (by omega),Bool.true_and];exact congrArg x.testBit (by omega)

theorem invert_bit (x : ℕ) (X : Mask V) (a : V) :
    (invert (w) x (pos a)).testBit (C X) = x.testBit (C (edit X a (!X a))) := by
  have ha := code_edit X a (!X a)
  simp only [invert,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,
    lane_bit (pos_lt a) (code_lt X),full_bit (code_lt X),code_bit,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  cases hx : X a <;> simp [hx] at ha ⊢
  all_goals first
    | exact congrArg x.testBit (by omega)
    | rw [decide_eq_true (by omega),Bool.true_and];exact congrArg x.testBit (by omega)

def relabel (s : ℕ × ℕ) (j : ℕ) : ℕ :=
  if j = s.1 then s.2 else if j = s.2 then s.1 else j
def target (ops : List (ℕ × ℕ)) (i : ℕ) := ops.foldr relabel i

noncomputable def applyOps (p : ℕ) [Fact p.Prime] :
    List (ℕ × ℕ) → Perm (Blocks.Label (ZMod p))
| [] => Equiv.refl _
| t :: ts => (applyOps p ts).trans (Equiv.swap (atIndex p t.1) (atIndex p t.2))

def valid (width : ℕ) (ops : List (ℕ × ℕ)) :=
  ops.all fun t => decide (t.1 < t.2 ∧ t.2 < width)

theorem apply_pos (ops : List (ℕ × ℕ)) (h : valid (w) ops) (i : V) :
    pos (applyOps p ops i) = target ops (pos i) := by
  induction ops with
  | nil => rfl
  | cons t ts ih =>
    have hv : (t.1 < t.2 ∧ t.2 < (w)) ∧ valid (w) ts := by
      simpa only [valid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] using h
    have ha := pos_atIndex (p := p) (hv.1.1.trans hv.1.2)
    have hb := pos_atIndex (p := p) hv.1.2
    rw [applyOps,Equiv.trans_apply,target,List.foldr_cons]
    change _ = relabel t (target ts (pos i))
    rw [←ih hv.2]
    by_cases h₁ : applyOps p ts i = atIndex p t.1
    · rw [h₁,Equiv.swap_apply_left,ha,hb,relabel,if_pos rfl]
    have hn : pos (applyOps p ts i) ≠ t.1 := by rwa [←ha,Ne, pos_inj.eq_iff]
    by_cases h₂ : applyOps p ts i = atIndex p t.2
    · rw [relabel,if_neg hn,h₂,Equiv.swap_apply_right,ha,hb,if_pos rfl]
    have hm : pos (applyOps p ts i) ≠ t.2 := by rwa [←hb,Ne, pos_inj.eq_iff]
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂,relabel,if_neg hn,if_neg hm]

theorem wire_bit (ops : List (ℕ × ℕ)) (h : valid (w) ops) (x : ℕ) (X : Mask V) :
    (wire (w) x ops).testBit (C X) = x.testBit (C (move (applyOps p ops) X)) := by
  induction ops generalizing x with
  | nil => rfl
  | cons t ts ih =>
    have hv : (t.1 < t.2 ∧ t.2 < (w)) ∧ valid (w) ts := by
      simpa only [valid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] using h
    have ha := pos_atIndex (p := p) (hv.1.1.trans hv.1.2)
    have hb := pos_atIndex (p := p) hv.1.2
    change (wire (w) (trans (w) x t) ts).testBit _ = _
    rw [ih hv.2,applyOps,move_trans]
    have ht := trans_bit x (move (applyOps p ts) X) (atIndex p t.1) (atIndex p t.2)
      (by rw [ha,hb];exact hv.1.1)
    rw [ha,hb] at ht
    exact ht

def flipList (ops : List ℕ) (X : Mask V) :=
  fun i => if pos i ∈ ops then !X i else X i

theorem flip_bit (ops : List ℕ) (hl : ∀ k ∈ ops, k < (w)) (hd : ops.Nodup)
    (x : ℕ) (X : Mask V) :
    (ops.foldl (invert (w)) x).testBit (C X) = x.testBit (C (flipList ops X)) := by
  induction ops generalizing x with
  | nil => rw [show flipList [] X = X from by funext; simp [flipList]]; rfl
  | cons a l ih =>
    obtain ⟨hna,hd⟩ := List.nodup_cons.mp hd
    have ha := pos_atIndex (p := p) (hl a (by simp))
    have ht := invert_bit x (flipList l X) (atIndex p a)
    rw [ha] at ht
    rw [List.foldl_cons,ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)) hd,ht]
    congr 2
    funext i
    by_cases he : i = atIndex p a
    · subst i
      simp [edit,flipList,ha,hna]
    have hn : pos i ≠ a := by rwa [←ha,Ne,pos_inj.eq_iff]
    simp [edit,flipList,he,hn]

theorem bar_bit (x : ℕ) (X : Mask V) :
    (bar (w) x).testBit (C X) = x.testBit (C (opposite X)) := by
  rw [bar,flip_bit _ (fun _ h => List.mem_range.mp h) List.nodup_range]
  have he : flipList (List.range (w)) X = opposite X := by funext i; simp [flipList,pos_lt,opposite]
  rw [he]

theorem wire_height (ops : List (ℕ × ℕ)) (h : valid (w) ops) (ps : List ℕ)
    (hw : ps.map (fun x => wire (w) x ops) = ps) (X : Mask V) :
    readHeight ps (move (applyOps p ops) X) = readHeight ps X := by
  have ht := read_map ps _ _ _ (fun x => wire_bit ops h x X)
  rw [hw] at ht
  exact congrArg (fun n : ℕ => (n : ℤ)) ht.symm

theorem bar_height (ps : List ℕ) (hw : ps.map (bar (w)) = ps) (X : Mask V) :
    readHeight ps (opposite X) = readHeight ps X := by
  have ht := read_map ps _ _ _ (fun x => bar_bit x X)
  rw [hw] at ht
  exact congrArg (fun n : ℕ => (n : ℤ)) ht.symm
end FP.Table.Sq
