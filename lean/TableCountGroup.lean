import TablePrime
import TableCountCalc

/-! A finite certificate for the signed permutation group. A row consists
of 5-bit images. Closure and reachability are both checked, including a
strictly decreasing depth for the parent of every non-identity row. -/
namespace FP.Table.Count
open Uniform Ties Moves FP.Table.Prime Finset

theorem digit (x y n : ℕ) : comp x y n < 2^(5*n) := by
  induction n with
  | zero => simp [comp]
  | succ n ih =>
    have ht : atPos y (atPos x n) < 32 := Nat.mod_lt _ (by decide)
    rw [comp,Nat.shiftLeft_eq,Nat.mul_succ,pow_add,show 2^5 = 32 by decide]
    have he := Nat.mul_le_mul_right (2^(5*n)) (show atPos y (atPos x n)+1 ≤ 32 from ht)
    rw [Nat.add_mul,one_mul,Nat.mul_comm 32] at he
    omega

theorem comp_at (x y n i : ℕ) (hi : i < n) :
    atPos (comp x y n) i = atPos y (atPos x i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i = n
    · subst i
      have he : take 5 y (take 5 x n) < 2^5 := Nat.mod_lt _ (by decide)
      rw [comp,atPos,take,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,
        Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt (digit _ _ _),
        zero_add,Nat.mod_eq_of_lt he]
    have hlt : i < n := by omega
    have low : comp x y (n+1) % 2^(5*n) = comp x y n := by
      rw [comp,Nat.shiftLeft_eq,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (digit _ _ _)]
    rw [←ih hlt]
    have he (a : ℕ) : atPos (a % 2^(5*n)) i = atPos a i := by
      rw [atPos,take,take,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
        show 5*n = 5*i + 5*(n-i) from by omega,pow_add,Nat.mod_mul_right_div_self,
        Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega))]
    rw [←he (comp x y (n+1)),low]

variable {p : ℕ} [Fact p.Prime]
local notation "V" => Blocks.Label (ZMod p)

def Names (e : ℕ) (σ : Perm V) := ∀ x, atPos e (pos x) = pos (σ x)

theorem pos_lt (x : V) : pos x < 2*(p+1) := by
  have ht : direction x.1 ≤ p := by
    cases x.1
    · exact le_rfl
    · exact (ZMod.val_lt _).le
  unfold pos
  cases x.2 <;> simp <;> omega

theorem pos_onto (i : ℕ) (hi : i < 2*(p+1)) : ∃ x : V, pos x = i := by
  have h : ∃ z : Option (ZMod p), direction z = i/2 := by
    by_cases he : i/2 = p
    · exact ⟨none,he.symm⟩
    exact ⟨some (i/2 : ℕ),by
      rw [direction,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]⟩
  obtain ⟨z,hz⟩ := h
  by_cases he : i%2 = 0
  · exact ⟨(z,true),by simp [pos,hz]; omega⟩
  · exact ⟨(z,false),by simp [pos,hz]; omega⟩

theorem Names.unique {e : ℕ} {σ τ : Perm V} (hs : Names e σ) (ht : Names e τ) : σ = τ :=
  Equiv.ext fun x => pos_inj ((hs x).symm.trans (ht x))

theorem Names.comp {e f n : ℕ} {σ τ : Perm V} (hs : Names e σ) (ht : Names f τ)
    (hn : n = 2*(p+1)) : Names (Count.comp e f n) (σ.trans τ) := by
  intro x
  rw [comp_at _ _ _ _ (hn ▸ pos_lt x),hs,ht]
  rfl

namespace Data

structure Verified (d : Data) (p : ℕ) [Fact p.Prime] : Prop where
  len : d.n = 2*(p+1)
  pos_num : 0 < d.num
  pos_rows : 0 < d.rows
  strict : d.strict = true
  cert : d.confirm 0 d.num [] d.tally
  bound : d.row 0 < 2^(5*d.n)
  root : Names (d.row 0) (Equiv.refl (Blocks.Label (ZMod p)))
  base : ∀ j < 4, ∃ σ : Perm (Blocks.Label (ZMod p)), Gen σ ∧ Names (d.gen j) σ
  gen : ∀ σ : Perm (Blocks.Label (ZMod p)), Gen σ →
    ∃ i < d.num, Names (d.row i) σ

variable {d : Data} (v : d.Verified p)
include v

theorem pass {i : ℕ} (hi : i < d.num) : d.grp i = true ∧ d.least i = true := by
  have h := List.all_eq_true.mp v.cert.1 i (by simp [List.mem_range',hi])
  exact Bool.and_eq_true_iff.mp h

theorem edge_ok {i j : ℕ} (hi : i < d.num) (hj : j < 4) :
    d.edge i j < d.num ∧ comp (d.row i) (d.gen j) d.n = d.row (d.edge i j) := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (pass v hi).1).2 j (List.mem_range.mpr hj)
  simpa only [chkEdge,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using h

theorem back {i : ℕ} (hi : i < d.num) (hn : i ≠ 0) :
    d.row i < d.row (i-1) ∧ ∃ k < d.num, ∃ j < 4, d.depth k < d.depth i ∧ d.edge k j = i := by
  have h := (Bool.and_eq_true_iff.mp (pass v hi).1).1
  simp only [hn,decide_false,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,
    chkParent,beq_iff_eq] at h
  exact ⟨h.1,_,h.2.1.1.1,_,h.2.1.1.2,h.2.1.2,h.2.2⟩

theorem row_ne {i j : ℕ} (hi : i < d.num) (hj : j < d.num) (he : d.row i = d.row j) : i = j := by
  have step {a b : ℕ} (h : a < b) (hb : b < d.num) : d.row b < d.row a := by
    induction b with
    | zero => omega
    | succ b ih =>
      have hw := (back v hb (by omega)).1
      rw [Nat.add_sub_cancel] at hw
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|hlt
      · exact hw
      exact hw.trans (ih hlt (by omega))
  rcases lt_trichotomy i j with h|h|h
  · exact ((step h hj).ne he.symm).elim
  · exact h
  · exact ((step h hi).ne he).elim

theorem reach {i : ℕ} (hi : i < d.num) :
    ∃ σ : Perm V, Word Gen σ ∧ Names (d.row i) σ := by
  induction i using WellFounded.induction (measure d.depth).wf with
  | h i ih =>
    by_cases hn : i = 0
    · subst i; exact ⟨_,Word.empty,v.root⟩
    obtain ⟨_,k,hk,j,hj,hl,he⟩ := back v hi hn
    obtain ⟨σ,hw,hs⟩ := ih k hl hk
    obtain ⟨τ,hg,ht⟩ := v.base j hj
    exact ⟨_,hw.next hg,by rw [←he,←(edge_ok v hk hj).2];exact hs.comp ht v.len⟩

noncomputable def perm (i : Fin d.num) : Perm V := (reach v i.isLt).choose
theorem word (i : Fin d.num) : Word Gen (perm v i) := (reach v i.isLt).choose_spec.1
theorem name (i : Fin d.num) : Names (d.row i) (perm v i) := (reach v i.isLt).choose_spec.2

theorem row_lt (i : Fin d.num) : d.row i < 2^(5*d.n) := by
  by_cases h : i.val = 0
  · rw [h];exact v.bound
  obtain ⟨_,k,hk,j,hj,_,he⟩ := back v i.isLt h
  rw [←he,←(edge_ok v hk hj).2]
  exact digit _ _ _

omit v in
theorem pack_eq {a b n : ℕ} (ha : a < 2^(5*n)) (hb : b < 2^(5*n))
    (h : ∀ i < n, atPos a i = atPos b i) : a = b := by
  have step (x i : ℕ) : x % 2^(5*(i+1)) = x % 2^(5*i) + 2^(5*i) * atPos x i := by
    rw [Nat.mul_succ,pow_add]
    have hm := Nat.mod_add_div (x % (2^(5*i)*2^5)) (2^(5*i))
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),Nat.mod_mul_right_div_self] at hm
    rw [atPos,take,Nat.shiftRight_eq_div_pow]
    exact hm.symm
  have eq (i : ℕ) (hi : i ≤ n) : a % 2^(5*i) = b % 2^(5*i) := by
    induction i with
    | zero => simp [Nat.mod_one]
    | succ i ih => rw [step,step,ih (by omega),h _ hi]
  simpa only [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using eq n le_rfl

theorem perm_inj : Function.Injective (perm v) := by
  intro i j he
  apply Fin.ext
  apply row_ne v i.isLt j.isLt
  apply pack_eq (row_lt v i) (row_lt v j)
  intro k hk
  obtain ⟨x,rfl⟩ := pos_onto k (v.len ▸ hk : k < 2*(p+1))
  rw [name v i,name v j,he]

theorem closed (a b : Fin d.num) : ∃ c, perm v c = (perm v a).trans (perm v b) := by
  suffices ∀ i (hi : i < d.num), ∃ c,
      perm v c = (perm v a).trans (perm v ⟨i,hi⟩) from this _ b.isLt
  intro i
  induction i using WellFounded.induction (measure d.depth).wf with
  | h i ih =>
    intro hi
    by_cases hn : i = 0
    · subst i
      rw [(name v ⟨0,hi⟩).unique v.root]
      exact ⟨a,rfl⟩
    obtain ⟨_,k,hk,j,hj,hl,he⟩ := back v hi hn
    obtain ⟨l,hl'⟩ := ih k hl hk
    obtain ⟨τ,_,ht⟩ := v.base j hj
    have next (u : Fin d.num) : perm v ⟨d.edge u j,(edge_ok v u.isLt hj).1⟩ =
        (perm v u).trans τ := by
      apply (name v _).unique
      dsimp only
      rw [←(edge_ok v u.isLt hj).2]
      exact (name v u).comp ht v.len
    have ht' : perm v ⟨i,hi⟩ = (perm v ⟨k,hk⟩).trans τ := by
      subst i; exact next ⟨k,hk⟩
    refine ⟨_,(next l).trans ?_⟩
    rw [hl',ht']
    rfl

theorem full_group {σ : Perm V} (hw : Word Gen σ) : ∃ i, perm v i = σ := by
  induction hw with
  | empty => exact ⟨⟨0,v.pos_num⟩,(name v _).unique v.root⟩
  | next _ hg ih =>
    obtain ⟨i,rfl⟩ := ih
    obtain ⟨j,hj,hn⟩ := v.gen _ hg
    rw [←(name v ⟨j,hj⟩).unique hn]
    exact closed v i _
end Data
end FP.Table.Count
