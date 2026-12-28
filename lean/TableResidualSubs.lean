import TableResidualRun
namespace FP.Table.Residual.Tree
open Uniform Ties FP.Table.Prime FP.Table.Count Sq Finset
variable {p : ℕ} [Fact p.Prime]
local notation "V" => Blocks.Label (ZMod p)
local notation "n" => 2*(p+1)
local notation "C" => Packing.code (bits p)

def enum : List ℕ → ℕ → List ℕ
  | [], _ => [0]
  | _::xs, 0 => enum xs 0
  | i::xs, k+1 => enum xs (k+1) ++ (enum xs k).map (fun v => v + 2^i)

def subs (w z k : ℕ) := enum ((List.range w).filter z.testBit) k

theorem counted {X : Mask V} {i : V} (hx : X i) :
    countLabels (minus X (mask {i})) + 1 = countLabels X := by
  have eq : countLabels (mask {i}) = 1 := by rw [mask_count];simp
  rw [←eq]
  simp only [countLabels,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases he : x = i <;> simp [minus,mask,hx,he]

theorem complete (xs : List ℕ) (k : ℕ) (X : Mask V)
    (inside : ∀ x, X x → pos x ∈ xs) (size : countLabels X ≤ k) :
    C X ∈ enum xs k := by
  induction xs generalizing X k with
  | nil =>
    have he : X = (fun _ => false) := by
      funext x
      have hh := inside x
      simp at hh
      exact hh
    rw [he,code_empty]
    simp [enum]
  | cons i xs ih =>
    by_cases h : ∃ x, X x ∧ pos x = i
    · obtain ⟨x,hx,rfl⟩ := h
      have cnt := counted hx
      cases k with
      | zero => omega
      | succ k =>
        rw [enum,List.mem_append]
        refine Or.inr (List.mem_map.mpr ⟨C (minus X (mask {x})),ih _ _ ?_ (by omega),
          erase_code X x hx⟩)
        intro y hy
        have he : X y ∧ y ≠ x := by simpa [minus,mask] using hy
        exact (List.mem_cons.mp (inside y he.1)).resolve_left (pos_inj.ne he.2)
    · have step := ih k X (fun x hx => (List.mem_cons.mp (inside x hx)).resolve_left
          (fun e => h ⟨x,hx,e⟩)) size
      cases k with
      | zero => exact step
      | succ k => rw [enum,List.mem_append]; exact Or.inl step

theorem included {X Z : Mask V} (subz : sub X Z) {k : ℕ} (size : countLabels X ≤ k) :
    C X ∈ subs n (C Z) k := by
  apply complete _ _ X _ size
  exact fun x hx => List.mem_filter.mpr ⟨List.mem_range.mpr (pos_lt x),
    (code_bit Z x).trans (subz x hx)⟩

def flip (w x : ℕ) := (2^w-1) ^^^ x

theorem code_compl (X : Mask V) : C (opposite X) = flip n (C X) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [flip,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
  by_cases hi : i < n
  · obtain ⟨x,rfl⟩ := pos_onto (p:=p) i hi
    simp [code_bit,opposite,hi]
  · simp [above _ (le_of_not_gt hi),hi]

def imageBits (t m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => imageBits t m i + if m.testBit i then 2^atPos t i else 0

theorem image_eq (t m w : ℕ) : imageBits t m w =
    ∑ i ∈ range w, if m.testBit i then 2^atPos t i else 0 := by
  induction w with
  | zero => simp [imageBits]
  | succ w ih => rw [imageBits,ih,sum_range_succ]

variable {d : Data}
theorem permuted (v : d.Verified p) (X : Mask V) (j : Fin d.num) :
    imageBits (d.row j) (C X) d.n = C (move (Data.perm v j) X) := by
  let σ := Data.perm v j
  change _ = ∑ x, Binary.value pos (move σ X) x
  rw [image_eq,←Equiv.sum_comp σ (Binary.value pos (move σ X))]
  symm
  apply sum_bij (fun x _ => pos x)
  · exact fun x _ => mem_range.mpr (v.len ▸ pos_lt x)
  · exact fun _ _ _ _ h => pos_inj h
  · intro i hi
    rw [mem_range,v.len] at hi
    obtain ⟨x,rfl⟩ := pos_onto (p:=p) i hi
    exact ⟨x,mem_univ _,rfl⟩
  · intro x _
    simp only [Binary.value,move,Function.comp_apply,Equiv.symm_apply_apply,code_bit,σ]
    rw [Data.name v j x]

def reaches (d : Data) (z : ℕ) (targets : List ℕ) (tape : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, m::ms =>
      let j := FP.Table.Count.take 16 tape i
      (m == 0 || (decide (j < d.num) && imageBits (d.row j) z d.n == z &&
        targets.contains (imageBits (d.row j) m d.n))) && reaches d z targets tape (i+1) ms

theorem normalize (v : d.Verified p) {Z L : Mask V} {targets : List ℕ}
    {tape i : ℕ} {ms : List ℕ} (hl : C L ∈ ms) (hne : Live L)
    (ok : reaches d (C Z) targets tape i ms) :
    ∃ σ : Perm V, Word Moves.Gen σ ∧ move σ Z = Z ∧ C (move σ L) ∈ targets := by
  induction ms generalizing i with
  | nil => simp at hl
  | cons m ms ih =>
    rw [reaches] at ok
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp ok
    rcases List.mem_cons.mp hl with he|he
    · subst m
      have nz : C L ≠ 0 := by
        intro he
        have hh := (bits p).unique (he.trans code_empty.symm)
        obtain ⟨x,hx⟩ := hne
        rw [hh] at hx
        contradiction
      simp [nz] at a
      let j : Fin d.num := ⟨_,a.1.1⟩
      refine ⟨_,Data.word v j,(bits p).unique ((permuted v Z j).symm.trans a.1.2),?_⟩
      rw [←permuted v L j]
      exact a.2
    · exact ih he b

end FP.Table.Residual.Tree
