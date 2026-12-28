import TableCritical
import TableSquaresCode
import TableRepLookup

namespace FP.Table.Residual
open Uniform Ties Blocks FP.Table.Count Moves FP.Table.Prime
variable {p : ℕ} [Fact p.Prime]
local notation "V" => Label (ZMod p)

omit [Fact p.Prime] in
theorem move_critical {X : Mask V} {σ : Perm V} {H : Mask V → ℤ} {M : ℤ}
    (hm : ∀ Y, H (move σ Y) = H Y) (cr : Critical H M X) :
    Critical H M (move σ X) := by
  intro x
  obtain ⟨y,rfl⟩ := σ.surjective x
  have eq : minus (move σ X) (mask {σ y}) = move σ (minus X (mask {y})) := by
    funext z
    obtain ⟨a,rfl⟩ := σ.surjective z
    simp [minus,move,mask]
  rw [eq,hm,hm]
  intro hy
  exact cr y (by simpa [move] using hy)

def prune (d : Data) (f : ℕ → ℤ) (M : ℤ) (limit : ℕ)
    (keep : List (ℕ × ℕ)) (w : ℕ × ℕ) :=
  let x := RepHeight.code d.plane w.1 d.n
  let k := readBits w.1 (columns d d.n)
  keep.contains (x,k) ||
    (decide (x < limit) && (decide (f x + M ≤ M * (k : ℤ)) ||
      (decide (w.2 < d.n) && x.testBit w.2 && decide (f (x-2^w.2) + M ≤ f x))))

def Classified (p : ℕ) [Fact p.Prime] (U : Mask (Label (ZMod p)))
    (keep : List (ℕ × ℕ)) :=
  ∃ σ, Word Gen σ ∧ ((bits p).code (move σ U),countLabels U) ∈ keep

theorem classify {d : Data} (v : d.Verified p)
    {f : ℕ → ℤ} {e : Metric V} {t : Metric.Correction V}
    {limit : ℕ} (fast : ∀ X, (bits p).code X < limit → f ((bits p).code X) = e.h t X)
    (inv : ∀ σ, Word Gen σ → ∀ X, e.h t (move σ X) = e.h t X)
    {keep : List (ℕ × ℕ)} {rows : List (ℕ × ℕ)}
    (tests : rows.all (prune d f t.M limit keep) = true)
    {U : Mask V} (ord : e.Ordinary U) (cr : Critical (e.h t) t.M U)
    (cv : ∃ σ : Perm V, Word Gen σ ∧ ∃ i : Fin d.rows, i.val ∈ rows.map Prod.fst ∧
      move σ U = Data.rep d i) : Classified p U keep := by
  obtain ⟨σ,hw,i,hi,hx⟩ := cv
  obtain ⟨⟨j,k⟩,hm,he⟩ := List.mem_map.mp hi
  change j = i.val at he
  subst j
  have ok := List.all_eq_true.mp tests _ hm
  have cnt := move_size σ U
  rw [hx,population v] at cnt
  have code : (bits p).code (move σ U) = d.value i := by rw [hx,Data.rep_code v]
  simp only [prune,RepHeight.code_eq,← code,cnt,Bool.or_eq_true,Bool.and_eq_true,
    List.contains_iff_mem,decide_eq_true_eq] at ok
  rcases ok with yes|⟨hb,hh⟩
  · exact ⟨σ,hw,yes⟩
  have h₁ := fast _ hb
  rcases hh with hh|⟨⟨hk,ht⟩,hle⟩
  · rw [h₁,inv σ hw,Metric.h,ord] at hh
    have := t.hi U
    have := t.positive
    omega
  · rw [v.len] at hk
    obtain ⟨x,rfl⟩ := pos_onto (p:=p) k hk
    rw [Sq.code_bit] at ht
    have hh := move_critical (inv σ hw) cr x ht
    have er := Sq.erase_code _ _ ht
    have h₂ := fast (minus (move σ U) (mask {x})) (lt_of_le_of_lt ((Nat.le_add_right _ _).trans er.le) hb)
    rw [←h₁,←h₂] at hh
    rw [show (bits p).code (move σ U) - 2^pos x = (bits p).code (minus (move σ U) (mask {x}))
      from by omega] at hle
    omega

end FP.Table.Residual
