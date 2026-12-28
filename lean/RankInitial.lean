import RankCoordinates

noncomputable section
namespace FP.Rank

open Polynomial Module

variable {K : Type*} [Field K]

structure Covers (S : Submodule K (Raw K)) : Prop where
  ordinary : ∀ (g : K → K) (t : ℕ), t < 13 → (fun r => g (label r) * time r ^ t) ∈ S
  directions : ∀ (f : K → K → K) (m : ℕ), m ∈ [0,25,23] →
    (fun r => f (time r) (sign r) * gap r ^ m) ∈ S

variable [Fintype K]

theorem all_functions (size : Fintype.card K = 27)
    {S : Submodule K (Raw K)} (a b : Raw K)
    (m : ∀ k < 27, (fun r => (a r)^k * b r) ∈ S) (g : K → K) :
    (fun r => g (a r) * b r) ∈ S := by
  classical
  let q := Lagrange.interpolate Finset.univ id g
  have nq : q.natDegree < 27 := by
    by_cases h : q = 0
    · rw [h]; simp
    apply (natDegree_lt_iff_degree_lt h).mpr
    have deg := Lagrange.degree_interpolate_lt (s := Finset.univ) g
      (Function.injective_id.injOn)
    rw [Finset.card_univ, size] at deg
    exact deg
  have ev (x : K) : q.eval x = g x :=
    Lagrange.eval_interpolate_at_node g (Function.injective_id.injOn) (Finset.mem_univ x)
  have eq : (fun r => g (a r) * b r) =
      ∑ k ∈ Finset.range 27, q.coeff k • (fun r => (a r)^k * b r) := by
    ext r
    rw [← ev, eval_eq_sum_range' nq, Finset.sum_mul, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [eq]
  exact S.sum_mem fun k hk => S.smul_mem _ (m k (Finset.mem_range.mp hk))

theorem initial_covers (p : (3 : K) = 0) (size : Fintype.card K = 27)
    (S : Submodule K (Raw K)) : assembled K initial 26 ≤ S ↔ Covers S := by
  rw [initial_le p size]
  constructor
  · rintro ⟨a, b⟩
    constructor
    · intro g t ht
      exact all_functions size label (fun r => time r ^ t) (fun k hk => a k hk t ht) g
    · intro f m hm
      have m0 : m ∈ [0,13,25,12,23,10] := by
        simp only [List.mem_cons, List.not_mem_nil] at *
        tauto
      have m1 : (13 + m) % 26 ∈ [0,13,25,12,23,10] := by
        simp at hm
        rcases hm with rfl | rfl | rfl <;> decide
      let g (z : K) := -(f z 1 + f z (-1))
      let h (z : K) := -(f z 1 - f z (-1))
      have lo := all_functions size time (fun r => gap r ^ m) (fun k hk => b k hk m m0) g
      have hi := all_functions size time (fun r => gap r ^ ((13+m)%26))
        (fun k hk => b k hk _ m1) h
      have e (r : Point K) : f (time r) (sign r) = g (time r) + h (time r) * sign r := by
        unfold g h
        rcases signed size r with hs | hs
        · rw [hs]; linear_combination f (time r) 1 * p
        · rw [hs]; linear_combination f (time r) (-1) * p
      convert S.add_mem lo hi using 1
      ext r
      rw [Pi.add_apply, e, gap_mod size, sign, pow_add]
      ring
  · intro h
    refine ⟨fun k _ t ht => h.ordinary (fun x => x^k) t ht, ?_⟩
    intro k _ m hm
    have lo (l : ℕ) (hl : l ∈ [0,25,23]) :
        (fun r => time r ^ k * gap r ^ l) ∈ S :=
      h.directions (fun x _ => x^k) l hl
    have hi (l : ℕ) (hl : l ∈ [0,25,23]) :
        (fun r => time r ^ k * gap r ^ ((13+l)%26)) ∈ S := by
      convert h.directions (fun x y => x^k * y) l hl using 1
      ext r
      rw [gap_mod size, sign, pow_add, mul_assoc]
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact lo 0 (by decide)
    · exact hi 0 (by decide)
    · exact lo 25 (by decide)
    · exact hi 25 (by decide)
    · exact lo 23 (by decide)
    · exact hi 23 (by decide)

variable [DecidableEq K]

/-- One ordinary polynomial coordinate of one of the 27 finite labels. -/
def ordinary (i : K) (t : ℕ) : Raw K :=
  fun r => if label r = i then time r ^ t else 0

/-- The three directions on a single block are given by m = 0, 25, 23. -/
def direction (z b : K) (m : ℕ) : Raw K :=
  fun r => if time r = z ∧ sign r = b then gap r ^ m else 0

omit [Fintype K] in
inductive First : Raw K → Prop
| sectionCol (i : K) (t : ℕ) (lt : t < 13) : First (ordinary i t)
| blockCol (z b : K) (hb : b = 1 ∨ b = -1) (m : ℕ) (hm : m ∈ [0,25,23]) :
    First (direction z b m)

def firstSpace (K : Type*) [Field K] [DecidableEq K] : Submodule K (Raw K) :=
  Submodule.span K {f | First f}

theorem covers_iff (size : Fintype.card K = 27)
    (S : Submodule K (Raw K)) : firstSpace K ≤ S ↔ Covers S := by
  rw [firstSpace, Submodule.span_le]
  constructor
  · intro h
    constructor
    · intro g t ht
      have eq : (fun r => g (label r) * time r ^ t) =
          ∑ i, g i • ordinary i t := by
        ext r
        rw [Finset.sum_apply]
        simp [ordinary]
      rw [eq]
      exact S.sum_mem (fun i _ => S.smul_mem _ (h (First.sectionCol i t ht)))
    · intro f m hm
      have eq : (fun r => f (time r) (sign r) * gap r ^ m) =
          ∑ z, ∑ b, f z b • direction z b m := by
        ext r
        rw [Finset.sum_apply]
        simp [direction, ite_and]
      rw [eq]
      apply S.sum_mem
      intro z _
      apply S.sum_mem
      intro b _
      apply S.smul_mem
      by_cases sb : b = 1 ∨ b = -1
      · exact h (First.blockCol z b sb m hm)
      have off : direction z b m = 0 := by
        ext r
        have ne : sign r ≠ b := by rintro rfl; exact sb (signed size r)
        simp [direction, ne]
      rw [off]
      exact S.zero_mem
  · intro h v hv
    change v ∈ S
    cases hv with
    | sectionCol i t lt =>
      convert h.ordinary (fun x => if x = i then 1 else 0) t lt using 1
      ext r
      simp [ordinary]
    | blockCol z b _ m hm =>
      convert h.directions (fun x y => if x = z ∧ y = b then 1 else 0) m hm using 1
      ext r
      simp [direction]

theorem first_eq (p : (3 : K) = 0) (size : Fintype.card K = 27) :
    firstSpace K = assembled K initial 26 := by
  apply le_antisymm
  · exact (covers_iff size _).mpr ((initial_covers p size _).mp le_rfl)
  · exact (initial_covers p size _).mpr ((covers_iff size _).mp le_rfl)

end FP.Rank
