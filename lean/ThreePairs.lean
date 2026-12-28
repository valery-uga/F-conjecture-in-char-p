import ThreeSquares
import ThreeContacts

/-!
The center-pair search. A test remains only for the orbit images passing
the bound on both center heights, the bound by all five cardinalities
and the lookup of the symmetric difference.
-/
noncomputable section
namespace FP.Three
open Descent
open scoped symmDiff

def Active (T : Lookup) (i : I) :=
  repMask i ≠ 0 ∧ ∀ k, 550 < T.h (toggle (rep i) k) + w k - price i

def ordered (i j : I) :=
  price i < price j ∨ price i = price j ∧ repMask i ≤ repMask j

def dim (i : I) := (rep i).card

def need (i j : I) (k : ℕ) :=
  hi k + hi (dim i - k) + hi (dim j - k) + hi (dim i + dim j - k) - (price i + price j)

def target (i j : I) (k : ℕ) := lo (dim i + dim j - 2*k)

/-- Only the full evaluations reached in the innermost loop of check_pairs. -/
structure Pairs (T : Lookup) : Prop where
  tests : ∀ i j, Active T i → Active T j → ordered i j →
    3 * price i < W → price i + 2 * price j < W →
    ∀ g : G, let X := rep i
              let Y := act g (rep j)
              let k := (X ∩ Y).card
              target i j k < need i j k → T.h (X ∆ Y) < need i j k →
              T.h (X ∩ Y) + T.h (X \ Y) + T.h (Y \ X) + T.h (X ∪ Y) -
                (price i + price j) - T.h (X ∆ Y) ≤ 137

theorem active_rep (T : Lookup) {i : I} (n : rep i ≠ ∅)
    (c : Center T.h (rep i)) : Active T i := by
  constructor
  · intro eq
    apply n
    rw [rep, eq]
    ext
    simp [unpack]
  · rw [← T.price_rep]
    exact c

theorem remaining (T : Lookup) (i j : I) (g : G) :
    let X := rep i
    let Y := act g (rep j)
    let k := (X ∩ Y).card
    target i j k ≤ T.h (X ∆ Y) ∧ loss T.h X Y ≤ need i j k - T.h (X ∆ Y) := by
  let X := rep i
  let Y := act g (rep j)
  let k := (X ∩ Y).card
  have nx : (27 : V) ∉ X := exterior_free i
  have ny : (27 : V) ∉ Y := by simp [Y, exterior_free]
  have cx : X.card = dim i := rfl
  have cy : Y.card = dim j := act_card g _
  have a := (T.finite_envelope (X ∩ Y) (by simp [nx])).2
  have b := (T.finite_envelope (X \ Y) (by simp [nx])).2
  have c := (T.finite_envelope (Y \ X) (by simp [ny])).2
  have d := (T.finite_envelope (X ∪ Y) (by simp [nx,ny])).2
  have e := (T.finite_envelope (X ∆ Y) (by simp [Finset.mem_symmDiff,nx,ny])).1
  have sum := Finset.card_union_add_card_inter X Y
  have bx : (X \ Y).card = dim i - k := by
    rw [show X \ Y = X \ (X ∩ Y) by ext; simp]
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, cx]
  have cy' : (Y \ X).card = dim j - k := by
    rw [show Y \ X = Y \ (Y ∩ X) by ext; simp]
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, Finset.inter_comm Y X, cy]
  have du : (X ∪ Y).card = dim i + dim j - k := by unfold k; omega
  have dz : (X ∆ Y).card = dim i + dim j - 2*k := by
    rw [show X ∆ Y = (X ∪ Y) \ (X ∩ Y) by ext; simp [Finset.mem_symmDiff]; tauto]
    rw [Finset.card_sdiff_of_subset (Finset.inter_subset_left.trans Finset.subset_union_left)]
    unfold k
    omega
  rw [bx] at b
  rw [cy'] at c
  rw [du] at d
  rw [dz] at e
  refine ⟨e, ?_⟩
  have hy : T.h Y = price j := (T.invariant _ _).trans (T.price_rep _)
  have hx : T.h X = price i := T.price_rep _
  change loss T.h X Y ≤ need i j k - T.h (X ∆ Y)
  unfold loss need
  change T.h (X ∩ Y) ≤ hi k at a
  omega

namespace Pairs
variable {T : Lookup} (P : Pairs T)
include P

theorem on_reps {i j : I} (a : Active T i) (b : Active T j) (ord : ordered i j)
    (hw : price i + 2 * price j < W) (g : G) :
    loss T.h (rep i) (act g (rep j)) ≤ 137 := by
  let k := (rep i ∩ act g (rep j)).card
  obtain ⟨e, l⟩ := remaining T i j g
  by_cases first : target i j k < need i j k
  · by_cases second : T.h (rep i ∆ act g (rep j)) < need i j k
    · have stop : 3 * price i < W := by unfold ordered at ord; omega
      have z := P.tests i j a b ord stop hw g first second
      unfold loss
      rw [T.invariant g, T.price_rep i, T.price_rep j]
      omega
    · unfold k at second; omega
  · unfold k at first; omega


theorem two_images {i j : I} (a : Active T i) (b : Active T j) (ord : ordered i j)
    (hw : price i + 2 * price j < W) (f g : G) :
    loss T.h (act f (rep i)) (act g (rep j)) ≤ 137 := by
  let Y := (act g (rep j)).map (perm f).symm.toEmbedding
  have eq : act f Y = act g (rep j) := by
    ext x
    simp only [mem_act, Y, Finset.mem_map_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
  have ny : (27 : V) ∉ Y := by
    rw [← act_star f, eq, act_star]
    exact exterior_free j
  obtain ⟨k,hk⟩ := T.representation Y
  rw [finiteSide_eq ny] at hk
  obtain ⟨l,hl⟩ := act_mul f k
  have id : T.index Y = j := by
    have m := T.index_act_rep l (T.index Y)
    rw [hl, hk, eq, T.index_act_rep] at m
    exact m.symm
  rw [id] at hk
  rw [← eq, T.loss_act, ← hk]
  exact P.on_reps a b ord hw k

theorem finite_pairs (X Y : S) (nx : X ≠ ∅) (ny : Y ≠ ∅)
    (fx : (27 : V) ∉ X) (fy : (27 : V) ∉ Y)
    (cx : Center T.h X) (cy : Center T.h Y)
    (le : T.h X ≤ T.h Y) (hw : T.h X + 2 * T.h Y < W) : loss T.h X Y ≤ 137 := by
  obtain ⟨g,hg⟩ := T.representation X
  obtain ⟨f,hf⟩ := T.representation Y
  rw [finiteSide_eq fx] at hg
  rw [finiteSide_eq fy] at hf
  rw [← hg, T.center_act] at cx
  rw [← hf, T.center_act] at cy
  have a : Active T (T.index X) := active_rep T (fun e => nx (by rw [← hg,e]; simp [act])) cx
  have b : Active T (T.index Y) := active_rep T (fun e => ny (by rw [← hf,e]; simp [act])) cy
  rw [← hg, ← hf]
  unfold Lookup.h at le hw
  by_cases ord : ordered (T.index X) (T.index Y)
  · exact P.two_images a b ord hw g f
  · rw [loss_comm]
    unfold ordered at ord
    exact P.two_images b a (by unfold ordered; omega) (by omega) f g

omit P in
private theorem normalize (T : Lookup) (X : S) (n : X ≠ ∅) (u : X ≠ Finset.univ)
    (c : Center T.h X) :
    finiteSide X ≠ ∅ ∧ Center T.h (finiteSide X) ∧ T.h (finiteSide X) = T.h X ∧
    ∀ Z, loss T.h (finiteSide X) Z = loss T.h X Z := by
  unfold finiteSide
  split
  · exact ⟨fun e => u ((Finset.compl_eq_empty_iff X).mp e),
      (T.center_compl X).mpr c, T.symmetry X, T.loss_compl X⟩
  · exact ⟨n,c,rfl,fun _ => rfl⟩

set_option maxRecDepth 4096 in
theorem all_pairs (X Y : S) (nx : X ≠ ∅) (ux : X ≠ Finset.univ) (ny : Y ≠ ∅)
    (uy : Y ≠ Finset.univ) (cx : Center T.h X) (cy : Center T.h Y)
    (le : T.h X ≤ T.h Y) (hw : T.h X + 2 * T.h Y < W) : loss T.h X Y ≤ 137 := by
  obtain ⟨n₁,c₁,e₁,l₁⟩ := normalize T X nx ux cx
  obtain ⟨n₂,c₂,e₂,l₂⟩ := normalize T Y ny uy cy
  rw [← l₁, loss_comm, ← l₂, loss_comm]
  exact P.finite_pairs _ _ n₁ n₂ (finiteSide_omits _) (finiteSide_omits _) c₁ c₂
    (by rw [e₁,e₂]; exact le) (by rw [e₁,e₂]; exact hw)

end Pairs

theorem inputs (T : Lookup) (C : Tests T) (P : Pairs T) : Inputs T.h where
  symm := T.symmetry
  bounds := T.bounds
  lip := C.lipschitz
  squares := ⟨sigma, sigma_nonneg, sigma_total.le, C.squares⟩
  pairs := P.all_pairs

/-- The degree conclusion uses the actual file for every coefficient.
The remaining finite checks concern orbit lookup, edges, elementary squares,
and the pairs reaching the full evaluation after both filters. -/
theorem witness (X : Numerical.Space) (T : Lookup) (C : Tests T) (P : Pairs T)
    (pairs : Fin 54 ≃ Rank.Cubic.F × Bool)
    (geometry : Intersections X (indexedBlock labels pairs)) :
    X.AtDegree (-4248000) :=
  Descent.atDegree X Rank.Cubic.card Rank.Cubic.char3 labels pairs geometry (inputs T C P)
    (singleton_price T) (block_price T)


end FP.Three
