import TableLoopPrime
import TableLoopCorners

/-!
# The endpoint test for the two digit tables

The largest increments for each normalized pair of centers are
sufficient as soon as the elementary squares have been checked.
The empty-set height is proved directly from the first digits.
-/
namespace FP.Table.Prime
open Ties Uniform Blocks Moves Final Digits Lookup Loop Loop.Global

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "V" => Label F

theorem height_empty (o : Packing V) (hb : FirstBits o)
    (hF : ringChar F ≠ 2) (hq : 7 ≤ Fintype.card F)
    (M : ℤ) (coeff : ℕ → ℤ) (hm : 0 < M) (lo : ∀ i, 0 ≤ coeff i)
    (hi : ∀ i, 3 * coeff i ≤ M) (h0 : ∀ i : Fin 4, coeff i.val = 0) :
    (Odd.metric hF hq).h (correction o Gen M coeff hm lo hi) (fun _ => false) = 0 := by
  have he : (fun _ : V => false) = mask ∅ := by funext; simp [mask]
  have hg : (correction o Gen M coeff hm lo hi).g (mask ∅) = 0 :=
    h0 ⟨_,rank_low o hF hb (by rw [first_empty];decide)⟩
  rw [he,Metric.h,Metric.small _ _ (by rw [mask_count];simp),mask_count,hg]
  simp

section
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local notation "S" => system (ZMod 11)
private theorem enough11 : 7 ≤ Fintype.card (ZMod 11) := by rw [order11];decide
local notation "hh" => Metric.h (Odd.metric odd11 enough11) (table11 (bits 11))

theorem corners11
    (steps : ∀ X, (Leader (bits 11) Gen X ∨ Leader (bits 11) Gen (opposite X)) →
      Loop.Global.Squares hh X)
    (top : ∀ i j l, Endpoints hh ((S).N i) ((S).P j l)) :
    ∀ i j l, Separated hh ((S).N i) ((S).P j l) :=
  corners (Moves.symmetry odd11 (by rw [order11];decide)
    (invariant (bits 11) Gen 36 coeff11 (by decide) lo11 hi11)) steps
    (height_empty _ initial _ _ _ _ _ _ _ first11) top
end

section
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local notation "S" => system (ZMod 13)
private theorem enough13 : 7 ≤ Fintype.card (ZMod 13) := by rw [order13];decide
local notation "hh" => Metric.h (Odd.metric odd13 enough13) (table13 (bits 13))

theorem corners13
    (steps : ∀ X, (Leader (bits 13) Gen X ∨ Leader (bits 13) Gen (opposite X)) →
      Loop.Global.Squares hh X)
    (top : ∀ i j l, Endpoints hh ((S).N i) ((S).P j l)) :
    ∀ i j l, Separated hh ((S).N i) ((S).P j l) :=
  corners (Moves.symmetry odd13 (by rw [order13];decide)
    (invariant (bits 13) Gen 18 coeff13 (by decide) lo13 hi13)) steps
    (height_empty _ initial _ _ _ _ _ _ _ first13) top
end

#print axioms corners11
#print axioms corners13
end FP.Table.Prime
