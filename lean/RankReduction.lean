import RankError
import RankExtras

/-!
The arbitrary choices of representatives in the lift change the reduced
error only by ordinary sections and the denominator directions.
-/
noncomputable section
namespace FP.Rank

variable {K O : Type*} [Field K] [CommRing O]

private theorem ninth (p : (3 : K) = 0) (x y : K) :
    x^9 - y^9 = (x-y)^9 := by
  have cube (a b : K) : a^3-b^3 = (a-b)^3 := by linear_combination (a^2*b-a*b^2) * p
  rw [show (9 : ℕ) = 3 * 3 by decide, pow_mul, pow_mul, pow_mul, cube, cube]

def reducedTerm (r : Point K) (c : K) :=
  ((time r)^9 * (label r)^9 * (gap r)^9 + c) * ((gap r)^9)^36 +
    (time r * label r * gap r) * ((gap r)^9)^30

variable [Fintype K]

theorem simplify_term (size : Fintype.card K = 27) (p : (3 : K) = 0)
    (r : Point K) (c : K) :
    reducedTerm r c = simplifiedError K r + c * (gap r)^12 := by
  have first : (time r)^9 * (label r)^9 * (gap r)^9 * ((gap r)^9)^36 =
      (gap r)^13 * (r.1^18 - r.1^9) := by
    have e : (time r)^9 * (label r)^9 * (gap r)^9 * ((gap r)^9)^36 =
        (gap r)^351 * (r.1 * (r.1 - 1))^9 := by
      rw [time, label, mul_pow r.1, mul_pow (r.1 - 1), mul_pow r.1]
      ring
    rw [e, ← gap_mod size r 351,
      show r.1 * (r.1 - 1) = r.1^2-r.1 by ring, ← ninth p, ← pow_mul]
  have second : (time r * label r * gap r) * ((gap r)^9)^30 =
      (gap r)^13 * (r.1^2-r.1) := by
    rw [show (time r * label r * gap r) * ((gap r)^9)^30 =
        (gap r)^273 * (r.1^2-r.1) by unfold time label; ring, ← gap_mod size r 273]
  have third : ((gap r)^9)^36 = (gap r)^12 := by
    rw [← pow_mul, ← gap_mod size r (9*36)]
  rw [reducedTerm, add_mul, first, second, third, simplifiedError]
  ring

private theorem sign_power (size : Fintype.card K = 27) (r : Point K) :
    ((gap r)^9)^13 = sign r := by
  rw [← pow_mul, ← gap_mod size r (9*13)]
  rfl

theorem raw_formula (A : Lift K O) (size : Fintype.card K = 27) (p : (3 : K) = 0)
    {err : Raw K} (h : IsError A err) (a b : K → O)
    (ha : ∀ x, A.lift x - (A.lift (x^9))^3 = 3 * a x)
    (hb : ∀ s, s = 1 ∨ s = -1 → (A.lift s)^3 - A.lift s = 3 * b s)
    (r : Point K) :
    err r = simplifiedError K r + (A.red (a (time r)) - A.red (a (label r))) * (gap r)^12 +
      A.red (b (sign r)) := by
  let X := A.lift ((time r)^9)
  let Y := A.lift ((label r)^9)
  let x := A.lift (time r)
  let y := A.lift (label r)
  let R := (X*Y*(X-Y) + a (time r) - a (label r))*(X-Y)^36 + (x*y*(x-y))*(X-Y)^30
  have xy : A.red (X-Y) = (gap r)^9 := by
    rw [map_sub, show A.red X = _ from A.section_eq _, show A.red Y = _ from A.section_eq _,
      ninth p, gap_eq]
  have const : (X - Y)^39 = (A.lift (sign r))^3 := by
    rw [show (39 : ℕ) = 13 * 3 by decide, pow_mul]
    apply A.cubes
    rw [map_pow, xy, sign_power size, A.section_eq]
  have raw : (x-y) * (x^3-y^3)^4 = (X-Y)^39 + 3 * R :=
    cubic_numerator A x y X Y _ _ (ha _) (ha _) p
  have H : 3 * A.lift (err r) = 3 * (R + b (sign r)) := by
    rw [← h]
    change (x-y) * (x^3-y^3)^4 - A.lift (sign r) = _
    rw [raw, const]
    linear_combination hb (sign r) (signed size r)
  have E := A.unique H
  rw [A.section_eq, map_add] at E
  rw [E, ← simplify_term size p]
  congr 1
  unfold R
  rw [map_add, map_mul, map_sub, map_add, map_mul, map_mul, map_pow, map_mul, map_mul, map_mul,
    map_pow, xy]
  unfold reducedTerm
  simp only [X, Y, x, y, A.section_eq, map_sub, gap_eq]
  ring

omit [Fintype K] in
private theorem label_adjust {S : Submodule K (Raw K)} (h : Covers S) (f : K → K) :
    (fun r => f (label r) * gap r ^ 12) ∈ S := by
  have aux (n t : ℕ) (ht : n + t < 13) (g : K → K) :
      (fun r => g (label r) * time r ^ t * gap r ^ n) ∈ S := by
    induction n generalizing t g with
    | zero =>
      simp only [pow_zero, mul_one]
      exact h.ordinary g t (by omega)
    | succ n ih =>
      have a := ih (t+1) (by omega) g
      have b := ih t (by omega) (fun i => g i * i)
      convert S.sub_mem a b using 1
      ext r
      simp only [Pi.sub_apply, pow_succ, ← gap_eq r]
      ring
  simpa only [pow_zero, mul_one] using aux 12 0 (by decide) f

private theorem time_adjust (size : Fintype.card K = 27)
    {S : Submodule K (Raw K)} (h : Covers S) (f : K → K) :
    (fun r => f (time r) * gap r ^ 12) ∈ S := by
  convert h.directions (fun x y => f x * y) 25 (by decide) using 1
  ext r
  rw [sign, mul_assoc, ← pow_add, ← gap_mod size r (13+25)]

theorem error_adjustment (A : Lift K O) (size : Fintype.card K = 27) (p : (3 : K) = 0)
    {err : Raw K} (h : IsError A err) {S : Submodule K (Raw K)} (c : Covers S) :
    err - simplifiedError K ∈ S := by
  obtain ⟨a, ha⟩ := A.cube_adjust size
  obtain ⟨b, hb⟩ := A.sign_adjust
  have t := time_adjust size c (fun x => A.red (a x))
  have i := label_adjust c (fun x => A.red (a x))
  have s := c.directions (fun _ y => A.red (b y)) 0 (by decide)
  convert S.add_mem (S.sub_mem t i) s using 1
  ext r
  simp only [Pi.add_apply, Pi.sub_apply, raw_formula A size p h a b ha hb, pow_zero]
  ring

variable [DecidableEq K]

theorem augmented_original (A : Lift K O) (size : Fintype.card K = 27) (p : (3 : K) = 0)
    {err : Raw K} (h : IsError A err) :
    original K ⊔ (K ∙ err) = assembled K augmented 26 := by
  have cover : firstSpace K ≤ original K := le_sup_left
  have mem := error_adjustment A size p h ((covers_iff size _).mp cover)
  rw [augmented_eq p, ← all_eq p size]
  apply le_antisymm
  · rw [sup_le_iff, Submodule.span_singleton_le_iff_mem]
    exact ⟨le_sup_left, Submodule.mem_sup.mpr ⟨_, mem, _, Submodule.mem_span_singleton_self _,
      sub_add_cancel _ _⟩⟩
  · rw [sup_le_iff, Submodule.span_singleton_le_iff_mem]
    refine ⟨le_sup_left, Submodule.mem_sup.mpr ⟨_, (original K).neg_mem mem,
      _, Submodule.mem_span_singleton_self _, ?_⟩⟩
    rw [neg_sub, sub_add_cancel]

end FP.Rank
