import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.ComputeDegree
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
§8.1.  Normalize the four distinct kernels to infinity, 0, 1 and λ.
On the affine chart divide the signs by the first sign, absorbing all
constant factors into the three prescribed signs A, B, C.
-/
namespace FP.Four
open Finset

def Sign (x : ℤ) : Prop := x = 1 ∨ x = -1

theorem Sign.mul {x y : ℤ} (hx : Sign x) (hy : Sign y) : Sign (x*y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num [Sign]

section Fields
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
local notation "χ" => quadraticChar F

def cubicSum (l : F) := ∑ x : F, χ (x * (x - 1) * (x - l))

theorem single_sum (hF : ringChar F ≠ 2) (a : F) : ∑ x : F, χ (x-a) = 0 :=
  ((Equiv.subRight a).sum_comp χ).trans (quadraticChar_sum_zero hF)

/-- Two affine forms contribute -1. Their product contributes +1 at infinity. -/
theorem pair_sum (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ x : F, χ (x-a) * χ (x-b) = -1 := by
  let e := ((Equiv.subRight a).trans (Equiv.inv F)).trans
    ((Equiv.mulLeft₀ (b-a) (sub_ne_zero.mpr hab.symm)).trans (Equiv.subLeft 1))
  have hp : ∀ x : F, χ (x-a) * χ (x-b) = χ (e x) - (if a = x then 1 else 0) := by
    intro x
    change _ = χ (1 - (b-a) * (x-a)⁻¹) - _
    by_cases h : a = x
    · subst x; simp
    have h0 := sub_ne_zero.mpr (Ne.symm h)
    have iden : (x-a) * (x-b) = (x-a)^2 * (1 - (b-a) * (x-a)⁻¹) := by
      field_simp; ring
    rw [if_neg h, sub_zero, ← map_mul, iden, map_mul, quadraticChar_sq_one' h0, one_mul]
  simp_rw [hp]
  rw [sum_sub_distrib, e.sum_comp, quadraticChar_sum_zero hF,
    Fintype.sum_ite_eq a (fun _ => (1 : ℤ))]
  norm_num

def weight (l : F) (A B C : ℤ) (x : F) :=
  (1 + A * χ x)*(1 + B * χ (x-1))*(1 + C * χ (x-l))

theorem total_weight (hF : ringChar F ≠ 2) {l : F} (hl : l ≠ 0) (hl' : l ≠ 1) (A B C : ℤ) :
    ∑ x, weight l A B C x =
      (Fintype.card F : ℤ) - A*B - A*C - B*C + A*B*C*cubicSum l := by
  have h01 := pair_sum hF (zero_ne_one : (0 : F) ≠ 1)
  have h0l := pair_sum hF hl.symm
  simp only [sub_zero] at h01 h0l
  have expand : ∀ x : F, weight l A B C x = 1 + A * χ x + B * χ (x-1) + C * χ (x-l) +
      A*B * (χ x * χ (x-1)) + A*C * (χ x * χ (x-l)) + B*C * (χ (x-1)*χ (x-l)) +
      A*B*C * χ (x*(x-1)*(x-l)) := by
    intro x
    simp only [weight, map_mul]
    ring
  simp_rw [expand, sum_add_distrib, ← mul_sum]
  rw [quadraticChar_sum_zero hF, single_sum hF, single_sum hF, h01, h0l,
    pair_sum hF hl'.symm, sum_const, card_univ, nsmul_eq_mul]
  unfold cubicSum
  ring

/-- The loss includes three missing affine points. Subtracting 3 leaves
the six pair terms of (foursum), bounded above by 12, or by 4 if t = -1.
Here t = χ(-1), u = χ(λ) and v = χ(λ-1). -/
def loss (A B C t u v : ℤ) :=
  A*B + A*C + B*C +
    (1+B*t)*(1+C*(t*u)) + (1+A)*(1+C*(t*v)) + (1+A*u)*(1+B*v)

set_option maxHeartbeats 500000 in
theorem loss_bound {A B C t u v : ℤ} (a : Sign A) (b : Sign B) (c : Sign C)
    (s : Sign t) (hu : Sign u) (hv : Sign v) :
    loss A B C t u v ≤ if t = -1 then 7 else 15 := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> rcases c with rfl|rfl <;>
    rcases s with rfl|rfl <;> rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> decide

def solutions (l : F) (A B C : ℤ) :=
  univ.filter fun x : F => χ x = A ∧ χ (x-1) = B ∧ χ (x-l) = C

theorem sign_factor {a z : ℤ} (ha : Sign a) (hz : Sign z) :
    1+a*z = if z = a then 2 else 0 := by
  rcases ha with rfl|rfl <;> rcases hz with rfl|rfl <;> decide

theorem four_sum (hF : ringChar F ≠ 2) {l : F} (hl : l ≠ 0) (hl' : l ≠ 1)
    {A B C : ℤ} (a : Sign A) (b : Sign B) (c : Sign C) :
    8 * ((solutions l A B C).card : ℤ) =
      Fintype.card F - loss A B C (χ (-1)) (χ l) (χ (l-1)) + A*B*C*cubicSum l := by
  let w := weight l A B C
  have den : ∀ x : F, w x = (if χ x = A ∧ χ (x-1) = B ∧ χ (x-l) = C then 8 else 0)
      + (if 0 = x then w 0 else 0) + (if 1 = x then w 1 else 0) +
      (if l = x then w l else 0) := by
    have ha : (0 : ℤ) ≠ A := by rcases a with rfl|rfl <;> decide
    have hb : (0 : ℤ) ≠ B := by rcases b with rfl|rfl <;> decide
    have hc : (0 : ℤ) ≠ C := by rcases c with rfl|rfl <;> decide
    intro x
    by_cases hx : x = 0
    · subst x; simp [hl, ha]
    by_cases hx' : x = 1
    · subst x; simp [hl', hb]
    by_cases hx'' : x = l
    · subst x; simp [hl.symm, hl'.symm, hc]
    rw [if_neg (Ne.symm hx), if_neg (Ne.symm hx'), if_neg (Ne.symm hx'')]
    unfold w weight
    rw [sign_factor a (quadraticChar_dichotomy hx),
      sign_factor b (quadraticChar_dichotomy (sub_ne_zero.mpr hx')),
      sign_factor c (quadraticChar_dichotomy (sub_ne_zero.mpr hx''))]
    split_ifs <;> first | decide | simp_all only [and_self, not_true]
  have hsum : ∑ x : F, w x =
      8 * ((solutions l A B C).card : ℤ) + w 0 + w 1 + w l := by
    rw [sum_congr rfl (fun x _ => den x)]
    simp only [sum_add_distrib]
    rw [Fintype.sum_ite_eq 0 (fun _ => w 0), Fintype.sum_ite_eq 1 (fun _ => w 1),
      Fintype.sum_ite_eq l (fun _ => w l), ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  have hsum' := (total_weight hF hl hl' A B C).symm.trans hsum
  have neg : 1-l = (-1)*(l-1) := by ring
  simp only [w, weight, zero_sub, neg, sub_self, neg_eq_neg_one_mul l,
    map_mul, map_one, MulChar.map_zero] at hsum'
  unfold loss
  linarith only [hsum']

theorem four_signs (hF : ringChar F ≠ 2) {l : F} (hl : l ≠ 0) (hl' : l ≠ 1)
    (hq : 25 < Fintype.card F ∨ Fintype.card F = 19 ∨ Fintype.card F = 23)
    (hs : 4 * |cubicSum l| ≤ (Fintype.card F : ℤ) + 16)
    {A B C : ℤ} (a : Sign A) (b : Sign B) (c : Sign C) :
    ∃ x : F, χ x = A ∧ χ (x-1) = B ∧ χ (x-l) = C := by
  have h := four_sum hF hl hl' a b c
  have hL := loss_bound a b c (quadraticChar_dichotomy (neg_ne_zero.mpr one_ne_zero : (-1 : F) ≠ 0))
    (quadraticChar_dichotomy hl) (quadraticChar_dichotomy (sub_ne_zero.mpr hl'))
  have hS : -|cubicSum l| ≤ A*B*C*cubicSum l := by
    rcases (a.mul b).mul c with h'|h' <;> rw [h'] <;> simp [neg_abs_le, le_abs_self]
  have hq' : 25 < Fintype.card F ∨ (19 ≤ Fintype.card F ∧ χ (-1) = -1) := by
    rcases hq with hq | hq
    · exact Or.inl hq
    right
    refine ⟨by omega, quadraticChar_neg_one_iff_not_isSquare.mpr ?_⟩
    rw [FiniteField.isSquare_neg_one_iff]
    omega
  have hpos : 0 < (solutions l A B C).card := by split at hL <;> omega
  obtain ⟨x,hx⟩ := card_pos.mp hpos
  exact ⟨x, (mem_filter.mp hx).2⟩

end Fields
open Polynomial

/-! Elementary proof of Lemma 8.3. We only need an upper bound for the
degree at each step. In particular the argument below needs no theorem
on degrees of morphisms or on the existence of roots over extensions. -/

section Identities
variable {R : Type*} [CommRing R]

def f (l x : R) := x * (x-1) * (x-l)
def B (l x a b : R) := (x*b+a)*(x*a+l*b) - 2*(1+l)*x*a*b

theorem B_identity (l x u : R) :
    B l x u 1 ^ 2 - 4*f l x*f l u = (u-x)^2 * (x*u-l)^2 := by
  unfold B f
  ring

/-- K, homogeneous in both rational functions. -/
def K (l x a b v w : R) :=
  (a-x*b)^2 * v^2 + (-2*B l x a b) * v*w + (x*a-l*b)^2*w^2

theorem K_symm (l x a b v w : R) : K l x a b v w = K l x v w a b := by
  unfold K B
  ring

/-- Bezout gives the second homogeneous root even when a root is infinite. -/
theorem other_root {A B C v w : R} (hp : IsCoprime v w)
    (h : A*v^2 + B*v*w + C*w^2 = 0) :
    ∃ d e, A = w*e ∧ B = -(v*e+w*d) ∧ C = v*d := by
  obtain ⟨s,t,hh⟩ := hp
  have hh' : (s*v+t*w)^2 = 1 := by rw [hh, one_pow]
  refine ⟨C*(2*s*t*w+s^2*v)-t^2*(A*v+B*w), A*(2*s*t*v+t^2*w)-s^2*(B*v+C*w), ?_, ?_, ?_⟩
  · linear_combination s^2 * h - A * hh'
  · linear_combination 2*s*t * h - B * hh'
  · linear_combination t^2 * h - C * hh'

end Identities

section Degrees
variable {F : Type*} [Field F]

def ht (a b : F[X]) := max a.natDegree b.natDegree

theorem ht_mul (g a b : F[X]) (hg : g ≠ 0) (h : a ≠ 0 ∨ b ≠ 0) :
    ht (g*a) (g*b) = g.natDegree + ht a b := by
  unfold ht
  by_cases ha : a = 0
  · rw [ha, mul_zero, natDegree_zero, natDegree_mul hg (h.resolve_left (not_not.mpr ha))]
    omega
  by_cases hb : b = 0
  · rw [hb, mul_zero, natDegree_zero, natDegree_mul hg ha]
    omega
  rw [natDegree_mul hg ha, natDegree_mul hg hb]
  omega

theorem primitive {a b : F[X]} (hn : a ≠ 0 ∨ b ≠ 0) :
    ∃ g u v : F[X], g ≠ 0 ∧ IsCoprime u v ∧ a = g*u ∧ b = g*v := by
  classical
  have hg : GCDMonoid.gcd a b ≠ 0 := hn.elim gcd_ne_zero_of_left gcd_ne_zero_of_right
  exact ⟨_, _, _, hg, isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hg,
    (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left a b)).symm,
    (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right a b)).symm⟩

theorem mixed {a b c d : F[X]} {m : ℕ}
    (hac : (a*c).natDegree ≤ m) (hbd : (b*d).natDegree ≤ m)
    (hmid : (a*d+b*c).natDegree ≤ m) : (a*d).natDegree ≤ m := by
  by_contra! ht
  by_cases hx : (b*c).natDegree < (a*d).natDegree
  · rw [natDegree_add_eq_left_of_natDegree_lt hx] at hmid
    omega
  have had : a*d ≠ 0 := by intro h; simp [h] at ht
  have hbc : b*c ≠ 0 := by intro h; rw [h, natDegree_zero] at hx; omega
  have h := natDegree_mul had hbc
  rw [show a*d*(b*c) = a*c*(b*d) by ring] at h
  have h' : (a*c*(b*d)).natDegree ≤ (a*c).natDegree + (b*d).natDegree := natDegree_mul_le
  omega

theorem ht_bound {a b c d : F[X]} {m : ℕ} (hab : a ≠ 0 ∨ b ≠ 0) (hcd : c ≠ 0 ∨ d ≠ 0)
    (hac : (a*c).natDegree ≤ m) (hbd : (b*d).natDegree ≤ m)
    (hmid : (a*d+b*c).natDegree ≤ m) : ht a b + ht c d ≤ m := by
  have had := mixed hac hbd hmid
  rw [add_comm] at hmid
  have hbc := mixed hbd hac hmid
  have h1 : a ≠ 0 → a.natDegree + ht c d ≤ m := by
    intro ha; rw [← ht_mul a c d ha hcd]; exact max_le hac had
  have h2 : b ≠ 0 → b.natDegree + ht c d ≤ m := by
    intro hb; rw [← ht_mul b c d hb hcd]; exact max_le hbc hbd
  by_cases ha : a = 0
  · simpa [ha, ht] using h2 (hab.resolve_left (not_not.mpr ha))
  by_cases hb : b = 0
  · simpa [hb, ht] using h1 ha
  rw [ht, ← max_add_add_right]
  exact max_le (h1 ha) (h2 hb)

theorem step (l : F) {a b v w : F[X]} (hab : IsCoprime a b) (hvw : IsCoprime v w)
    (h : K (C l) X a b v w = 0) :
    ∃ d e : F[X], IsCoprime d e ∧ K (C l) X d e a b = 0 ∧
      ht v w + ht d e ≤ 2 * ht a b + 2 := by
  unfold K at h
  obtain ⟨d,e,hA,hB,hC⟩ := other_root hvw h
  have hn : d ≠ 0 ∨ e ≠ 0 := by
    by_contra! hz
    rw [hz.2, mul_zero, sq_eq_zero_iff, sub_eq_zero] at hA
    rw [hz.1, mul_zero, sq_eq_zero_iff, sub_eq_zero, hA, ← mul_assoc] at hC
    have hb : b ≠ 0 := by
      intro h0
      have := hab.ne_zero_or_ne_zero
      simp [hA,h0] at this
    have bad := mul_right_cancel₀ hb hC
    have : (X * X : F[X]).natDegree = (C l).natDegree := congrArg natDegree bad
    simp [← pow_two] at this
  have hD : ht v w + ht d e ≤ 2 * ht a b + 2 := by
    apply ht_bound hvw.ne_zero_or_ne_zero hn
    · rw [← hC]; unfold ht; compute_degree; omega
    · rw [← hA]; unfold ht; compute_degree; omega
    · rw [← natDegree_neg, ← hB]; unfold B ht; compute_degree; omega
  obtain ⟨g,u,z,hg,huz,hd,he⟩ := primitive hn
  refine ⟨u,z,huz,?_,?_⟩
  · rw [K_symm]
    apply (mul_eq_zero.mp (show g^2 * K (C l) X a b u z = 0 from ?_)).resolve_left (pow_ne_zero _ hg)
    unfold K
    rw [hA,hB,hC,hd,he]
    ring
  · rw [hd,he,ht_mul g u z hg huz.ne_zero_or_ne_zero] at hD
    omega


/-- Iterating the second difference inequality. Here a/b is the first
root, v/w the zeroth. The result is exactly the nonnegativity needed for
the bound, without choosing an infinite sequence of representatives. -/
theorem iterate (l : F) {a b v w : F[X]} (hab : IsCoprime a b) (hvw : IsCoprime v w)
    (h : K (C l) X a b v w = 0) (n : ℕ) :
    0 ≤ ((n : ℤ)+1)*ht a b - (n : ℤ)*ht v w + (n : ℤ)*((n : ℤ)+1) := by
  induction n generalizing a b v w with
  | zero => simp
  | succ n ih =>
    obtain ⟨d,e,hde,hK,hD⟩ := step l hab hvw h
    have hd : (ht v w : ℤ) + ht d e ≤ 2 * ht a b + 2 := by omega
    push_cast
    have hn : 0 ≤ (n : ℤ)+1 := by omega
    linarith only [ih hde hab hK, mul_le_mul_of_nonneg_left hd hn]

end Degrees

section First
variable {F : Type*} [Field F] [Fintype F]
local notation "χ" => quadraticChar F
local notation "q" => Fintype.card F

noncomputable def D (F : Type*) [Field F] [Fintype F] : F[X] := (X ^ Fintype.card F - X)^2
noncomputable def N (l : F) (s : ℤ) :=
  B (C l) X (X^q) 1 - 2 * (s : F[X]) * f (C l) X ^ (q/2+1)

theorem frob (l : F) : f (C l) X ^ q = f (C l) (X^q) := by
  obtain ⟨n,hp,h⟩ := FiniteField.card F (ringChar F)
  let : Fact (Nat.Prime (ringChar F)) := ⟨hp⟩
  unfold f
  rw [mul_pow, mul_pow, h, sub_pow_char_pow, sub_pow_char_pow, ← h, one_pow, ← map_pow,
    FiniteField.pow_card]

theorem squared (hF : ringChar F ≠ 2) (l : F) (s : ℤ) (hs : Sign s) :
    ((s : F[X]) * f (C l) X ^ (q/2+1))^2 = f (C l) X * f (C l) (X^q) := by
  have hss : (s : F[X])^2 = 1 := by rcases hs with rfl|rfl <;> simp
  have hq := FiniteField.odd_card_of_char_ne_two hF
  rw [mul_pow, hss, one_mul, ← pow_mul, show (q/2+1)*2 = q+1 by omega, pow_succ,
    frob, mul_comm]

theorem num_prod (hF : ringChar F ≠ 2) (l : F) (s : ℤ) (hs : Sign s) :
    N l s * N l (-s) = D F * (X * X^q - C l)^2 := by
  unfold N D
  rw [Int.cast_neg]
  linear_combination B_identity (C l) X (X^q) - 4 * squared hF l s hs

theorem initial_root (hF : ringChar F ≠ 2) (l : F) (s : ℤ) (hs : Sign s) :
    K (C l) X (X^q) 1 (N l s) (D F) = 0 := by
  have h : N l s + N l (-s) = 2 * B (C l) X (X^q) 1 := by
    unfold N; rw [Int.cast_neg]; ring
  have hp := num_prod hF l s hs
  unfold K
  rw [mul_one, mul_one]
  change D F * _ + _ + _ = 0
  linear_combination D F * N l s * h - D F * hp

theorem num_degree (hF : ringChar F ≠ 2) (l : F) (s : ℤ) : (N l s).natDegree ≤ 2*q+1 := by
  have hq : 1 < q := Fintype.one_lt_card
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  unfold N B f
  compute_degree
  all_goals omega

variable [DecidableEq F]
theorem num_eval (hF : ringChar F ≠ 2) (l a : F) (s : ℤ) :
    (N l s).eval a = 2 * f l a * (1 - (s : F)*(χ (f l a) : F)) := by
  simp only [N, B, f, eval_sub, eval_mul, eval_add, eval_pow, eval_one, eval_X, eval_C,
    eval_ofNat, eval_intCast, FiniteField.pow_card, quadraticChar_eq_pow_of_char_ne_two' hF]
  rw [pow_succ]
  ring


/-- Lower bounds on cancellations, with multiplicity 0, 1, 2. -/
def mult (l : F) (s : ℤ) (a : F) := (1 + s * χ (f l a)).toNat

theorem mult_bounds (l : F) (s : ℤ) (hs : Sign s) (a : F) :
    mult l s a ≤ 2 ∧ (mult l s a : ℤ) = 1 + s * χ (f l a) := by
  unfold mult
  by_cases h : f l a = 0
  · simp [h]
  rcases hs.mul (quadraticChar_dichotomy h) with h'|h' <;> rw [h'] <;> decide

omit [DecidableEq F] in
theorem linear_dvd (a : F) : (X - C a)^2 ∣ D F := by
  apply pow_dvd_pow_of_dvd
  rw [dvd_iff_isRoot, IsRoot.def]
  simp [FiniteField.pow_card]

theorem cancel (hF : ringChar F ≠ 2) (l : F) (s : ℤ) (hs : Sign s) (a : F) :
    (X - C a) ^ mult l s a ∣ N l s := by
  by_cases h : f l a = 0
  · have h' : mult l s a = 1 := by simp [mult,h]
    rw [h', pow_one, dvd_iff_isRoot, IsRoot.def, num_eval hF, h]
    ring
  rcases hs.mul (quadraticChar_dichotomy h) with h'|h'
  · have h2 : mult l s a = 2 := by unfold mult; rw [h']; decide
    rw [h2]
    have cop : IsCoprime (X - C a) (N l (-s)) := by
      rw [(irreducible_X_sub_C _).coprime_iff_not_dvd, dvd_iff_isRoot, IsRoot.def, num_eval hF]
      have hc : (s : F) * (χ (f l a) : F) = 1 := by rw [← Int.cast_mul, h', Int.cast_one]
      rw [Int.cast_neg, neg_mul, hc, show (1 : F) - -1 = 2 by ring]
      exact mul_ne_zero (mul_ne_zero (Ring.two_ne_zero hF) h) (Ring.two_ne_zero hF)
    apply cop.pow_left.dvd_of_dvd_mul_right
    rw [num_prod hF l s hs]
    exact dvd_mul_of_dvd_left (linear_dvd a) _
  · have h0 : mult l s a = 0 := by unfold mult; rw [h']; decide
    rw [h0, pow_zero]
    exact one_dvd _

noncomputable def common (l : F) (s : ℤ) :=
  ∏ a : F, (X - C a) ^ mult l s a

theorem common_dvd (hF : ringChar F ≠ 2) (l : F) (s : ℤ) (hs : Sign s) :
    common l s ∣ GCDMonoid.gcd (N l s) (D F) := by
  unfold common
  apply prod_dvd_of_coprime
  · intro i _ j _ hij
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hij).isUnit).pow
  · intro a _
    exact dvd_gcd (cancel hF l s hs a) ((pow_dvd_pow _ (mult_bounds l s hs a).1).trans (linear_dvd a))

theorem common_deg (l : F) (s : ℤ) (hs : Sign s) :
    ((common l s).natDegree : ℤ) = q + s * cubicSum l := by
  unfold common
  rw [natDegree_prod _ _ (fun a _ => pow_ne_zero _ (X_sub_C_ne_zero _))]
  simp_rw [natDegree_pow, natDegree_X_sub_C, mul_one, Nat.cast_sum, fun a => (mult_bounds l s hs a).2]
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← mul_sum]
  rfl

theorem first (hF : ringChar F ≠ 2) (l : F) (s : ℤ) (hs : Sign s) :
    ∃ a b : F[X], IsCoprime a b ∧ K (C l) X a b (X^q) 1 = 0 ∧
      (ht a b : ℤ) ≤ q + 1 - s * cubicSum l := by
  have hq : 1 < q := Fintype.one_lt_card
  have hn : D F ≠ 0 := pow_ne_zero _ (FiniteField.X_pow_card_sub_X_ne_zero F hq)
  let g := GCDMonoid.gcd (N l s) (D F)
  have hg : g ≠ 0 := gcd_ne_zero_of_right hn
  let a := N l s / g
  let b := D F / g
  have ha : g * a = N l s := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left _ _)
  have hb : g * b = D F := EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right _ _)
  have hp : IsCoprime a b := isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hg
  refine ⟨a,b,hp,?_,?_⟩
  · rw [K_symm]
    apply (mul_eq_zero.mp (show g^2 * K (C l) X (X^q) 1 a b = 0 from ?_)).resolve_left (pow_ne_zero _ hg)
    have hr := initial_root hF l s hs
    rw [← ha, ← hb] at hr
    unfold K at hr ⊢
    linear_combination hr
  · have htot : ht (N l s) (D F) ≤ 2*q+1 := by
      apply max_le (num_degree hF l s)
      unfold D
      rw [natDegree_pow, FiniteField.X_pow_card_sub_X_natDegree_eq F hq]
      omega
    rw [← ha, ← hb, ht_mul g a b hg hp.ne_zero_or_ne_zero] at htot
    have hg' : (common l s).natDegree ≤ g.natDegree := natDegree_le_of_dvd (common_dvd hF l s hs) hg
    have hc := common_deg l s hs
    omega

theorem manin (hF : ringChar F ≠ 2) (l : F) (s : ℤ) (hs : Sign s) (n : ℕ) :
    ((n : ℤ)+1)*(s * cubicSum l) ≤ q + ((n : ℤ)+1)^2 := by
  obtain ⟨a,b,hp,hr,hd⟩ := first hF l s hs
  have hi := iterate l hp isCoprime_one_right hr n
  rw [show ht (X^q : F[X]) 1 = q by simp [ht]] at hi
  linarith only [hi, mul_le_mul_of_nonneg_left hd (show 0 ≤ (n : ℤ)+1 by omega)]

/-- Lemma 8.3, proved for all λ, including the degenerate cubics. -/
theorem cubic_estimate (hF : ringChar F ≠ 2) (l : F) (j : ℕ) :
    (j : ℤ) * |cubicSum l| ≤ q + (j : ℤ)^2 := by
  cases j with
  | zero => simp
  | succ n =>
    by_cases h : 0 ≤ cubicSum l
    · rw [abs_of_nonneg h]
      simpa using manin hF l 1 (Or.inl rfl) n
    · rw [abs_of_neg (lt_of_not_ge h)]
      simpa using manin hF l (-1) (Or.inr rfl) n

end First

section Blocks
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
local notation "χ" => quadraticChar F
local notation "q" => Fintype.card F

/-- The prescribed signs on the affine chart, now unconditional. -/
theorem normalized (hF : ringChar F ≠ 2) {l : F} (hl : l ≠ 0) (hl' : l ≠ 1)
    (hq : 25 < q ∨ q = 19 ∨ q = 23)
    {A B C : ℤ} (a : Sign A) (b : Sign B) (c : Sign C) :
    ∃ x : F, χ x = A ∧ χ (x-1) = B ∧ χ (x-l) = C := by
  apply four_signs hF hl hl' hq _ a b c
  simpa using cubic_estimate hF l 4

/-- Evaluation of the form L = L₁ S + L₂ T at a representative v. -/
def atPoint (L v : F × F) := L.1*v.1 + L.2*v.2
def det (u v : F × F) := u.1*v.2 - u.2*v.1

theorem Sign.sq {s : ℤ} (h : Sign s) : s^2 = 1 := by
  rcases h with rfl|rfl <;> decide

theorem Sign.ne {s : ℤ} (h : Sign s) : s ≠ 0 := by
  rcases h with rfl|rfl <;> decide

theorem scale_sign (r k x : F) (e : ℤ) (hr : r ≠ 0) (hk : k ≠ 0)
    (h : χ x = χ r * χ k * e) : χ (r * (k * x)) = e := by
  rw [map_mul, map_mul, h]
  calc
    _ = χ r ^ 2 * χ k ^ 2 * e := by ring
    _ = _ := by rw [quadraticChar_sq_one hr, quadraticChar_sq_one hk, one_mul, one_mul]

omit [Fintype F] [DecidableEq F] in
/-- Normalization of an arbitrary four directions by the line det(a,·)=1.
The affine coordinate takes b to 0 and c to 1. -/
theorem coordinates {a b c d : F × F}
    (hab : det a b ≠ 0) (hac : det a c ≠ 0) (had : det a d ≠ 0)
    (hbc : det b c ≠ 0) (hbd : det b d ≠ 0) (hcd : det c d ≠ 0) :
    ∃ j k m l : F, j ≠ 0 ∧ k ≠ 0 ∧ m ≠ 0 ∧ l ≠ 0 ∧ l ≠ 1 ∧
      ∀ x : F, ∃ L : F × F, atPoint L a = 1 ∧ atPoint L b = j*x ∧
        atPoint L c = k*(x-1) ∧ atPoint L d = m*(x-l) := by
  let u := det b d / det a b
  let v := det c d / det a c
  have hu : u ≠ 0 := div_ne_zero hbd hab
  have hv : v ≠ 0 := div_ne_zero hcd hac
  have hm : u-v ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have he := (div_eq_div_iff hab hac).mp h
    apply mul_ne_zero had hbc
    unfold det at *
    linear_combination he
  refine ⟨det b c / det a c, det b c / det a b, u-v, u/(u-v),
    div_ne_zero hbc hac, div_ne_zero hbc hab, hm, div_ne_zero hu hm, ?_, ?_⟩
  · intro h
    have h' := (div_eq_one_iff_eq hm).mp h
    exact hv (by linear_combination h')
  intro x
  let s := (1-x)/det a b
  let t := x/det a c
  let L := (s*b.2+t*c.2,-s*b.1-t*c.1)
  have he : ∀ z, atPoint L z = s*det z b + t*det z c := by
    intro z
    unfold L atPoint det
    ring
  have antisym : ∀ p r : F × F, det p r = -det r p := by intros; unfold det; ring
  have diag : ∀ p : F × F, det p p = 0 := by intro; unfold det; ring
  refine ⟨L,?_,?_,?_,?_⟩
  · rw [he]
    unfold s t
    field_simp
    ring
  · rw [he, diag]
    unfold t
    ring
  · rw [he, diag, antisym c b]
    unfold s
    ring
  · rw [he, antisym d b, antisym d c, mul_sub, mul_div_cancel₀ _ hm]
    unfold s t u v
    ring

theorem four_forms (hF : ringChar F ≠ 2) (hq : 25 < q ∨ q = 19 ∨ q = 23)
    {a b c d : F × F}
    (hab : det a b ≠ 0) (hac : det a c ≠ 0) (had : det a d ≠ 0)
    (hbc : det b c ≠ 0) (hbd : det b d ≠ 0) (hcd : det c d ≠ 0)
    {e₁ e₂ e₃ e₄ : ℤ} (ha : Sign e₁) (hb : Sign e₂) (hc : Sign e₃) (hd : Sign e₄) :
    ∃ L : F × F, L ≠ (0,0) ∧ χ (atPoint L a) = e₁ ∧ χ (atPoint L b) = e₂ ∧
      χ (atPoint L c) = e₃ ∧ χ (atPoint L d) = e₄ := by
  obtain ⟨j,k,m,l,hj,hk,hm,hl,hl',hp⟩ := coordinates hab hac had hbc hbd hcd
  obtain ⟨r,hr⟩ : ∃ r : F, χ r = e₁ := by
    rcases ha with h|h
    · exact ⟨1, by rw [map_one,h]⟩
    · rw [h]
      exact quadraticChar_exists_neg_one hF
  have hr' : r ≠ 0 := by intro h; exact ha.ne (by rw [← hr,h, MulChar.map_zero])
  have hsg : Sign (χ r) := quadraticChar_dichotomy hr'
  obtain ⟨x,hx,hy,hz⟩ := normalized hF hl hl' hq
    ((hsg.mul (quadraticChar_dichotomy hj)).mul hb)
    ((hsg.mul (quadraticChar_dichotomy hk)).mul hc)
    ((hsg.mul (quadraticChar_dichotomy hm)).mul hd)
  obtain ⟨L,h₁,h₂,h₃,h₄⟩ := hp x
  let U := (r * L.1, r * L.2)
  have he : ∀ z, atPoint U z = r * atPoint L z := by
    intro z; unfold U atPoint; ring
  have hU : χ (atPoint U a) = e₁ := by rw [he, h₁, mul_one, hr]
  refine ⟨U,?_,hU,?_,?_,?_⟩
  · intro h; rw [h] at hU; exact ha.ne (by simpa [atPoint] using hU.symm)
  · rw [he,h₂]; exact scale_sign r j x e₂ hr' hj hx
  · rw [he,h₃]; exact scale_sign r k (x-1) e₃ hr' hk hy
  · rw [he,h₄]; exact scale_sign r m (x-l) e₄ hr' hm hz


/-- A vector outside all the prescribed directions, by choosing its slope. -/
theorem fresh (T : Finset (F × F)) (hT : T.card < q) (hn : ∀ u ∈ T, u ≠ (0,0)) :
    ∃ v : F × F, v ≠ (0,0) ∧ ∀ u ∈ T, det v u ≠ 0 := by
  let S := T.image (fun u => u.2 / u.1)
  have h : S.card < q := lt_of_le_of_lt card_image_le hT
  have hin : ¬ univ ⊆ S := by
    intro hc
    have h' := card_le_card hc
    rw [card_univ] at h'
    omega
  obtain ⟨x,_,hx⟩ := not_subset.mp hin
  refine ⟨(1,x),by simp,?_⟩
  intro u hu he
  change 1*u.2-x*u.1 = 0 at he
  rw [one_mul, sub_eq_zero] at he
  by_cases hu' : u.1 = 0
  · exact hn u hu (Prod.ext hu' (by simpa [hu'] using he))
  · apply hx
    exact mem_image.mpr ⟨u,hu,(div_eq_iff hu').mpr he⟩

/-- Proposition 8.2. The output is a nonzero representative of a common
label. The input is any set of at most four nonzero representatives of
distinct directions with arbitrary prescribed signs on those directions. -/
theorem proposition_8_2 (hF : ringChar F ≠ 2) (hq : 25 < q ∨ q = 19 ∨ q = 23)
    (T : Finset (F × F)) (e : F × F → ℤ)
    (hT : T.card ≤ 4)
    (hn : ∀ u ∈ T, u ≠ (0,0))
    (hd : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → det u v ≠ 0)
    (hs : ∀ u ∈ T, Sign (e u)) :
    ∃ L : F × F, L ≠ (0,0) ∧ ∀ u ∈ T, χ (atPoint L u) = e u := by
  by_cases h : T.card = 4
  · obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := card_eq_four.mp h
    have ha : a ∈ ({a,b,c,d} : Finset (F × F)) := by simp
    have hb : b ∈ ({a,b,c,d} : Finset (F × F)) := by simp
    have hc : c ∈ ({a,b,c,d} : Finset (F × F)) := by simp
    have hd' : d ∈ ({a,b,c,d} : Finset (F × F)) := by simp
    obtain ⟨L,hL,h₁,h₂,h₃,h₄⟩ := four_forms hF hq
      (hd _ ha _ hb hab) (hd _ ha _ hc hac) (hd _ ha _ hd' had)
      (hd _ hb _ hc hbc) (hd _ hb _ hd' hbd) (hd _ hc _ hd' hcd)
      (hs _ ha) (hs _ hb) (hs _ hc) (hs _ hd')
    refine ⟨L,hL,?_⟩
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨v,hv,hvu⟩ := fresh T (by omega) hn
  have hnot : v ∉ T := by
    intro hin
    exact hvu v hin (by unfold det; ring)
  have card : (insert v T).card = T.card + 1 := card_insert_of_notMem hnot
  let s := fun u => if u = v then (1 : ℤ) else e u
  have h₁ : ∀ u ∈ insert v T, u ≠ (0,0) := by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu'
    · exact hv
    · exact hn u hu'
  have h₂ : ∀ a ∈ insert v T, ∀ b ∈ insert v T, a ≠ b → det a b ≠ 0 := by
    intro a ha b hb hne
    rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
    · exact False.elim (hne rfl)
    · exact hvu _ hb'
    · rw [show det a b = -det b a by unfold det; ring]
      exact neg_ne_zero.mpr (hvu _ ha')
    · exact hd _ ha' _ hb' hne
  have h₃ : ∀ u ∈ insert v T, Sign (s u) := by
    intro u hu
    unfold s
    split
    · exact Or.inl rfl
    · exact hs u ((mem_insert.mp hu).resolve_left (by assumption))
  obtain ⟨L,hL,h'⟩ := proposition_8_2 hF hq (insert v T) s (by omega) h₁ h₂ h₃
  refine ⟨L,hL,?_⟩
  intro u hu
  have ne : u ≠ v := by intro he; exact hnot (he ▸ hu)
  simpa [s,ne] using h' u (mem_insert_of_mem hu)
termination_by 4 - T.card
decreasing_by omega

end Blocks
end FP.Four

#print axioms FP.Four.cubic_estimate
#print axioms FP.Four.proposition_8_2
