import Four
import Blocks
import Immersion
import Pencil
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.Tactic.LinearCombination

/-! §3.3. Algebra of the pencil, the special map, the degree argument
and the characteristic-zero obstruction. Coordinates on a rational
curve are taken on the affine chart with infinity away from the finite
union of the zero divisors of the z_i. -/

namespace FP.Nonlifting
open Polynomial Finset FP.Pencil

section Differential
variable {K : Type} [Field K]

noncomputable def diff (Q : Quad K[X]) : Quad K[X] :=
  ⟨derivative Q.a, derivative Q.b, derivative Q.c⟩

theorem constant_ratio [CharZero K] {p r : K[X]} (hp : p ≠ 0)
    (h : wronskian p r = 0) : ∃ c : K, r = C c * p := by
  obtain ⟨g,u,v,hg,huv,rfl,rfl⟩ := FP.Four.primitive (Or.inl hp : p ≠ 0 ∨ r ≠ 0)
  have hw : wronskian u v = 0 := by
    apply (mul_eq_zero.mp (show g^2 * wronskian u v = 0 from ?_)).resolve_left (pow_ne_zero _ hg)
    unfold wronskian at h ⊢
    rw [derivative_mul,derivative_mul] at h
    linear_combination h
  obtain ⟨hu,hv⟩ := huv.wronskian_eq_zero_iff.mp hw
  have ha := eq_C_of_derivative_eq_zero hu
  have hb := eq_C_of_derivative_eq_zero hv
  have h0 : u.coeff 0 ≠ 0 := by
    intro h0
    exact hp (by rw [ha,h0,map_zero,mul_zero])
  refine ⟨v.coeff 0/u.coeff 0,?_⟩
  calc
    g*v = g*C (v.coeff 0) := congrArg (g * ·) hb
    _ = C (v.coeff 0/u.coeff 0) * (g*C (u.coeff 0)) := by
      rw [mul_left_comm,← map_mul,div_mul_cancel₀ _ h0]
    _ = _ := by rw [← ha]

theorem implicit_diff (Q : Quad K[X]) (r w : K[X])
    (hr : value Q r w = 0) (hd : value (diff Q) r w = 0) :
    (2*Q.a*r+Q.b*w)*wronskian w r = 0 := by
  have hh := congrArg derivative hr
  unfold value at hr hh hd
  simp only [map_add, derivative_mul, derivative_pow, Nat.cast_ofNat, map_ofNat,
    show 2-1=(1:ℕ) by decide, pow_one, map_zero] at hh
  unfold wronskian
  simp only [diff] at hd
  linear_combination w*hh - w*hd - 2*derivative w * hr

def NoConstantRoot (Q : Quad K[X]) :=
  ∀ x y : K, x ≠ 0 ∨ y ≠ 0 → value Q (C x) (C y) ≠ 0

theorem proportional_root [IsAlgClosed K] (Q : Quad K[X]) (hn : NoConstantRoot Q)
    {b c : K} (hb : Q.b = C b*Q.a) (hc : Q.c = C c*Q.a) : False := by
  have hg : (X^2 + C b * X + C c).degree ≠ 0 := by
    intro h
    have h2 := coeff_eq_zero_of_degree_lt (show (X^2 + C b * X + C c).degree < (↑(2 : ℕ) : WithBot ℕ) by
      rw [h]; norm_num)
    simp [coeff_X_pow] at h2
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ hg
  rw [IsRoot.def, eval_add,eval_add, eval_pow,eval_mul,eval_C,eval_X,eval_C] at hx
  apply hn x 1 (Or.inr one_ne_zero)
  rw [value,hb,hc,map_one]
  have h := congrArg (C : K →+* K[X]) hx
  rw [map_add,map_add,map_pow,map_mul,map_zero] at h
  linear_combination Q.a * h

/-- In characteristic zero the resultant with the affine derivative
cannot vanish unless the quadratic has a double or a fixed root. -/
theorem res_ne [CharZero K] [IsAlgClosed K] (Q : Quad K[X])
    (hn : NoConstantRoot Q) (hd : disc Q ≠ 0) : res Q (diff Q) ≠ 0 := by
  intro h
  let w := wronskian Q.a Q.b
  let r := -wronskian Q.a Q.c
  let u := wronskian Q.b Q.c
  have he : r^2-w*u = 0 := by
    unfold w r u wronskian
    simp only [res,diff] at h
    rw [neg_sq]
    simpa only [mul_comm,sub_eq_add_neg] using h
  have ha : Q.a ≠ 0 := by
    have hh := hn 1 0 (Or.inl one_ne_zero)
    simpa [value] using hh
  have hw : w ≠ 0 := by
    intro hw
    rw [hw,zero_mul,sub_zero,sq_eq_zero_iff] at he
    obtain ⟨b,hb⟩ := constant_ratio ha hw
    obtain ⟨c,hc⟩ := constant_ratio ha (neg_eq_zero.mp he)
    exact proportional_root Q hn hb hc
  have h1 : value Q r w = 0 := by
    unfold value
    simp only [w,r,u,wronskian] at he ⊢
    linear_combination Q.a * he
  have h2 : value (diff Q) r w = 0 := by
    simp only [value,diff]
    simp only [w,r,u,wronskian] at he ⊢
    linear_combination derivative Q.a * he
  have h3 : 2*Q.a*r+Q.b*w ≠ 0 := by
    intro h3
    apply mul_ne_zero hd (pow_ne_zero 2 hw)
    unfold value at h1
    unfold disc
    linear_combination (2*Q.a*r+Q.b*w) * h3 - 4*Q.a * h1
  have hh := (mul_eq_zero.mp (implicit_diff Q r w h1 h2)).resolve_left h3
  obtain ⟨x,hx⟩ := constant_ratio hw hh
  apply hn x 1 (Or.inr one_ne_zero)
  apply (mul_eq_zero.mp (show w^2 * value Q (C x) (C 1) = 0 from ?_)).resolve_left (pow_ne_zero _ hw)
  rw [hx] at h1
  unfold value at h1 ⊢
  rw [map_one]
  linear_combination h1

end Differential


section Divisibility
variable {R : Type} [CommRing R]

def reparam (Q : Quad R) (s t u v : R) : Quad R :=
  ⟨value Q s t, 2*Q.a*s*u + Q.b*(s*v+t*u) + 2*Q.c*t*v, value Q u v⟩

set_option maxHeartbeats 1500000 in
theorem reparam_res (Q P : Quad R) (s t u v : R) :
    res (reparam Q s t u v) (reparam P s t u v) = (s*v-t*u)^4 * res Q P := by
  simp only [res,reparam,value]
  ring

/-- Divisibility by the product works even where the two coordinates vanish
together. This is the two evaluation rows argument without choosing a DVR. -/
theorem res_dvd {Q P : Quad R} {z w : R}
    (ha : z ∣ Q.a) (hb : z ∣ P.a) (hc : w ∣ Q.c) (hd : w ∣ P.c) :
    z*w ∣ res Q P := by
  unfold res
  apply dvd_sub
  · refine dvd_pow ?_ (by decide)
    apply dvd_sub
    · exact mul_dvd_mul ha hd
    · rw [mul_comm Q.c]
      exact mul_dvd_mul hb hc
  · apply mul_dvd_mul
    · exact dvd_sub (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)
    · exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_left hc _)

variable {K : Type} [Field K]

theorem square_diff {Q : Quad K[X]} {s t : K} {z : K[X]}
    (he : value Q (C s) (C t) = z^2) : z ∣ value (diff Q) (C s) (C t) := by
  have h := congrArg derivative he
  unfold value at h
  simp only [map_add, derivative_mul, derivative_pow, Nat.cast_ofNat, map_ofNat, derivative_C,
    show 2-1=(1:ℕ) by decide, pow_one, mul_zero,add_zero] at h
  refine ⟨2*derivative z,?_⟩
  simp only [diff,value]
  linear_combination h

theorem two_coordinates {Q : Quad K[X]} {s t u v : K} {z w : K[X]}
    (hne : s*v-t*u ≠ 0)
    (hz : value Q (C s) (C t) = z^2) (hw : value Q (C u) (C v) = w^2) :
    z*w ∣ res Q (diff Q) := by
  have hu : IsUnit ((C s*C v-C t*C u)^4) := by
    rw [← map_mul, ← map_mul, ← map_sub]
    exact (isUnit_C.mpr hne.isUnit).pow _
  apply hu.dvd_mul_left.mp
  rw [← reparam_res]
  apply res_dvd
  · change z ∣ value Q (C s) (C t)
    rw [hz]
    exact dvd_pow_self _ (by decide)
  · exact square_diff hz
  · change w ∣ value Q (C u) (C v)
    rw [hw]
    exact dvd_pow_self _ (by decide)
  · exact square_diff hw

end Divisibility

section Total
variable {K I : Type} [Field K] [Fintype I]

omit [Fintype I] in
theorem mult_prod (z : I → K[X]) (hz : ∀ i, z i ≠ 0) (x : K) (S : Finset I) :
    rootMultiplicity x (∏ i ∈ S, z i) = ∑ i ∈ S, rootMultiplicity x (z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,rootMultiplicity_mul
      (mul_ne_zero (hz i) (prod_ne_zero_iff.mpr fun j _ => hz j)),ih]

/-- Sum of the vanishing orders of all coordinates in the resultant. -/
theorem total_zeros [IsAlgClosed K] [DecidableEq K] (z : I → K[X]) (hz : ∀ i, z i ≠ 0)
    (hcard : 2 ≤ Fintype.card I)
    (base : ∀ x : K, (univ.filter (fun i => (z i).eval x = 0)).card ≤ 2)
    {R : K[X]} (hn : R ≠ 0) (pairs : ∀ i j, i ≠ j → z i*z j ∣ R) :
    ∑ i, (z i).natDegree ≤ R.natDegree := by
  classical
  rw [← natDegree_prod _ _ (fun i _ => hz i), (IsAlgClosed.splits _).natDegree_eq_card_roots,
    (IsAlgClosed.splits R).natDegree_eq_card_roots]
  apply Multiset.card_le_card
  rw [Multiset.le_iff_count]
  intro x
  obtain ⟨S,hS,_,hSc⟩ := exists_subsuperset_card_eq (filter_subset _ _) (base x)
    (by rw [card_univ]; exact hcard)
  rw [count_roots,count_roots,mult_prod z hz,← sum_subset (subset_univ S) (by
    intro i _ hi
    apply rootMultiplicity_eq_zero
    intro h
    exact hi (hS (mem_filter.mpr ⟨mem_univ _,h⟩)))]
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hSc
  obtain ⟨p,hp⟩ := pairs i j hij
  rw [hp,rootMultiplicity_mul (hp ▸ hn : z i * z j * p ≠ 0),
    rootMultiplicity_mul (mul_ne_zero (hz i) (hz j)), sum_insert (by simp [hij]), sum_singleton]
  omega

theorem trimmed_degree {n : ℕ} (hn : 0 < n) (p : K[X]) (hp : p.natDegree ≤ n) :
    (C (n : K) * p + -X * derivative p).natDegree ≤ n-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  rintro (_|m) hm
  · omega
  rw [neg_mul,← sub_eq_add_neg,coeff_sub,coeff_C_mul,coeff_X_mul,coeff_derivative]
  by_cases h : n = m+1
  · rw [h,Nat.cast_add,Nat.cast_one]
    ring
  rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < m+1 by omega)]
  ring

theorem resultant_degree (P Q : Quad K[X]) (n : ℕ)
    (hPa : P.a.natDegree ≤ n) (hPb : P.b.natDegree ≤ n) (hPc : P.c.natDegree ≤ n)
    (hQa : Q.a.natDegree ≤ n) (hQb : Q.b.natDegree ≤ n) (hQc : Q.c.natDegree ≤ n) :
    (res P Q).natDegree ≤ 4*n := by
  unfold res
  compute_degree
  omega

/-- The chart forms of the two partial derivatives are nQ-XQ' and Q'. -/
theorem degree_bound [CharZero K] {n : ℕ} (hn : 0 < n) (Q : Quad K[X])
    (ha : Q.a.natDegree ≤ n) (hb : Q.b.natDegree ≤ n) (hc : Q.c.natDegree ≤ n) :
    (res Q (diff Q)).natDegree ≤ 4*(n-1) := by
  have h := resultant_degree (combine Q (diff Q) (C (n : K)) (-X))
    (combine Q (diff Q) 0 1) (n-1)
    (trimmed_degree hn _ ha) (trimmed_degree hn _ hb) (trimmed_degree hn _ hc)
    (by simpa [combine,diff] using (natDegree_derivative_le Q.a).trans (Nat.sub_le_sub_right ha 1))
    (by simpa [combine,diff] using (natDegree_derivative_le Q.b).trans (Nat.sub_le_sub_right hb 1))
    (by simpa [combine,diff] using (natDegree_derivative_le Q.c).trans (Nat.sub_le_sub_right hc 1))
  have hh : (n : K)^2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne')
  rw [pencil_resultant, mul_one, mul_zero, sub_zero, ← map_pow, natDegree_C_mul hh] at h
  exact h

theorem at_most_two [DecidableEq K] (Q : Quad K[X]) (s t : I → K)
    (hd : ∀ i j, i ≠ j → s i*t j-t i*s j ≠ 0)
    (z : I → K[X]) (he : ∀ i, value Q (C (s i)) (C (t i)) = z i ^ 2)
    (hb : ∀ x : K, ∃ i, (z i).eval x ≠ 0) (x : K) :
    (univ.filter (fun i => (z i).eval x = 0)).card ≤ 2 := by
  by_contra! h
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := two_lt_card_iff.mp h
  let U : Quad K := ⟨Q.a.eval x,Q.b.eval x,Q.c.eval x⟩
  have h1 (p : I) : value U (s p) (t p) = ((z p).eval x)^2 := by
    have hh := congrArg (eval x) (he p)
    simpa only [eval_add,eval_mul,eval_pow,eval_C,value] using hh
  obtain ⟨ha,hb',hc⟩ := interpolation U _ _ _ _ _ _ (hd i j hij) (hd i k hik) (hd j k hjk)
    (by rw [h1,(mem_filter.mp hi).2];ring)
    (by rw [h1,(mem_filter.mp hj).2];ring)
    (by rw [h1,(mem_filter.mp hk).2];ring)
  obtain ⟨p,hp⟩ := hb x
  have hh := h1 p
  rw [value,ha,hb',hc] at hh
  exact pow_ne_zero 2 hp (by simpa using hh.symm)

/-- The full characteristic-zero contradiction of Proposition 3.4. -/
theorem no_rational_curve [CharZero K] [IsAlgClosed K]
    (Q : Quad K[X]) (s t : I → K) (z : I → K[X]) (k : ℕ)
    (hm : 8 ≤ Fintype.card I) (hk : 0 < k)
    (hd : ∀ i j, i ≠ j → s i*t j-t i*s j ≠ 0)
    (hdeg : ∀ i, (z i).natDegree = k) (hb : ∀ x : K, ∃ i, (z i).eval x ≠ 0)
    (ha : Q.a.natDegree ≤ 2*k) (hb' : Q.b.natDegree ≤ 2*k) (hc : Q.c.natDegree ≤ 2*k)
    (he : ∀ i, value Q (C (s i)) (C (t i)) = z i ^ 2)
    (hn : NoConstantRoot Q) (hd' : disc Q ≠ 0) : False := by
  classical
  have hz (i : I) : z i ≠ 0 := by
    intro h
    have hh := hdeg i
    rw [h,natDegree_zero] at hh
    omega
  have h := total_zeros z hz (by omega) (at_most_two Q s t hd z he hb) (res_ne Q hn hd')
    (fun i j hij => two_coordinates (hd i j hij) (he i) (he j))
  simp only [hdeg,sum_const,card_univ,smul_eq_mul] at h
  have ht := h.trans (degree_bound (by omega) Q ha hb' hc)
  have hu : Fintype.card I*k ≤ 8*k-4 := by omega
  have ht' : (Fintype.card I : ℤ) * k ≤ 8*(k : ℤ)-4 := by
    have h₁ : 4 ≤ 8*k := by omega
    have h₂ := Int.ofNat_le.mpr hu
    rw [Nat.cast_sub h₁] at h₂
    exact_mod_cast h₂
  exact FP.Immersion.resultant (Fintype.card I) k (by omega) (by omega) ht'

end Total
end FP.Nonlifting
