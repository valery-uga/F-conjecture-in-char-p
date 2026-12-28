import Four
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Arithmetic and finite-sample arguments for §A.5 of the supplement.
All logarithms here are natural. The field size can be real for most estimates. -/
namespace FP.Asymptotic
open Real Finset
noncomputable section

def β : ℝ := 0.0105
def θ : ℝ := 0.0057
def m (q : ℝ) : ℕ := ⌈2 / β^2 * log (420*q)⌉₊

variable {q : ℝ}

theorem log_initial : log (420 * 140000000) < 25 := by
  apply (log_lt_iff_lt_exp (by norm_num)).mpr
  calc
    _ < (2.71 : ℝ)^25 := by norm_num
    _ ≤ exp 1 ^ 25 := by gcongr; linarith [exp_one_gt_d9]
    _ = exp 25 := by rw [← exp_nat_mul]; norm_num

theorem log_large (hq : 140000000 ≤ q) : 1 ≤ log q :=
  (le_log_iff_exp_le (by linarith : 0 < q)).mpr (by linarith [exp_one_lt_d9])

theorem log420_ge (hq : 140000000 ≤ q) : log q ≤ log (420*q) :=
  log_le_log (by linarith) (by linarith)

theorem m_lower (hq : 140000000 ≤ q) : 8 * log q ≤ m q := by
  apply le_trans _ (Nat.le_ceil _)
  unfold β
  linarith [log_large hq, log420_ge hq]

theorem m_eight (hq : 140000000 ≤ q) : 8 ≤ m q := by
  have h : (8 : ℝ) ≤ m q := by linarith [m_lower hq, log_large hq]
  exact_mod_cast h

theorem m_upper (hq : 140000000 ≤ q) :
    (m q : ℝ) < 2 / β^2 * log (420*q) + 1 := by
  have : 0 ≤ log (420*q) := by linarith [log_large hq, log420_ge hq]
  exact Nat.ceil_lt_add_one (by positivity)

theorem m_ratio (hq : 140000000 ≤ q) :
    (m q : ℝ) / (q+1) < (2 / β^2 * log (420*q) + 1) / q ∧
    (2 / β^2 * log (420*q) + 1) / q < 0.00325 := by
  have hp : 0 < q := by linarith
  constructor
  · calc
      _ ≤ (m q : ℝ) / q := by gcongr; linarith
      _ < _ := (div_lt_div_iff_of_pos_right hp).mpr (m_upper hq)
  · have h := log_le_sub_one_of_pos (show 0 < (420*q)/(420*140000000) by positivity)
    rw [log_div (by positivity) (by positivity)] at h
    apply (div_lt_iff₀ hp).mpr
    unfold β
    have hl := log_initial
    norm_num at h hl ⊢
    linarith

/-- Auxiliary estimate for the difference from the leading logarithmic term. -/
theorem log_remainder (hq : 140000000 ≤ q) :
    |2 * (m q : ℝ) - 4 / β^2 * log q| ≤ 4 / β^2 * log 420 + 2 := by
  have h := m_upper hq
  have l : 2 / β^2 * log (420*q) ≤ (m q : ℝ) := Nat.le_ceil _
  rw [log_mul (by norm_num) (by linarith)] at h l
  unfold β at *
  rw [abs_le]
  constructor <;> linarith [log_nonneg (show (1:ℝ) ≤ 420 by norm_num)]

/-- Failure probability of the sign condition, after a union bound. -/
theorem sign_bound (hq : 140000000 ≤ q) :
    q^2 * (2 / (2:ℝ) ^ (m q)) < 0.000001 := by
  have hp : 0 < q := by linarith
  have hlog : 4 * log q ≤ m q * log 2 := by
    have : (m q : ℝ) * (1/2) ≤ m q * log 2 := by
      gcongr; linarith [log_two_gt_d9]
    linarith [m_lower hq]
  have hpow : q^4 ≤ (2:ℝ) ^ (m q) := by
    have h := exp_le_exp.mpr hlog
    rw [exp_nat_mul, exp_log (by norm_num),
        show (4:ℝ) = (↑(4:ℕ) : ℝ) by norm_num, exp_nat_mul, exp_log hp] at h
    exact h
  calc
    _ ≤ q^2 * (2 / q^4) := by gcongr
    _ = 2 / q^2 := by field_simp
    _ < _ := by
      apply (div_lt_iff₀ (by positivity : 0 < q^2)).mpr
      nlinarith

theorem pair_bound (hq : 140000000 ≤ q) :
    ((q + 1) * q / 2) * (2 * exp (-(m q : ℝ) * β^2 / 2)) ≤ (q + 1) / 420 := by
  have hp : 0 < q := by linarith
  have hl : 2 / β^2 * log (420*q) ≤ (m q : ℝ) := Nat.le_ceil _
  have h : -(m q : ℝ) * β^2 / 2 ≤ -log (420*q) := by unfold β at *; linarith
  calc
    _ ≤ ((q+1)*q/2) * (2 * exp (-log (420*q))) := by gcongr
    _ = _ := by rw [exp_neg, exp_log (by positivity)]; field_simp

/-- The right hand side of the character-sum estimate, before rounding. -/
def errorTerm (j : ℕ) (q : ℝ) : ℝ :=
  4 / (2^j * (q+1)) * (j + (j.choose 2 : ℝ) * ((j:ℝ) - 2)
    + j.choose 4 * (2*√q + 1 + j - 4))

theorem mean_error (hq : 140000000 ≤ q) {j : ℕ} (hj : j = 3 ∨ j = 4 ∨ j = 5) :
    errorTerm j q < 0.0002 := by
  have hp : 0 < q := by linarith
  have hr : 11800 < √q := by nlinarith [sq_sqrt hp.le, sqrt_nonneg q]
  have hr' : 11800 * √q ≤ q := by nlinarith [sq_sqrt hp.le]
  rcases hj with rfl|rfl|rfl <;> unfold errorTerm <;>
    norm_num [Nat.choose] <;> field_simp <;> linarith

def tol (j : ℕ) : ℝ := if j = 3 then 0.014 else if j = 4 then 0.016 else 0.020
def x (j : ℕ) : ℝ := tol j - 0.0002
def v (j : ℕ) : ℝ := if j = 3 then 0.76 else 0.50
def lower (j : ℕ) : ℝ := if j = 3 then 2.24 else if j = 4 then 4.43 else 6.92
def rate (j : ℕ) : ℝ := x j ^ 2 / (2 * (v j + 2 * x j / 3))

theorem mean_and_variance (hq : 140000000 ≤ q) {j : ℕ} (hj : j = 3 ∨ j = 4 ∨ j = 5)
    {ν : ℝ} (hν : |ν - 4/2^j| ≤ errorTerm j q) :
    ν*(2-ν) ≤ v j ∧
    ∀ y : ℝ, tol j ≤ |y - 4/2^j| → x j ≤ |y-ν| := by
  have h := hν.trans_lt (mean_error hq hj)
  constructor
  · rw [abs_lt] at h
    rcases hj with rfl|rfl|rfl <;> norm_num [v] at h ⊢ <;> nlinarith
  · intro y hy
    have hh := abs_sub_le y ν (4/2^j)
    unfold x
    linarith

theorem bernstein_table {j : ℕ} (hj : j = 3 ∨ j = 4 ∨ j = 5) :
    0 < x j ∧ 0 < v j ∧ 2 * x j ≤ v j + 2 * x j / 3 ∧
    lower j ≤ x j ^ 2 / (β^2 * (v j + 2 * x j / 3)) ∧
    (j:ℝ) - 1 + 1/5 ≤ lower j ∧ 0 < rate j ∧
    (j:ℝ) - 1 + 1/5 ≤ 2 / β^2 * rate j := by
  rcases hj with rfl|rfl|rfl <;> norm_num [lower, β, rate, x, v, tol]

/-- Avoid real exponents by extracting a factor of 40 as exp(log(420 q)/5). -/
theorem fifth (hq : 140000000 ≤ q) : 40 ≤ exp (log (420*q)/5) := by
  have hp : 0 < q := by linarith
  by_contra! h
  have hh : exp (log (420*q)/5)^5 ≤ (40:ℝ)^5 := by gcongr
  rw [← exp_nat_mul, show (↑(5:ℕ) : ℝ) * (log (420*q)/5) = log (420*q) by
    push_cast; ring, exp_log (by positivity)] at hh
  linarith

theorem higher_tail (hq : 140000000 ≤ q) {k : ℕ} (hk : k = 2 ∨ k = 3 ∨ k = 4) :
    exp (-(m q : ℝ) * rate (k+1)) ≤ 1 / (420^2 * 40 * q^k) := by
  have hp : 0 < q := by linarith
  have hlog : 0 < log (420*q) := by linarith [log420_ge hq, log_large hq]
  obtain ⟨_, _, _, _, _, hr, hrat⟩ := bernstein_table (j:=k+1) (by omega)
  push_cast at hrat
  have hceil : 2 / β^2 * log (420*q) ≤ (m q : ℝ) := Nat.le_ceil _
  have h1 : k * log (420*q) + log (420*q)/5 ≤ m q * rate (k+1) := by
    linarith only [mul_le_mul_of_nonneg_right hrat hlog.le,
      mul_le_mul_of_nonneg_right hceil hr.le]
  have h2 : (420:ℝ)^2 ≤ 420^k := by
    rcases hk with rfl|rfl|rfl <;> norm_num
  have h3 : 420^2 * 40 * q^k ≤ exp (m q * rate (k+1)) := by
    apply le_trans _ (exp_le_exp.mpr h1)
    rw [exp_add, exp_nat_mul, exp_log (by positivity), mul_pow]
    calc
      _ ≤ (420:ℝ)^k * exp (log (420*q)/5) * q^k := by gcongr; exact fifth hq
      _ = _ := by ring
  rw [neg_mul, exp_neg, one_div]
  exact one_div_le_one_div_of_le (by positivity) h3 |>.trans_eq (one_div _)
    |>.trans' (one_div _).symm.le

/-- Number of tests times the upper bound for their two-sided tail. -/
def higher (n k : ℕ) : ℝ :=
  2^k * ((n+1).choose (k+1) : ℝ) * (2 * exp (-(m n : ℝ) * rate (k+1)))

theorem higher_bound {n k : ℕ} (hn : 140000000 ≤ (n:ℝ)) (hk : k = 2 ∨ k = 3 ∨ k = 4) :
    higher n k ≤ ((n:ℝ)+1) * ((2:ℝ)^(k+1)/(420^2 * 40)) := by
  have hp : 0 < (n:ℝ) := by linarith
  have hc : (n+1).choose (k+1) ≤ (n+1)*n^k := by
    calc
      _ ≤ (n+1).choose (k+1) * (k+1) := Nat.le_mul_of_pos_right _ (by omega)
      _ = (n+1)*n.choose k := (Nat.add_one_mul_choose_eq n k).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.choose_le_pow n k)
  have hc' : ((n+1).choose (k+1) : ℝ) ≤ ((n:ℝ)+1)*(n:ℝ)^k := by exact_mod_cast hc
  unfold higher
  calc
    _ ≤ 2^k * (((n:ℝ)+1)*(n:ℝ)^k) * (2 * (1/(420^2 * 40 * (n:ℝ)^k))) := by
      gcongr; exact higher_tail hn hk
    _ = _ := by rw [pow_succ]; field_simp; ring

def pair (n : ℕ) : ℝ :=
  ((n+1).choose 2 : ℝ) * (2 * exp (-(m n : ℝ) * β^2 / 2))

def badBound : ℝ := 1/420 + 56/(420^2 * 40)

theorem all_tests {n : ℕ} (hn : 140000000 ≤ (n:ℝ)) :
    pair n + higher n 2 + higher n 3 + higher n 4 ≤ ((n:ℝ)+1)*badBound := by
  have hc : ((n+1).choose 2 : ℝ) * (1+1) = ((n:ℝ)+1)*n := by
    have h := (Nat.add_one_mul_choose_eq n 1).symm
    rw [Nat.choose_one_right] at h
    exact_mod_cast h
  have hp : pair n ≤ ((n:ℝ)+1)/420 := by
    unfold pair
    rw [show ((n+1).choose 2 : ℝ) = ((n:ℝ)+1)*n/2 by linarith]
    exact pair_bound hn
  unfold badBound
  linarith only [hp, higher_bound hn (k:=2) (by decide),
    higher_bound hn (k:=3) (by decide), higher_bound hn (k:=4) (by decide)]

/-- The probabilistic method. The inputs are upper bounds on totals over samples,
before simplifying the exponentials or picking a sample. H can be a count. -/
theorem good_sample {Ω : Type*} {s : Finset Ω} (hs : s.Nonempty)
    {n : ℕ} (hn : 140000000 ≤ (n:ℝ)) (B H : Ω → ℕ)
    (hB : ∑ i ∈ s, (B i : ℝ) ≤
      s.card * (pair n + higher n 2 + higher n 3 + higher n 4))
    (hH : ∑ i ∈ s, (H i : ℝ) ≤ s.card * ((n:ℝ)^2 * (2 / (2:ℝ)^(m n)))) :
    ∃ i ∈ s, H i = 0 ∧ ((m n:ℝ) + B i) / ((n:ℝ)+1) < θ / (1+θ) := by
  have hc : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have hn' : 0 < (n:ℝ)+1 := by positivity
  have hb := hB.trans (mul_le_mul_of_nonneg_left (all_tests hn) hc.le)
  have hh := hH.trans_lt (mul_lt_mul_of_pos_left (sign_bound hn) hc)
  have hm := (m_ratio hn).1.trans (m_ratio hn).2
  have hsum : ∑ i ∈ s, (((m n:ℝ) + B i) / ((n:ℝ)+1) + H i) <
      ∑ _i ∈ s, θ / (1+θ) := by
    rw [sum_add_distrib, ← show (∑ i ∈ s, ((m n:ℝ) + B i)) / ((n:ℝ)+1) = ∑ i ∈ s, ((m n:ℝ) + B i) / ((n:ℝ)+1) by simp only [div_eq_mul_inv, sum_mul], sum_add_distrib, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul, add_div, mul_div_assoc]
    have hbb : (∑ i ∈ s, (B i : ℝ)) / ((n:ℝ)+1) ≤ s.card * badBound := by
      apply (div_le_iff₀ hn').mpr
      convert hb using 1
      ring
    have hmc := mul_lt_mul_of_pos_left hm hc
    unfold badBound at hbb
    unfold θ
    norm_num at hbb ⊢
    linarith only [hc, hbb, hh, hmc]
  obtain ⟨i, hi, h⟩ := exists_lt_of_sum_lt hsum
  refine ⟨i, hi, ?_, ?_⟩
  · by_contra hne
    have hpos : (1 : ℝ) ≤ H i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    have h0 : 0 ≤ ((m n:ℝ) + B i) / ((n:ℝ)+1) := by positivity
    unfold θ at h
    norm_num at h
    linarith
  · exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans_lt h

/-- Two recorded contacts per direction and no positive contact off that list. -/
theorem negative_degree {ι : Type*} {n b : ℕ}
    (good : ((m n:ℝ) + b) / ((n:ℝ)+1) < θ / (1+θ))
    {contacts blocks : Finset ι} (sub : blocks ⊆ contacts)
    (many : 2 * ((n:ℝ)+1-m n-b) ≤ blocks.card) (loss : ι → ℝ)
    (other : ∀ i ∈ contacts, loss i ≤ 0)
    (recorded : ∀ i ∈ blocks, loss i ≤ 1-θ-2) :
    2 * ((n:ℝ)-1) + ∑ i ∈ contacts, loss i < 0 := by
  classical
  have h1 := sum_le_sum recorded
  rw [sum_const, nsmul_eq_mul] at h1
  have h2 : ∑ i ∈ contacts \ blocks, loss i ≤ 0 :=
    sum_nonpos fun i hi => other i (mem_sdiff.mp hi).1
  rw [← sum_sdiff sub]
  rw [div_lt_div_iff₀ (by positivity) (by unfold θ; norm_num)] at good
  unfold θ at *
  linarith

/-- The choice of the integer in the cubic character bound. -/
theorem cubic_rounding (hq : 140000000 ≤ q) :
    q / (⌈√q⌉₊:ℝ) + ⌈√q⌉₊ < 2*√q + 1 := by
  have hp : 0 < q := by linarith
  have hs := sqrt_pos_of_pos hp
  have hc := Nat.le_ceil (√q)
  have hu := Nat.ceil_lt_add_one hs.le
  have h : q / (⌈√q⌉₊:ℝ) ≤ √q := by
    rw [div_le_iff₀ (hs.trans_le hc)]
    nlinarith [sq_sqrt hp.le, mul_le_mul_of_nonneg_left hc hs.le]
  linarith

/-- The even-subset expansion of the mean, with the two complete character
sums controlled separately. C is the complete order-four sum. The differences
between complete and incomplete sums account for the omitted zeroes. -/
def CharacterData (j : ℕ) (q ν : ℝ) : Prop :=
  ∃ (P : Fin (j.choose 2) → ℝ) (F C : Fin (j.choose 4) → ℝ),
    (q+1)*ν = 4/2^j * (q+1-j + (∑ i, P i) + ∑ i, F i) ∧
    (∀ i, |P i| ≤ j-2) ∧
    (∀ i, |F i-C i| ≤ j-4) ∧
    (∀ i, |C i| ≤ q / (⌈√q⌉₊:ℝ) + ⌈√q⌉₊)

theorem error_from_sums (hq : 140000000 ≤ q) {j : ℕ} {ν : ℝ}
    (hd : CharacterData j q ν) : |ν - 4/2^j| ≤ errorTerm j q := by
  obtain ⟨P, F, C, h, hP, hF, hC⟩ := hd
  have h2 : |∑ i, P i| ≤ j.choose 2 * ((j:ℝ)-2) := by
    apply (abs_sum_le_sum_abs _ _).trans
    have hh := sum_le_sum (s:=univ) (fun i _ => hP i)
    simpa only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] using hh
  have h4 : |∑ i, F i| ≤ j.choose 4 * (2*√q+1+j-4) := by
    apply (abs_sum_le_sum_abs _ _).trans
    have ht (i) : |F i| ≤ 2*√q+1+j-4 := by
      have hh := abs_add_le (F i - C i) (C i)
      rw [sub_add_cancel] at hh
      linarith only [hh, hF i, hC i, cubic_rounding hq]
    have hh := sum_le_sum (s:=univ) (fun i _ => ht i)
    simpa only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] using hh
  have hp : 0 < q+1 := by linarith
  have he : ν - 4/2^j =
      4 / (2^j * (q+1)) * (-(j:ℝ) + (∑ i, P i) + ∑ i, F i) := by
    field_simp at h ⊢
    linarith
  rw [he, abs_mul, abs_of_pos (show 0 < 4 / ((2:ℝ)^j * (q+1)) by positivity)]
  unfold errorTerm
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_add_le _ _).trans (add_le_add ?_ h4)
  refine (abs_add_le _ _).trans (add_le_add ?_ h2)
  rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

section Sampling

variable {α : Type*} [DecidableEq α] {S : Finset α} {a : α → ℝ}

/-- Elementary symmetric sum of the values on S. -/
def es (S : Finset α) (a : α → ℝ) (k : ℕ) :=
  ∑ T ∈ S.powersetCard k, ∏ i ∈ T, a i

theorem included {i : α} (hi : i ∈ S) (k : ℕ) :
    ∑ T ∈ S.powersetCard (k+1) with i ∈ T, ∏ j ∈ T, a j =
    a i * es (S.erase i) a k := by
  unfold es
  rw [mul_sum]
  refine sum_bij' (fun T _ => T.erase i) (fun T _ => insert i T) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨hT', hiT⟩ := mem_filter.mp hT
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hT'
    exact mem_powersetCard.mpr ⟨erase_subset_erase i hs, by rw [card_erase_of_mem hiT, hc]; simp⟩
  · intro T hT
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hT
    obtain ⟨hs', hni⟩ := subset_erase.mp hs
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi hs',
      by rw [card_insert_of_notMem hni, hc]⟩, mem_insert_self _ _⟩
  · exact fun T hT => insert_erase (mem_filter.mp hT).2
  · exact fun T hT => erase_insert (subset_erase.mp (mem_powersetCard.mp hT).1).2
  · intro T hT
    exact (mul_prod_erase T a (mem_filter.mp hT).2).symm

theorem excluded (i : α) (k : ℕ) :
    ∑ T ∈ S.powersetCard k with i ∉ T, ∏ j ∈ T, a j =
    es (S.erase i) a k := by
  unfold es
  refine sum_congr ?_ (fun _ _ => rfl)
  ext
  simp only [mem_filter, mem_powersetCard, subset_erase]
  tauto

theorem split_es {i : α} (hi : i ∈ S) (k : ℕ) :
    es S a (k+1) = a i * es (S.erase i) a k + es (S.erase i) a (k+1) := by
  rw [← included hi, ← excluded, sum_filter_add_sum_filter_not]
  rfl

theorem incidence (k : ℕ) :
    ∑ i ∈ S, a i * es (S.erase i) a k = (k+1:ℝ) * es S a (k+1) := by
  rw [sum_congr rfl (fun i hi => (included (a:=a) hi k).symm)]
  simp_rw [sum_filter]
  rw [sum_comm]
  unfold es
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro T hT
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hT
  rw [← sum_filter, show S.filter (· ∈ T) = T by ext i; simp; exact fun hi => hs hi,
    sum_const, nsmul_eq_mul, hc]
  push_cast
  rfl

theorem omitted (k : ℕ) :
    ∑ i ∈ S, es (S.erase i) a k = ((S.card:ℝ)-k) * es S a k := by
  cases k with
  | zero => simp [es]
  | succ k =>
    have h := sum_congr (s₂:=S) rfl (fun i hi => split_es (a:=a) hi k)
    rw [sum_const, nsmul_eq_mul, sum_add_distrib, incidence] at h
    push_cast
    linarith

theorem cov_aux (ha : ∀ i ∈ S, 0 ≤ a i) {i j : α} (hi : i ∈ S) (hj : j ∈ S) (k : ℕ) :
    a i * es (S.erase i) a k + a j * es (S.erase j) a k ≤
    a i * es (S.erase j) a k + a j * es (S.erase i) a k := by
  by_cases he : i = j
  · subst i; exact le_rfl
  cases k with
  | zero => simp [es]
  | succ k =>
    have heq : (S.erase i).erase j = (S.erase j).erase i := by ext; simp; tauto
    have hp : 0 ≤ es ((S.erase j).erase i) a k := by
      refine sum_nonneg fun T hT => prod_nonneg fun x hx => ha x ?_
      exact erase_subset _ _ (erase_subset _ _ ((mem_powersetCard.mp hT).1 hx))
    rw [split_es (mem_erase.mpr ⟨Ne.symm he, hj⟩ : j ∈ S.erase i),
      split_es (mem_erase.mpr ⟨he, hi⟩ : i ∈ S.erase j), heq]
    linarith only [mul_nonneg (sq_nonneg (a i - a j)) hp]

theorem covariance (ha : ∀ i ∈ S, 0 ≤ a i) (k : ℕ) :
    S.card * ((k+1:ℝ) * es S a (k+1)) ≤ (∑ i ∈ S, a i) * (((S.card:ℝ)-k) * es S a k) := by
  have h := sum_le_sum (s:=S) fun i hi =>
    sum_le_sum (s:=S) fun j hj => cov_aux ha hi hj k
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul,
    incidence, omitted] at h
  linarith

/-- The sampling-without-replacement product inequality via negative covariance
of a factor with the elementary symmetric function omitting that factor. -/
theorem product_bound (ha : ∀ i ∈ S, 0 ≤ a i) {u : ℝ} (hu : 0 ≤ u)
    (hs : ∑ i ∈ S, a i ≤ S.card * u) {k : ℕ} (hk : k ≤ S.card) :
    es S a k ≤ S.card.choose k * u^k := by
  induction k with
  | zero => simp [es]
  | succ k ih =>
    have hsk : k ≤ S.card := Nat.le_of_succ_le hk
    have hsc : (k:ℝ) ≤ S.card := by exact_mod_cast hsk
    have hp : 0 < (S.card:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hk
    have he : 0 ≤ es S a k :=
      sum_nonneg fun T hT => prod_nonneg fun i hi => ha i ((mem_powersetCard.mp hT).1 hi)
    have hch : (S.card.choose (k+1):ℝ) * (k+1:ℝ) =
        S.card.choose k * ((S.card:ℝ) - k) := by
      have h := congrArg (fun n : ℕ => (n:ℝ)) (Nat.choose_succ_right_eq S.card k)
      push_cast [hsk] at h
      exact h
    apply le_of_mul_le_mul_left _ (show 0 < (S.card:ℝ)*(k+1) by positivity)
    rw [mul_assoc]
    calc
      _ ≤ _ := covariance ha k
      _ ≤ (S.card * u) * (((S.card:ℝ)-k) * (S.card.choose k * u^k)) := by
        have : 0 ≤ (S.card:ℝ)-k := sub_nonneg.mpr hsc
        have hh := ih hsk
        gcongr
      _ = S.card * ((S.card.choose (k+1):ℝ) * (k+1:ℝ)) * u^(k+1) := by
        rw [hch]; ring
      _ = _ := by ring

/-- Markov's inequality for a sum over subsets of fixed size. -/
theorem chernoff {k : ℕ} (hk : k ≤ S.card) {E : Finset (Finset α)}
    (hE : E ⊆ S.powersetCard k) {M d : ℝ}
    (hm : ∑ i ∈ S, exp (a i) ≤ S.card * exp M)
    (he : ∀ T ∈ E, k * d ≤ ∑ i ∈ T, a i) :
    (E.card:ℝ) ≤ S.card.choose k * exp (k * (M-d)) := by
  have hh : ∑ T ∈ E, exp (k*d) ≤ es S (fun i => exp (a i)) k := by
    refine le_trans (b := ∑ T ∈ E, exp (∑ i ∈ T, a i))
      (sum_le_sum fun T hT => exp_le_exp.mpr (he T hT)) ?_
    simp_rw [exp_sum]
    exact sum_le_sum_of_subset_of_nonneg hE
      fun T _ _ => prod_nonneg fun i _ => (exp_pos _).le
  rw [sum_const, nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_right _ (exp_pos ((k:ℝ)*d))
  rw [mul_assoc, ← exp_add, show (k:ℝ)*(M-d)+k*d = k*M by ring, exp_nat_mul M]
  exact hh.trans (product_bound (fun i _ => (exp_pos _).le) (exp_pos _).le hm hk)

theorem exp_four {t : ℝ} (ht : |t| ≤ 1) :
    exp t ≤ 1 + t + t^2/2 + t^3/6 + 5*t^4/96 := by
  have h := (abs_le.mp (Real.exp_bound ht (n:=4) (by decide))).2
  rw [show |t| ^ 4 = t ^ 4 by rw [show 4 = 2*2 by decide, pow_mul, sq_abs, pow_mul]] at h
  norm_num [sum_range_succ, Nat.factorial] at h
  linarith

theorem fair_mgf {t : ℝ} (ht : |t| ≤ 1) :
    exp t + exp (-t) ≤ 2 * exp (t^2/2) := by
  have h : (t^2 / 4 + 1)^2 ≤ exp (t^2/2) := by
    rw [show t^2 / 2 = (↑(2:ℕ):ℝ) * (t^2 / 4) by push_cast; ring, exp_nat_mul]
    gcongr
    exact add_one_le_exp _
  have hn := exp_four (t:=-t) (by rwa [abs_neg])
  linarith only [exp_four ht, hn, h, sq_nonneg (t^2)]

theorem exp_bernstein {t b : ℝ} (ht : |t| ≤ b) (hb : b ≤ 1) :
    exp t ≤ 1 + t + t^2 / (2 * (1-b/3)) := by
  have hb' := (abs_nonneg t).trans ht
  have h1 : t^3 ≤ t^2*b := by
    rw [pow_succ t 2]; exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) ht) (sq_nonneg _)
  have h2 : t^4 ≤ t^2*b^2 := by
    rw [show (4:ℕ)=2+2 by decide, pow_add]
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by rwa [abs_of_nonneg hb'])) (sq_nonneg _)
  have h3 : t^2/2 + t^2*b/6 + 5*(t^2*b^2)/96 ≤ t^2 / (2 * (1-b/3)) := by
    rw [le_div_iff₀ (by linarith : 0 < 2 * (1-b/3))]
    linarith only [show 0 ≤ t^2*b^2 by positivity, show 0 ≤ t^2*b^3 by positivity]
  linarith only [exp_four (ht.trans hb), h1, h2, h3]

theorem two_sided {k : ℕ} (hk : k ≤ S.card) {E : Finset (Finset α)}
    (hE : E ⊆ S.powersetCard k) {M d : ℝ}
    (hp : ∑ i ∈ S, exp (a i) ≤ S.card * exp M)
    (hn : ∑ i ∈ S, exp (-a i) ≤ S.card * exp M)
    (he : ∀ T ∈ E, k * d ≤ |∑ i ∈ T, a i|) :
    (E.card:ℝ) ≤ S.card.choose k * (2 * exp (k * (M-d))) := by
  let good (T : Finset α) := (k:ℝ) * d ≤ ∑ i ∈ T, a i
  have h1 := chernoff hk (Subset.trans (filter_subset good E) hE) hp
    (fun T hT => (mem_filter.mp hT).2)
  have h2 := chernoff (a:=fun i => -a i) (d:=d) hk
    (Subset.trans (filter_subset (fun T => ¬good T) E) hE) hn (by
      intro T hT
      rw [sum_neg_distrib]
      exact (le_abs.mp (he T (mem_filter.mp hT).1)).resolve_left (mem_filter.mp hT).2)
  have h := congrArg (fun n : ℕ => (n:ℝ)) (card_filter_add_card_filter_not (s:=E) good)
  push_cast at h
  linarith only [h, h1, h2]

omit [DecidableEq α] in
theorem bernstein_mgf {s w : ℝ} (hs : 0 ≤ s) (hs' : 2*s ≤ 1) (_hw : 0 ≤ w)
    (ha : ∀ i ∈ S, |a i| ≤ 2) (h0 : ∑ i ∈ S, a i = 0)
    (hv : ∑ i ∈ S, a i ^ 2 ≤ S.card * w) :
    ∑ i ∈ S, exp (s * a i) ≤ S.card * exp (w*s^2/(2*(1-2*s/3))) := by
  let c := s^2/(2*(1-2*s/3))
  have hc : 0 ≤ c := div_nonneg (sq_nonneg _) (by linarith)
  calc
    _ ≤ ∑ i ∈ S, (1 + s * a i + c * a i^2) := by
      refine sum_le_sum fun i hi => ?_
      have hh : |s * a i| ≤ 2*s := by
        rw [abs_mul, abs_of_nonneg hs, mul_comm]
        exact mul_le_mul_of_nonneg_right (ha i hi) hs
      apply (exp_bernstein hh hs').trans_eq
      unfold c
      ring
    _ = S.card + c * ∑ i ∈ S, a i^2 := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, h0]
      simp
    _ ≤ S.card + c * (S.card * w) := by gcongr
    _ = S.card * (w*s^2/(2*(1-2*s/3))+1) := by unfold c; ring
    _ ≤ _ := by gcongr; exact add_one_le_exp _

theorem bernstein {k : ℕ} (hk : k ≤ S.card) {E : Finset (Finset α)}
    (hE : E ⊆ S.powersetCard k) {z w : ℝ}
    (hz : 0 < z) (hw : 0 < w) (hs : 2*z ≤ w + 2*z/3)
    (ha : ∀ i ∈ S, |a i| ≤ 2) (h0 : ∑ i ∈ S, a i = 0)
    (hv : ∑ i ∈ S, a i ^ 2 ≤ S.card * w)
    (he : ∀ T ∈ E, k * z ≤ |∑ i ∈ T, a i|) :
    (E.card:ℝ) ≤ S.card.choose k * (2 * exp (-(k:ℝ) * (z^2/(2*(w+2*z/3))))) := by
  let s := z/(w+2*z/3)
  have sp : 0 < s := by unfold s; positivity
  have su : 2*s ≤ 1 := by
    unfold s
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
    exact hs
  have hp := bernstein_mgf sp.le su hw.le ha h0 hv
  have hn := bernstein_mgf (S:=S) (a:=fun i => -a i) sp.le su hw.le
    (fun i hi => by rw [abs_neg]; exact ha i hi)
    (by rw [sum_neg_distrib, h0, neg_zero]) (by simp only [neg_sq]; exact hv)
  simp only [mul_neg] at hn
  have h := two_sided (a:=fun i => s*a i) (d:=s*z) hk hE hp hn (by
    intro T hT
    rw [← mul_sum, abs_mul, abs_of_pos sp, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (he T hT) sp.le)
  have heq : w*s^2/(2*(1-2*s/3)) - s*z = -(z^2/(2*(w+2*z/3))) := by
    have ht : 0 < 1-2*s/3 := by linarith
    field_simp
    unfold s
    field_simp
    ring
  rw [heq, mul_neg, ← neg_mul] at h
  exact h

omit [DecidableEq α] in
theorem pair_mgf {t : ℝ} (ht : |t| ≤ 1)
    (ha : ∀ i ∈ S, a i = 1 ∨ a i = -1) (h0 : ∑ i ∈ S, a i = 0) :
    ∑ i ∈ S, exp (t * a i) ≤ S.card * exp (t^2/2) := by
  calc
    _ = ∑ i ∈ S, ((exp t + exp (-t))/2 + a i * ((exp t - exp (-t))/2)) := by
      refine sum_congr rfl fun i hi => ?_
      rcases ha i hi with h|h <;> rw [h] <;> simp <;> ring
    _ = S.card * ((exp t + exp (-t))/2) := by
      rw [sum_add_distrib, ← sum_mul, h0, sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [fair_mgf ht]) (Nat.cast_nonneg _)

/-- The population for a pair can be restricted to the forms nonzero at both
parameters. Only balance and the implication from violation to deviation are needed. -/
def PairTest (S : Finset α) (k : ℕ) (E : Finset (Finset α)) : Prop :=
  ∃ U ⊆ S, ∃ f : α → ℝ, k ≤ U.card ∧ E ⊆ U.powersetCard k ∧
    (∀ i ∈ U, f i = 1 ∨ f i = -1) ∧ (∑ i ∈ U, f i = 0) ∧
    ∀ T ∈ E, k * β ≤ |∑ i ∈ T, f i|

theorem pair_test {k : ℕ} {E : Finset (Finset α)} (h : PairTest S k E) :
    (E.card:ℝ) ≤ S.card.choose k * (2 * exp (-(k:ℝ)*β^2/2)) := by
  obtain ⟨U, hU, f, hk, hE, ha, h0, he⟩ := h
  have hp := pair_mgf (show |β| ≤ 1 by norm_num [β]) ha h0
  have hn := pair_mgf (show |-β| ≤ 1 by norm_num [β]) ha h0
  simp only [neg_mul, neg_sq] at hn
  have hc := two_sided (a:=fun i => β * f i) (d:=β*β) hk hE hp hn (by
    intro T hT
    rw [← mul_sum, abs_mul, abs_of_pos (show 0 < β by norm_num [β]), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (he T hT) (by norm_num [β]))
  rw [show (k:ℝ) * (β^2/2-β*β) = -(k:ℝ)*β^2/2 by ring] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.choose_le_choose k (card_le_card hU))) (by positivity))

/-- A binary test needs its empirical interpretation on violating samples and
the character-sum bound for its full-population mean. -/
def HigherTest (S : Finset α) (q : ℝ) (j : ℕ) (E : Finset (Finset α)) : Prop :=
  E ⊆ S.powersetCard (m q) ∧ ∃ (Y : α → ℝ) (ν : ℝ),
    (∀ i ∈ S, Y i = 0 ∨ Y i = 2) ∧ (∑ i ∈ S, Y i = S.card * ν) ∧
    CharacterData j q ν ∧
    ∀ T ∈ E, tol j ≤ |(∑ i ∈ T, Y i) / m q - 4/2^j|

theorem higher_test (hq : 140000000 ≤ q) (hk : m q ≤ S.card) {j : ℕ}
    (hj : j = 3 ∨ j = 4 ∨ j = 5) {E : Finset (Finset α)}
    (h : HigherTest S q j E) :
    (E.card:ℝ) ≤ S.card.choose (m q) * (2 * exp (-(m q:ℝ)*rate j)) := by
  obtain ⟨hE, Y, ν, hY, hm, hchar, he⟩ := h
  have hν := error_from_sums hq hchar
  obtain ⟨hv, hdev⟩ := mean_and_variance hq hj hν
  obtain ⟨hx, hw, hs, _⟩ := bernstein_table hj
  have hm' : 0 < (m q:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide) (m_eight hq)
  have hν' : 0 ≤ ν ∧ ν ≤ 2 := by
    have hh := abs_lt.mp (hν.trans_lt (mean_error hq hj))
    rcases hj with rfl|rfl|rfl <;> constructor <;> linarith
  apply bernstein (a:=fun i => Y i-ν) hk hE hx hw hs
  · intro i hi
    rcases hY i hi with e|e <;> rw [e, abs_le] <;> constructor <;> linarith
  · rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hm, sub_self]
  · calc
      _ = ∑ i ∈ S, (Y i * (2 - 2*ν) + ν^2) := by
        refine sum_congr rfl fun i hi => ?_
        rcases hY i hi with e|e <;> rw [e] <;> ring
      _ = S.card * (ν*(2-ν)) := by
        rw [sum_add_distrib, ← sum_mul, hm, sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)
  · intro T hT
    have hd := mul_le_mul_of_nonneg_left (hdev _ (he T hT)) hm'.le
    rw [← abs_of_pos hm', ← abs_mul, abs_of_pos hm', mul_sub, mul_div_cancel₀ _ hm'.ne'] at hd
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, (mem_powersetCard.mp (hE hT)).2]
    exact hd

/-- One sign for one nonrational quadratic parameter. -/
def SignTest (S : Finset α) (k : ℕ) (E : Finset (Finset α)) : Prop :=
  E ⊆ S.powersetCard k ∧ ∃ U ⊆ S, 2*U.card ≤ S.card ∧ ∀ T ∈ E, T ⊆ U

theorem sign_test {k : ℕ} (hk : k ≤ S.card) {E : Finset (Finset α)}
    (h : SignTest S k E) :
    (E.card:ℝ) ≤ S.card.choose k * (1 / (2:ℝ)^k) := by
  obtain ⟨hE, U, hU, hc, he⟩ := h
  let f : α → ℝ := fun i => if i ∈ U then 1 else 0
  have hf : ∀ i ∈ S, 0 ≤ f i := by intro i _; unfold f; split <;> norm_num
  have hu : ∑ i ∈ S, f i ≤ S.card * (1/2:ℝ) := by
    unfold f
    rw [← sum_filter, show S.filter (· ∈ U) = U by ext i; simp; exact fun hi => hU hi,
      sum_const, nsmul_eq_mul]
    have : (2:ℝ)*U.card ≤ S.card := by exact_mod_cast hc
    linarith
  have hprod := product_bound hf (by norm_num : (0:ℝ) ≤ 1/2) hu hk
  rw [div_pow, one_pow] at hprod
  calc
    _ = ∑ _T ∈ E, (1:ℝ) := by simp
    _ = ∑ T ∈ E, ∏ i ∈ T, f i := by
      refine sum_congr rfl fun T hT => Eq.symm (prod_eq_one ?_)
      intro i hi
      simp [f, he T hT hi]
    _ ≤ es S f k := by
      refine sum_le_sum_of_subset_of_nonneg hE fun T hT _ => ?_
      exact prod_nonneg fun i hi => hf i ((mem_powersetCard.mp hT).1 hi)
    _ ≤ _ := hprod

variable {ι : Type*}

/-- Number of failed tests in a test family. -/
def countBad (I : Finset ι) (E : ι → Finset (Finset α)) (T : Finset α) : ℕ :=
  (I.filter fun i => T ∈ E i).card

theorem count_bound {I : Finset ι} {E : ι → Finset (Finset α)}
    {A : Finset (Finset α)} {p : ℝ}
    (h : ∀ i ∈ I, ((E i).card:ℝ) ≤ A.card * p) :
    ∑ T ∈ A, (countBad I E T:ℝ) ≤ A.card * (I.card * p) := by
  calc
    _ = ∑ T ∈ A, ∑ i ∈ I, if T ∈ E i then (1:ℝ) else 0 := by
      simp only [countBad, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ _i ∈ I, A.card * p := by
      rw [sum_comm]
      refine sum_le_sum fun i hi => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact le_trans (Nat.cast_le.mpr (card_le_card fun T ht => (mem_filter.mp ht).2)) (h i hi)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

theorem m_fits (n : ℕ) (hn : 140000000 ≤ (n:ℝ)) : m n + 2 ≤ n+1 := by
  have h := (m_ratio hn).1.trans (m_ratio hn).2
  rw [div_lt_iff₀ (by positivity)] at h
  have : (m n:ℝ) + 2 ≤ (n:ℝ)+1 := by linarith
  exact_mod_cast this

theorem family_higher {n k : ℕ} (hn : 140000000 ≤ (n:ℝ)) (hS : S.card = n+1)
    (hk : k = 2 ∨ k = 3 ∨ k = 4)
    {I : Finset ι} {E : ι → Finset (Finset α)}
    (hc : I.card = 2^k * (n+1).choose (k+1))
    (ht : ∀ i ∈ I, HigherTest S n (k+1) (E i)) :
    ∑ T ∈ S.powersetCard (m n), (countBad I E T:ℝ) ≤
      (S.powersetCard (m n)).card * higher n k := by
  have hfit : m n ≤ S.card := by rw [hS]; have := m_fits n hn; omega
  unfold higher
  rw [← show (I.card:ℝ) = 2^k * ((n+1).choose (k+1):ℝ) by exact_mod_cast hc]
  refine count_bound fun i hi => ?_
  rw [card_powersetCard]
  exact higher_test hn hfit (by omega) (ht i hi)

/-- The input concerns the actual tests, not their probabilities. G indexes
single-sign tests. I j indexes the intersection tests modulo simultaneous reversal. -/
structure Tests (S : Finset α) (n : ℕ) (G : Finset ι)
    (I : ℕ → Finset ι) (E : ι → Finset (Finset α)) : Prop where
  size : S.card = n+1
  signs : G.card ≤ 2*n^2
  sign : ∀ i ∈ G, SignTest S (m n) (E i)
  pairs : (I 2).card = (n+1).choose 2
  balanced : ∀ i ∈ I 2, PairTest S (m n) (E i)
  tests : ∀ k : ℕ, k = 2 ∨ k = 3 ∨ k = 4 → (I (k+1)).card = 2^k * (n+1).choose (k+1)
  binary : ∀ k : ℕ, k = 2 ∨ k = 3 ∨ k = 4 → ∀ i ∈ I (k+1), HigherTest S n (k+1) (E i)

def failures (I : ℕ → Finset ι) (E : ι → Finset (Finset α)) (T : Finset α) :=
  countBad (I 2) E T + countBad (I 3) E T + countBad (I 4) E T + countBad (I 5) E T

/-- A sample with no sign failures and enough directions for negative degree. -/
theorem exists_sample {n : ℕ} (hn : 140000000 ≤ (n:ℝ))
    {G : Finset ι} {I : ℕ → Finset ι} {E : ι → Finset (Finset α)}
    (ht : Tests S n G I E) :
    ∃ T ∈ S.powersetCard (m n), (∀ i ∈ G, T ∉ E i) ∧
      ((m n:ℝ) + failures I E T) / ((n:ℝ)+1) < θ / (1+θ) := by
  let A := S.powersetCard (m n)
  have hfit : m n ≤ S.card := by rw [ht.size]; have := m_fits n hn; omega
  have hs : A.Nonempty := powersetCard_nonempty.mpr hfit
  have hH : ∑ T ∈ A, (countBad G E T:ℝ) ≤
      A.card * ((n:ℝ)^2 * (2/(2:ℝ)^(m n))) := by
    calc
      _ ≤ A.card * (G.card * (1/(2:ℝ)^(m n))) := by
        refine count_bound fun i hi => ?_
        unfold A
        rw [card_powersetCard]
        exact sign_test hfit (ht.sign i hi)
      _ ≤ A.card * ((2*(n:ℝ)^2) * (1/(2:ℝ)^(m n))) := by
        gcongr
        exact_mod_cast ht.signs
      _ = _ := by ring
  have hP : ∑ T ∈ A, (countBad (I 2) E T:ℝ) ≤ A.card * pair n := by
    unfold pair
    rw [← ht.pairs]
    refine count_bound fun i hi => ?_
    unfold A
    rw [card_powersetCard]
    exact pair_test (ht.balanced i hi)
  have hB : ∑ T ∈ A, (failures I E T:ℝ) ≤
      A.card * (pair n + higher n 2 + higher n 3 + higher n 4) := by
    have h (k : ℕ) (hk : k = 2 ∨ k = 3 ∨ k = 4) :=
      family_higher hn ht.size hk (ht.tests k hk) (ht.binary k hk)
    simp only [failures, Nat.cast_add, sum_add_distrib, mul_add]
    exact add_le_add (add_le_add (add_le_add hP (h 2 (by decide)))
      (h 3 (by decide))) (h 4 (by decide))
  obtain ⟨T, hT, h0, hg⟩ := good_sample hs hn _ _ hB hH
  refine ⟨T, hT, fun i hi hmem => ?_, hg⟩
  exact notMem_empty i (card_eq_zero.mp h0 ▸
    (mem_filter.mpr ⟨hi, hmem⟩ : i ∈ G.filter (fun j => T ∈ E j)))


/-- Choose one parameter of each test and discard it whenever that test fails. -/
theorem retain {Z : Type*} (U : Finset Z) (p : ι → Z) (I : ℕ → Finset ι)
    (E : ι → Finset (Finset α)) (T : Finset α) :
    ∃ R ⊆ U, U.card ≤ R.card + failures I E T ∧
      ∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∀ i ∈ I j, p i ∈ R → T ∉ E i := by
  classical
  let A (j : ℕ) := ((I j).filter (fun i => T ∈ E i)).image p
  let D := A 2 ∪ A 3 ∪ A 4 ∪ A 5
  refine ⟨U \ D, sdiff_subset, ?_, ?_⟩
  · have hD : D.card ≤ failures I E T := by
      have ha (j) : (A j).card ≤ countBad (I j) E T := card_image_le
      unfold D failures
      exact (card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add
          ((card_union_le _ _).trans (Nat.add_le_add (ha 2) (ha 3))) (ha 4))) (ha 5))
    have hsub : U ⊆ U \ D ∪ D := by
      intro x hx
      by_cases hd : x ∈ D <;> simp [hd, hx]
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hD _))
  · intro j hj2 hj5 i hi hmem hfail
    have hA : p i ∈ A j := mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, hfail⟩, rfl⟩
    apply (mem_sdiff.mp hmem).2
    simp only [D, mem_union]
    rcases (show j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl|rfl|rfl|rfl <;> tauto

/-- End of the selection argument. The excluded parameter p i can be any one
of those in test i. The contact formula and the two bounds on contact terms
are explicit hypotheses in the last implication. -/
theorem selection_and_degree {n : ℕ} (hn : 140000000 ≤ (n:ℝ))
    {G : Finset ι} {I : ℕ → Finset ι} {E : ι → Finset (Finset α)}
    (ht : Tests S n G I E)
    {Z : Type*} (eligible : Finset α → Finset Z)
    (helig : ∀ T ∈ S.powersetCard (m n), (eligible T).card + m n = n+1)
    (p : ι → Z) :
    ∃ T ∈ S.powersetCard (m n), ∃ R ⊆ eligible T,
      (∀ i ∈ G, T ∉ E i) ∧
      (∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∀ i ∈ I j, p i ∈ R → T ∉ E i) ∧
      2 * ((n:ℝ)-1) - 2*R.card*(1+θ) < 0 ∧
      ∀ {κ : Type} (contacts blocks : Finset κ) (loss : κ → ℝ),
        blocks ⊆ contacts → 2*R.card ≤ blocks.card →
        (∀ i ∈ contacts, loss i ≤ 0) → (∀ i ∈ blocks, loss i ≤ 1-θ-2) →
        2 * ((n:ℝ)-1) + ∑ i ∈ contacts, loss i < 0 := by
  obtain ⟨T, hT, hsign, hgood⟩ := exists_sample hn ht
  obtain ⟨R, hR, hsize, hvalid⟩ := retain (eligible T) p I E T
  have hh : (n:ℝ)+1 ≤ R.card + (failures I E T:ℝ) + m n := by
    have h : n+1 ≤ R.card + failures I E T + m n := by have := helig T hT; omega
    exact_mod_cast h
  refine ⟨T, hT, R, hR, hsign, hvalid, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by unfold θ; norm_num)] at hgood
    unfold θ at *
    linarith
  · intro κ contacts blocks loss sub hmany hother hblocks
    apply negative_degree hgood sub _ loss hother hblocks
    have : 2*(R.card:ℝ) ≤ blocks.card := by exact_mod_cast hmany
    linarith

end Sampling
end
end FP.Asymptotic

namespace FP.Asymptotic

open Real Finset
noncomputable section

section Expansion

variable {j : ℕ}

/-- z includes the prescribed signs. Zero evaluations never count. -/
def joint (z : Fin j → ℝ) : ℝ :=
  if (∀ i, z i = 1) ∨ (∀ i, z i = -1) then 2 else 0

theorem prod_sign (z : Fin j → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1) :
    ∏ i, (1 + z i) = if ∀ i, z i = 1 then (2:ℝ)^j else 0 := by
  split
  · next h => simp [h]; norm_num
  · next h =>
      push Not at h
      obtain ⟨i, hi⟩ := h
      exact prod_eq_zero (mem_univ i) (by rw [(hz i).resolve_left hi]; norm_num)

theorem even_products (hj : j ≤ 5) (z : Fin j → ℝ) :
    (∏ i, (1 + z i)) + (∏ i, (1 + -z i)) =
      2*(1 + es univ z 2 + es univ z 4) := by
  have h0 : es univ z 0 = 1 := by simp [es]
  rw [prod_one_add, prod_one_add (f:=fun i => -z i), ← sum_add_distrib, ← h0]
  unfold es
  simp only [powersetCard_eq_filter, sum_filter, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have ht' : t.card ≤ j := by simpa using card_le_card (mem_powerset.mp ht)
  rw [prod_neg]
  rcases (show t.card = 0 ∨ t.card = 1 ∨ t.card = 2 ∨ t.card = 3 ∨ t.card = 4 ∨ t.card = 5
    by omega) with h|h|h|h|h|h <;> norm_num [h] <;> ring

theorem expansion (hj : 3 ≤ j ∧ j ≤ 5) (z : Fin j → ℝ)
    (hz : ∀ i, z i = 1 ∨ z i = -1) :
    joint z = 4/2^j * (1 + es univ z 2 + es univ z 4) := by
  have h := even_products hj.2 z
  have hn : ∀ i, -z i = 1 ∨ -z i = -1 := by
    intro i
    rcases hz i with e|e <;> simp [e]
  rw [prod_sign z hz, prod_sign _ hn] at h
  have hiff : (∀ i, -z i = 1) ↔ (∀ i, z i = -1) := forall_congr' fun i => by constructor <;> intro <;> linarith
  rw [if_congr hiff rfl rfl] at h
  have he : (2:ℝ)^j * joint z = 4*(1 + es univ z 2 + es univ z 4) := by
    unfold joint
    by_cases h1 : ∀ i, z i = 1
    · have h2 : ¬ ∀ i, z i = -1 := by
        intro h2
        let i : Fin j := ⟨0, by omega⟩
        linarith [h1 i, h2 i]
      rw [if_pos (Or.inl h1)]
      rw [if_pos h1, if_neg h2] at h
      linarith
    · rw [if_neg h1] at h
      by_cases h2 : ∀ i, z i = -1
      · rw [if_pos (Or.inr h2)]
        rw [if_pos h2] at h
        linarith
      · rw [if_neg (not_or.mpr ⟨h1,h2⟩)]
        rw [if_neg h2] at h
        linarith
  field_simp
  linarith

variable {α : Type*} [DecidableEq α] {S : Finset α} {z : α → Fin j → ℝ}
  {zeroForm : Fin j → α}

def summed (S : Finset α) (z : α → Fin j → ℝ) (J : Finset (Fin j)) :=
  ∑ a ∈ S, ∏ i ∈ J, z a i

/-- Each index has a different zero, and off its unique zero a signed
evaluation is ±1. -/
structure Evaluation (S : Finset α) (z : α → Fin j → ℝ) (zeroForm : Fin j → α) : Prop where
  inj : Function.Injective zeroForm
  mem : ∀ i, zeroForm i ∈ S
  zero : ∀ i, z (zeroForm i) i = 0
  signs : ∀ a ∈ S, ∀ i, a ≠ zeroForm i → z a i = 1 ∨ z a i = -1

theorem omitted_zeros (hz : Evaluation S z zeroForm) (J : Finset (Fin j)) :
    |summed (S \ univ.image zeroForm) z J - summed S z J| ≤ (j:ℝ) - J.card := by
  let W := univ.image zeroForm
  let U := J.image zeroForm
  have hWS : W ⊆ S := image_subset_iff.mpr fun i _ => hz.mem i
  have hUW : U ⊆ W := image_subset_image (subset_univ _)
  have hc : ((W \ U).card:ℝ) = (j:ℝ) - J.card := by
    have h := card_le_card (subset_univ J)
    rw [card_univ, Fintype.card_fin] at h
    rw [card_sdiff_of_subset hUW, card_image_of_injective _ hz.inj,
      card_image_of_injective _ hz.inj, card_univ, Fintype.card_fin, Nat.cast_sub h]
  have hn : summed U z J = 0 := by
    apply sum_eq_zero
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact prod_eq_zero hi (hz.zero i)
  have he : summed (S \ W) z J - summed S z J = -summed (W \ U) z J := by
    unfold summed at *
    linarith only [hn, sum_sdiff (f:=fun a => ∏ i ∈ J, z a i) hWS,
      sum_sdiff (f:=fun a => ∏ i ∈ J, z a i) hUW]
  rw [he, abs_neg, ← hc]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _a ∈ W \ U, (1:ℝ) := by
      refine sum_le_sum fun a ha => ?_
      have haS := hWS (mem_sdiff.mp ha).1
      rw [abs_prod]
      refine prod_le_one (fun i _ => abs_nonneg _) fun i hi => ?_
      have hne : a ≠ zeroForm i := fun h =>
        (mem_sdiff.mp ha).2 (mem_image.mpr ⟨i,hi,h.symm⟩)
      rcases hz.signs a haS i hne with e|e <;> norm_num [e]
    _ = _ := by simp

theorem full_expansion (hj : 3 ≤ j ∧ j ≤ 5) (hz : Evaluation S z zeroForm) :
    ∑ a ∈ S, joint (z a) =
      4/2^j * ((S.card:ℝ)-j +
        (∑ J ∈ univ.powersetCard 2, summed (S \ univ.image zeroForm) z J) +
        ∑ J ∈ univ.powersetCard 4, summed (S \ univ.image zeroForm) z J) := by
  let U := S \ univ.image zeroForm
  have hu : univ.image zeroForm ⊆ S := image_subset_iff.mpr fun i _ => hz.mem i
  have hc : (U.card:ℝ) = S.card - (j:ℝ) := by
    have h := card_le_card hu
    rw [card_image_of_injective _ hz.inj, card_univ, Fintype.card_fin] at h
    unfold U
    rw [card_sdiff_of_subset hu, card_image_of_injective _ hz.inj, card_univ,
      Fintype.card_fin, Nat.cast_sub h]
  have hz0 : ∑ a ∈ univ.image zeroForm, joint (z a) = 0 := by
    apply sum_eq_zero
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    unfold joint
    apply if_neg
    rintro (h|h) <;> have hh := h i <;> rw [hz.zero] at hh <;> norm_num at hh
  have hexp (a) (ha : a ∈ U) :
      joint (z a) = 4/2^j*(1+es univ (z a) 2+es univ (z a) 4) := by
    apply expansion hj
    intro i
    exact hz.signs a (mem_sdiff.mp ha).1 i fun e =>
      (mem_sdiff.mp ha).2 (mem_image.mpr ⟨i,mem_univ _,e.symm⟩)
  have he (k : ℕ) : ∑ a ∈ U, es univ (z a) k = ∑ J ∈ univ.powersetCard k, summed U z J :=
    sum_comm
  rw [← sum_sdiff hu, hz0, add_zero, sum_congr rfl hexp, ← mul_sum,
    sum_add_distrib, sum_add_distrib, he, he, sum_const, nsmul_eq_mul, mul_one, hc]

def index (j k : ℕ) :
    Fin (j.choose k) ≃ ↥((univ : Finset (Fin j)).powersetCard k) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

theorem reindex (k : ℕ) (f : Finset (Fin j) → ℝ) :
    ∑ i, f (index j k i) = ∑ J ∈ univ.powersetCard k, f J := by
  rw [← sum_attach ((univ : Finset (Fin j)).powersetCard k)]
  exact (index j k).sum_comp (fun J => f J)

theorem character_data (hj : 3 ≤ j ∧ j ≤ 5) (hz : Evaluation S z zeroForm)
    {q ν : ℝ} (hS : (S.card:ℝ) = q+1)
    (hν : ∑ a ∈ S, joint (z a) = S.card * ν)
    (h2 : ∀ J : Finset (Fin j), J.card = 2 → summed S z J = 0)
    (h4 : ∀ J : Finset (Fin j), J.card = 4 →
      |summed S z J| ≤ q / (⌈√q⌉₊:ℝ) + ⌈√q⌉₊) :
    CharacterData j q ν := by
  let U := S \ univ.image zeroForm
  refine ⟨fun i => summed U z (index j 2 i), fun i => summed U z (index j 4 i),
    fun i => summed S z (index j 4 i), ?_, ?_, ?_, ?_⟩
  · rw [reindex 2 (summed U z), reindex 4 (summed U z), ← hS, ← hν]
    exact full_expansion hj hz
  · intro i
    have hJ := (mem_powersetCard.mp (index j 2 i).property).2
    have h := omitted_zeros hz (index j 2 i)
    rw [h2 _ hJ, sub_zero, hJ] at h
    norm_num at h
    exact h
  · intro i
    have h := omitted_zeros hz (index j 4 i)
    rw [(mem_powersetCard.mp (index j 4 i).property).2] at h
    norm_num at h
    exact h
  · intro i
    exact h4 _ (mem_powersetCard.mp (index j 4 i).property).2

end Expansion

section Projective
open FP.Four

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {α : Type*} [DecidableEq α] {S : Finset α} {L : α → F × F}
  {j : ℕ} {v : Fin j → F × F} {e : Fin j → ℝ}

local notation "χ" => quadraticChar F
local notation "Q" => Fintype.card F

/-- A full collection of representatives of projective linear forms. -/
structure Representatives (S : Finset α) (L : α → F × F) : Prop where
  card : S.card = Fintype.card F + 1
  cover : ∀ A : F × F, A ≠ (0,0) → ∃ a ∈ S, ∃ r : F, r ≠ 0 ∧
    ∀ w : F × F, atPoint (L a) w = r * atPoint A w

def signed (L : α → F × F) (v : Fin j → F × F) (e : Fin j → ℝ) (a : α) (i : Fin j) :=
  e i * (χ (atPoint (L a) (v i)) : ℝ)

omit [Fintype F] [DecidableEq F] [DecidableEq α] in
theorem two_coords {b c : F × F} (hbc : det b c ≠ 0) (x : F) :
    ∃ A, atPoint A b = 1 ∧ atPoint A c = 1*x := by
  refine ⟨((c.2 - x*b.2)/det b c, (x*b.1-c.1)/det b c), ?_, ?_⟩ <;>
    unfold atPoint <;> field_simp <;> unfold det <;> ring

omit [DecidableEq F] in
theorem affine_chart (hS : Representatives S L) {b c : F × F} {u : F} (hu : u ≠ 0)
    {A : F → F × F}
    (hb : ∀ x, atPoint (A x) b = 1) (hc : ∀ x, atPoint (A x) c = u*x) :
    ∃ (f : F → α) (r : F → F) (a : α), Function.Injective f ∧
      a ∈ S ∧ atPoint (L a) b = 0 ∧ S.erase a = univ.image f ∧
      (∀ x, r x ≠ 0) ∧ (∀ x w, atPoint (L (f x)) w = r x * atPoint (A x) w) := by
  have h (x : F) : A x ≠ (0,0) := by
    intro h
    have := hb x
    simp [h, atPoint] at this
  choose f hf r hr he using fun x => hS.cover (A x) (h x)
  have he' (x) : atPoint (L (f x)) b = r x := by rw [he, hb, mul_one]
  have hinj : Function.Injective f := by
    intro x y hxy
    have h₁ : r x = r y := by rw [← he', hxy, he']
    have h₂ := congrArg (fun i => atPoint (L i) c) hxy
    rw [he, he, h₁, hc, hc] at h₂
    exact mul_left_cancel₀ hu (mul_left_cancel₀ (hr y) h₂)
  have hsub : univ.image f ⊆ S := image_subset_iff.mpr fun x _ => hf x
  have him : (univ.image f).card = Q := by rw [card_image_of_injective _ hinj, card_univ]
  have hz : ∃ a ∈ S, atPoint (L a) b = 0 := by
    have hne : (b.2, -b.1) ≠ (0,0) := by
      intro h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp at h1 h2
      have := hb 0
      simp [atPoint, h1, h2] at this
    obtain ⟨a,ha,t,_,ht⟩ := hS.cover _ hne
    exact ⟨a,ha,by rw [ht]; unfold atPoint; ring⟩
  obtain ⟨a,ha,ha0⟩ := hz
  refine ⟨f,r,a,hinj,ha,ha0,?_,hr,he⟩
  have hna : a ∉ univ.image f := by
    intro ham
    obtain ⟨x,_,rfl⟩ := mem_image.mp ham
    exact hr x ((he' x).symm.trans ha0)
  symm
  apply eq_of_subset_of_card_le (subset_erase.mpr ⟨hsub,hna⟩)
  rw [card_erase_of_mem ha, hS.card, him]
  omega

theorem evaluation (hS : Representatives S L) (hj : 2 ≤ j)
    (hv : ∀ i k, i ≠ k → det (v i) (v k) ≠ 0)
    (he : ∀ i, e i = 1 ∨ e i = -1) :
    ∃ zeroForm, Evaluation S (signed L v e) zeroForm := by
  have h (i : Fin j) : ∃ a ∈ S, atPoint (L a) (v i) = 0 ∧
      ∀ c ∈ S, c ≠ a → atPoint (L c) (v i) ≠ 0 := by
    obtain ⟨k,hk⟩ : ∃ k : Fin j, i ≠ k := by
      by_cases hi : i.val = 0
      · exact ⟨⟨1,by omega⟩,by intro h; rw [h] at hi; contradiction⟩
      · exact ⟨⟨0,by omega⟩,by intro h; rw [h] at hi; contradiction⟩
    choose A hA hB using two_coords (hv i k hk)
    obtain ⟨f,r,a,_,ha,h0,her,hr,hrv⟩ := affine_chart hS one_ne_zero hA hB
    refine ⟨a,ha,h0,?_⟩
    intro c hc hne
    have hmem : c ∈ S.erase a := mem_erase.mpr ⟨hne,hc⟩
    rw [her] at hmem
    obtain ⟨x,_,rfl⟩ := mem_image.mp hmem
    rw [hrv,hA,mul_one]
    exact hr x
  choose z hz h0 hn using h
  refine ⟨z,?_,hz,?_,?_⟩
  · intro i k heq
    by_contra hne
    obtain ⟨A,hA,hB⟩ := two_coords (hv i k hne) 0
    obtain ⟨a,ha,r,hr,hl⟩ := hS.cover A (by
      intro hh; simp [hh,atPoint] at hA)
    have hka : a = z k := by
      by_contra hne'
      exact hn k a ha hne' (by rw [hl,hB]; simp)
    have hia : atPoint (L a) (v i) = 0 := by rw [hka, ← heq, h0]
    rw [hl,hA,mul_one] at hia
    exact hr hia
  · intro i
    simp [signed,h0]
  · intro a ha i hne
    have hsign := quadraticChar_dichotomy (hn i a ha hne)
    unfold signed
    rcases he i with h|h <;> rcases hsign with e'|e' <;> simp [h,e']

theorem complete_pair (hF : ringChar F ≠ 2) (hS : Representatives S L)
    (hv : ∀ i k, i ≠ k → det (v i) (v k) ≠ 0)
    (J : Finset (Fin j)) (hJ : J.card = 2) : summed S (signed L v e) J = 0 := by
  obtain ⟨i,k,hik,rfl⟩ := card_eq_two.mp hJ
  choose A hA hB using two_coords (hv i k hik)
  obtain ⟨f,r,a,hi,ha,h0,her,hr,hrv⟩ := affine_chart hS one_ne_zero hA hB
  unfold summed
  simp only [prod_insert (show i ∉ ({k} : Finset _) by simp [hik]), prod_singleton]
  rw [← sum_erase_add _ _ ha, her, sum_image hi.injOn]
  have hm (x : F) : signed L v e (f x) i * signed L v e (f x) k =
      (e i * e k) * (χ x:ℝ) := by
    have hrr : (χ (r x):ℝ)^2 = 1 := by exact_mod_cast quadraticChar_sq_one (hr x)
    simp only [signed, hrv, hA, hB, mul_one, one_mul, map_mul, Int.cast_mul]
    linear_combination (e i * e k * (χ x:ℝ)) * hrr
  simp_rw [hm]
  have hsum : ∑ x : F, (χ x:ℝ) = 0 := by exact_mod_cast quadraticChar_sum_zero hF
  rw [← mul_sum, hsum]
  simp [signed,h0]

theorem complete_four (hF : ringChar F ≠ 2) (hS : Representatives S L)
    (hv : ∀ i k, i ≠ k → det (v i) (v k) ≠ 0)
    (he : ∀ i, e i = 1 ∨ e i = -1)
    (J : Finset (Fin j)) (hJ : J.card = 4) :
    |summed S (signed L v e) J| ≤
      (Q:ℝ) / (⌈√(Q:ℝ)⌉₊:ℝ) + ⌈√(Q:ℝ)⌉₊ := by
  obtain ⟨i,k,b,c,hik,hib,hic,hkb,hkc,hbc,rfl⟩ := card_eq_four.mp hJ
  obtain ⟨u,t,w,l,hu,ht,hw,_,_,h⟩ :=
    coordinates (hv i k hik) (hv i b hib) (hv i c hic) (hv k b hkb) (hv k c hkc) (hv b c hbc)
  choose A hA hB hC hD using h
  obtain ⟨f,r,a,hi,ha,h0,her,hr,hrv⟩ := affine_chart hS hu hA hB
  unfold summed
  simp only [prod_insert (show i ∉ ({k,b,c} : Finset _) by simp [hik,hib,hic]),
    prod_insert (show k ∉ ({b,c} : Finset _) by simp [hkb,hkc]),
    prod_insert (show b ∉ ({c} : Finset _) by simp [hbc]), prod_singleton]
  rw [← sum_erase_add _ _ ha, her, sum_image hi.injOn]
  let D : ℝ := e i * e k * e b * e c * χ u * χ t * χ w
  have hm (x : F) : signed L v e (f x) i * (signed L v e (f x) k *
        (signed L v e (f x) b * signed L v e (f x) c)) =
      D * (χ (x*(x-1)*(x-l)):ℝ) := by
    have hrr : (χ (r x):ℝ)^2 = 1 := by exact_mod_cast quadraticChar_sq_one (hr x)
    have hr4 : (χ (r x):ℝ)^4 = 1 := by rw [show 4 = 2*2 by decide, pow_mul, hrr, one_pow]
    unfold D
    simp only [signed, hrv, hA, hB, hC, hD, mul_one, map_mul, Int.cast_mul]
    linear_combination (e i * e k * e b * e c * (χ u:ℝ) * χ t * χ w *
      χ x * χ (x-1) * χ (x-l)) * hr4
  simp_rw [hm]
  have hsum : ∑ x : F, (χ (x*(x-1)*(x-l)):ℝ) = (cubicSum l:ℝ) := by
    simp [cubicSum]
  have hzero : signed L v e a i = 0 := by simp [signed,h0]
  have hd : |D| = 1 := by
    have hs (a : F) (ha : a ≠ 0) : |(χ a:ℝ)| = 1 := by
      rcases quadraticChar_dichotomy ha with e'|e' <;> norm_num [e']
    have hsg (a) : |e a| = 1 := by rcases he a with e'|e' <;> norm_num [e']
    simp only [D, abs_mul, hs _ hu, hs _ ht, hs _ hw, hsg, one_mul]
  rw [← mul_sum, hsum, hzero, zero_mul, add_zero, abs_mul, hd, one_mul]
  let m := ⌈√(Q:ℝ)⌉₊
  have hq : 0 < (Q:ℝ) := by exact_mod_cast Fintype.card_pos
  have hm' : 0 < (m:ℝ) := (sqrt_pos_of_pos hq).trans_le (Nat.le_ceil _)
  have hc : (m:ℝ) * |(cubicSum l:ℝ)| ≤ (Q:ℝ) + (m:ℝ)^2 := by
    exact_mod_cast cubic_estimate hF l m
  change _ ≤ (Q:ℝ) / m + m
  field_simp
  linarith

/-- Higher-test input from actual signed evaluations. No character estimate
or mean hypothesis is required here. -/
theorem signed_test (hF : ringChar F ≠ 2) (hS : Representatives S L)
    (hj : 3 ≤ j ∧ j ≤ 5)
    (hv : ∀ i k, i ≠ k → det (v i) (v k) ≠ 0)
    (he : ∀ i, e i = 1 ∨ e i = -1)
    {E : Finset (Finset α)} (hE : E ⊆ S.powersetCard (m Q))
    (hviol : ∀ T ∈ E, tol j ≤ |(∑ a ∈ T, joint (signed L v e a)) / m Q - 4/2^j|) :
    HigherTest S Q j E := by
  obtain ⟨zeroForm,hz⟩ := evaluation hS (by omega) hv he
  let ν := (∑ a ∈ S, joint (signed L v e a)) / S.card
  have hs : (S.card:ℝ) = (Q:ℝ)+1 := by exact_mod_cast hS.card
  have hν : ∑ a ∈ S, joint (signed L v e a) = S.card * ν := by
    unfold ν
    rw [mul_div_cancel₀ _ (show (S.card:ℝ) ≠ 0 by rw [hs]; positivity)]
  refine ⟨hE, fun a => joint (signed L v e a), ν, ?_, hν, ?_, hviol⟩
  · intro a _
    dsimp only [joint]
    split <;> simp
  · exact character_data hj hz hs hν (complete_pair hF hS hv) (complete_four hF hS hv he)

theorem pair_identity (z : Fin 2 → ℝ) (h : ∀ i, z i = 1 ∨ z i = -1) :
    joint z = 1 + ∏ i, z i := by
  rcases h 0 with h0|h0 <;> rcases h 1 with h1|h1 <;>
    norm_num [joint, Fin.prod_univ_two, Fin.forall_fin_two, h0, h1]

/-- Restriction to the forms nonzero at both parameters. -/
theorem signed_pair (hF : ringChar F ≠ 2) (hS : Representatives S L)
    (hq : 140000000 ≤ (Q:ℝ)) {v : Fin 2 → F × F} {e : Fin 2 → ℝ}
    (hv : ∀ i k, i ≠ k → det (v i) (v k) ≠ 0)
    (he : ∀ i, e i = 1 ∨ e i = -1)
    {E : Finset (Finset α)} (hE : E ⊆ S.powersetCard (m Q))
    (hel : ∀ T ∈ E, ∀ a ∈ T, ∀ i, signed L v e a i ≠ 0)
    (hviol : ∀ T ∈ E, β ≤ |(∑ a ∈ T, joint (signed L v e a)) / m Q - 1|) :
    PairTest S (m Q) E := by
  obtain ⟨zeroForm,hz⟩ := evaluation hS (by decide) hv he
  let U := S \ univ.image zeroForm
  let f (a) := ∏ i, signed L v e a i
  have hsign (a) (ha : a ∈ U) : ∀ i, signed L v e a i = 1 ∨ signed L v e a i = -1 := by
    intro i
    exact hz.signs a (mem_sdiff.mp ha).1 i fun h =>
      (mem_sdiff.mp ha).2 (mem_image.mpr ⟨i,mem_univ _,h.symm⟩)
  have hu : E ⊆ U.powersetCard (m Q) := by
    intro T hT
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp (hE hT)
    refine mem_powersetCard.mpr ⟨fun a ha => mem_sdiff.mpr ⟨hsub ha, ?_⟩,hc⟩
    intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hel T hT _ ha i (hz.zero i)
  refine ⟨U, sdiff_subset, f, ?_,hu,?_,?_,?_⟩
  · have hsub : univ.image zeroForm ⊆ S := image_subset_iff.mpr fun i _ => hz.mem i
    unfold U
    rw [card_sdiff_of_subset hsub, card_image_of_injective _ hz.inj, card_univ,
      Fintype.card_fin, hS.card]
    have := m_fits Q hq
    omega
  · intro a ha
    unfold f
    rw [Fin.prod_univ_two]
    rcases hsign a ha 0 with h0|h0 <;> rcases hsign a ha 1 with h1|h1 <;> norm_num [h0,h1]
  · have h := omitted_zeros hz univ
    rw [complete_pair hF hS hv _ (by simp), sub_zero, card_univ, Fintype.card_fin] at h
    norm_num at h
    exact h
  · intro T hT
    have hm : 0 < (m Q:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide) (m_eight hq)
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp (hu hT)
    have hd := mul_le_mul_of_nonneg_left (hviol T hT) hm.le
    rw [← abs_of_pos hm, ← abs_mul, abs_of_pos hm, mul_sub, mul_div_cancel₀ _ hm.ne', mul_one] at hd
    have heq : ∑ a ∈ T, joint (signed L v e a) = (m Q:ℝ) + ∑ a ∈ T, f a := by
      rw [sum_congr rfl (fun a ha => pair_identity _ (hsign a (hsub ha))), sum_add_distrib,
        sum_const, nsmul_eq_mul, hc, mul_one]
    rw [heq, add_sub_cancel_left] at hd
    exact hd

/-- A projective sign test in a quadratic field K. The hypothesis says that
every nonzero element of K is represented by a multiple of one evaluation
by a nonzero base-field scalar, which has quadratic character +1 in K. -/
def ExtensionTest (S : Finset α) (F K : Type*) [Field F] [Fintype F]
    [Field K] [Fintype K] [DecidableEq K] (E : Finset (Finset α)) : Prop :=
  E ⊆ S.powersetCard (m (Fintype.card F)) ∧
    ∃ (A : α → K) (scale : F → K) (ε : ℤ), Sign ε ∧
    (∀ r, r ≠ 0 → quadraticChar K (scale r) = 1) ∧
    (∀ x : K, x ≠ 0 → ∃ a ∈ S, ∃ r : F, r ≠ 0 ∧ x = scale r * A a) ∧
    ∀ T ∈ E, ∀ a ∈ T, quadraticChar K (A a) = ε

omit [DecidableEq F] in
theorem extension_sign {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hK : ringChar K ≠ 2) (hq : Fintype.card K = Q^2) (hS : S.card = Q+1)
    {E : Finset (Finset α)} (hE : ExtensionTest S F K E) : SignTest S (m Q) E := by
  classical
  obtain ⟨hsub,A,scale,ε,hε,hs,hc,hfail⟩ := hE
  let U := S.filter fun a => quadraticChar K (A a) = ε
  let D : Finset K := univ.erase 0
  let C := D.filter fun x => quadraticChar K x ≠ ε
  have hcC : (2:ℤ)*C.card = D.card := by
    have hbal : ∑ x ∈ D, quadraticChar K x = 0 := by
      have h := sum_erase_add univ (quadraticChar K) (mem_univ 0)
      rw [MulChar.map_zero, add_zero, quadraticChar_sum_zero hK] at h
      exact h
    have ht : ∑ x ∈ D, (if quadraticChar K x ≠ ε then (2:ℤ) else 0) =
        ∑ x ∈ D, (1 - ε * quadraticChar K x) := by
      refine sum_congr rfl fun x hx => ?_
      have hx' := quadraticChar_dichotomy (mem_erase.mp hx).1
      rcases hε with h|h <;> rcases hx' with h'|h' <;> norm_num [h,h']
    rw [← sum_filter, sum_const, nsmul_eq_mul, sum_sub_distrib, ← mul_sum, hbal,
      sum_const, nsmul_eq_mul] at ht
    unfold C
    linarith
  let R : Finset F := univ.erase 0
  have hsubC : C ⊆ ((S \ U) ×ˢ R).image (fun t => scale t.2 * A t.1) := by
    intro x hx
    obtain ⟨hx,hbad⟩ := mem_filter.mp hx
    obtain ⟨a,ha,r,hr,hx'⟩ := hc x (mem_erase.mp hx).1
    refine mem_image.mpr ⟨(a,r),mem_product.mpr ⟨mem_sdiff.mpr ⟨ha,?_⟩,
      mem_erase.mpr ⟨hr,mem_univ _⟩⟩,hx'.symm⟩
    intro ha'
    exact hbad (by rw [hx',map_mul,hs _ hr,one_mul,(mem_filter.mp ha').2])
  have hh := (card_le_card hsubC).trans card_image_le
  have hr : R.card = Q - 1 := by simp [R]
  have hd : D.card = Q^2 - 1 := by simp [D,hq]
  rw [card_product, hr, card_sdiff_of_subset (show U ⊆ S from filter_subset _ _)] at hh
  have hpos : 1 < Q := Fintype.one_lt_card
  have hnat : 2*C.card = D.card := by exact_mod_cast hcC
  rw [hd] at hnat
  have hq2 : (Q+1)*(Q-1) = Q^2-1 := by
    rw [Nat.mul_sub, mul_one, add_mul, one_mul, sq]
    omega
  have hle : Q+1 ≤ 2*(S.card-U.card) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < Q-1 by omega)
    rw [hq2, ← hnat, mul_assoc]
    exact Nat.mul_le_mul_left _ hh
  refine ⟨hsub,U,filter_subset _ _,by omega,?_⟩
  intro T ht a ha
  exact mem_filter.mpr ⟨(mem_powersetCard.mp (hsub ht)).1 ha,hfail T ht a ha⟩

/-- An event is counted only on eligible samples that violate the stated
intersection bound. No assumption on the event probability is made. -/
def SignedEvent (S : Finset α) (L : α → F × F) (j : ℕ) (E : Finset (Finset α)) : Prop :=
  E ⊆ S.powersetCard (m Q) ∧
  ∃ (v : Fin j → F × F) (e : Fin j → ℝ),
    (∀ i k, i ≠ k → det (v i) (v k) ≠ 0) ∧
    (∀ i, e i = 1 ∨ e i = -1) ∧
    (∀ T ∈ E, ∀ a ∈ T, ∀ i, signed L v e a i ≠ 0) ∧
    ∀ T ∈ E, (if j = 2 then β else tol j) ≤
      |(∑ a ∈ T, joint (signed L v e a)) / m Q - 4/2^j|

theorem tests_of_signed {K : Type*} [Field K] [Fintype K] [DecidableEq K] {ι : Type*}
    {G : Finset ι} {I : ℕ → Finset ι} {E : ι → Finset (Finset α)}
    (hF : ringChar F ≠ 2) (hK : ringChar K ≠ 2) (hcard : Fintype.card K = Q^2)
    (hS : Representatives S L) (hq : 140000000 ≤ (Q:ℝ))
    (hg : G.card ≤ 2*Q^2)
    (hg' : ∀ i ∈ G, ExtensionTest S F K (E i))
    (hp : (I 2).card = (Q+1).choose 2)
    (hc : ∀ k : ℕ, k = 2 ∨ k = 3 ∨ k = 4 → (I (k+1)).card = 2^k * (Q+1).choose (k+1))
    (hs : ∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∀ i ∈ I j, SignedEvent S L j (E i)) :
    Tests S Q G I E := by
  refine ⟨hS.card,hg,fun i hi => extension_sign hK hcard hS.card (hg' i hi),hp,?_,hc,?_⟩
  · intro i hi
    obtain ⟨hsub,v,e,hv,he,hel,hviol⟩ := hs 2 (by decide) (by decide) i hi
    apply signed_pair hF hS hq hv he hsub hel
    norm_num at hviol
    exact hviol
  · intro k hk i hi
    obtain ⟨hsub,v,e,hv,he,_,hviol⟩ := hs (k+1) (by omega) (by omega) i hi
    apply signed_test hF hS (by omega) hv he hsub
    simpa only [if_neg (show k+1 ≠ 2 by omega)] using hviol

omit [DecidableEq F] in
theorem base_sign {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hF : ringChar F ≠ 2) (hK : ringChar K ≠ 2) (hcard : Fintype.card K = Q^2)
    (σ : F →+* K) (r : F) (hr : r ≠ 0) : quadraticChar K (σ r) = 1 := by
  have hne : σ r ≠ 0 := fun e => hr (σ.injective (e.trans (map_zero σ).symm))
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  let k := Q/2
  have hk : Q = 2*k+1 := by unfold k; omega
  have hq : Q^2/2 = (Q-1)*(k+1) := by
    rw [hk, show 2*k+1-1 = 2*k by omega]
    have hh : (2*k+1)^2 = 2*(2*k*(k+1))+1 := by ring
    rw [hh]
    omega
  rw [quadraticChar_eq_pow_of_char_ne_two hK hne, hcard, hq, pow_mul,
    ← map_pow, FiniteField.pow_card_sub_one_eq_one r hr, map_one, one_pow, if_pos rfl]

omit [DecidableEq F] [DecidableEq α] in
theorem extension_test {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hF : ringChar F ≠ 2) (hK : ringChar K ≠ 2) (hcard : Fintype.card K = Q^2)
    (hS : Representatives S L) (σ : F →+* K) (t : K) (ht : ∀ u : F, t ≠ σ u)
    {ε : ℤ} (hε : Sign ε)
    {E : Finset (Finset α)} (hE : E ⊆ S.powersetCard (m Q))
    (he : ∀ T ∈ E, ∀ a ∈ T, quadraticChar K (σ (L a).1 + t * σ (L a).2) = ε) :
    ExtensionTest S F K E := by
  let g : F × F → K := fun p => σ p.1 + t * σ p.2
  have hinj : Function.Injective g := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    change σ a + t * σ b = σ c + t * σ d at h
    by_cases hbd : b = d
    · subst d
      exact Prod.ext (σ.injective (add_right_cancel h)) rfl
    · exfalso
      apply ht ((c-a)/(b-d))
      rw [map_div₀, map_sub, map_sub]
      apply (eq_div_iff (sub_ne_zero.mpr (σ.injective.ne hbd))).mpr
      linear_combination h
  have hbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj,by rw [Fintype.card_prod,hcard,sq]⟩
  refine ⟨hE,fun a => g (L a),σ,ε,hε,base_sign hF hK hcard σ,?_,he⟩
  intro x hx
  obtain ⟨A,rfl⟩ := hbij.2 x
  have hA : A ≠ (0,0) := by intro e; simp [g,e] at hx
  obtain ⟨a,ha,r,hr,h⟩ := hS.cover A hA
  have h1 := h (1,0)
  have h2 := h (0,1)
  simp [atPoint] at h1 h2
  refine ⟨a,ha,r⁻¹,inv_ne_zero hr,?_⟩
  have hnr : σ r ≠ 0 := fun e => hr (σ.injective (e.trans (map_zero σ).symm))
  dsimp only [g]
  rw [h1,h2,map_mul,map_mul,map_inv₀]
  field_simp

end Projective
end
end FP.Asymptotic
