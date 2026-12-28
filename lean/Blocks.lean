import Mathlib.Tactic.Tauto
import Four
import Intersection
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
§3.1. We use the explicit labels in (sections). The index none denotes
infinity and the section S^d. The index some i gives (T-iS)^d. The
Boolean records whether a section is negated. All counts below are
counts of labels, not counts of linear forms.
-/
namespace FP.Blocks
open FP.Four Finset Polynomial

abbrev Label (F : Type*) := Option F × Bool

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "χ" => quadraticChar F
local notation "q" => Fintype.card F

def eps (b : Bool) : ℤ := if b then 1 else -1

theorem eps_sign (b : Bool) : Sign (eps b) := by cases b <;> simp [eps,Sign]

def pt : Option F → F × F
  | none => (0,1)
  | some z => (1,z)

def coeff : Option F → F × F
  | none => (1,0)
  | some i => (-i,1)

def ev (z i : Option F) := atPoint (coeff i) (pt z)

omit [Fintype F] [DecidableEq F] in
theorem ev_zero (z i : Option F) : ev z i = 0 ↔ z = i := by
  cases z <;> cases i <;> simp [ev, atPoint, pt, coeff, neg_add_eq_sub, sub_eq_zero]

omit [Fintype F] [DecidableEq F] in
theorem independent {i j : Option F} (h : i ≠ j) : det (coeff i) (coeff j) ≠ 0 := by
  cases i <;> cases j <;> simp_all [det, coeff, neg_add_eq_zero]

omit [Fintype F] [DecidableEq F] in
theorem different {i j : Option F} (h : i ≠ j) : det (pt i) (pt j) ≠ 0 := by
  cases i <;> cases j <;> simp_all [det, pt, sub_eq_zero, ne_comm]

def val (z : Option F) (L : Label F) := eps L.2 * χ (ev z L.1)

def block (z : Option F) (s : ℤ) := univ.filter (fun L : Label F => val z L = s)

omit [Field F] [DecidableEq F] in
theorem label_card : Fintype.card (Label F) = 2*(q+1) := by
  simp [Label,mul_comm]

theorem zero_pair (z : Option F) (L : Label F) : val z L = 0 ↔ z = L.1 := by
  rw [val,mul_eq_zero,or_iff_right (eps_sign L.2).ne,quadraticChar_eq_zero_iff,ev_zero]

theorem off_pair {z i : Option F} (h : z ≠ i) : Sign (χ (ev z i)) :=
  quadraticChar_dichotomy (mt (ev_zero _ _).mp h)

theorem mem (z : Option F) (s : ℤ) (L : Label F) :
    L ∈ block z s ↔ val z L = s := by
  rw [block,mem_filter,and_iff_right (mem_univ _)]

theorem unique_in_pair {z i : Option F} (h : z ≠ i) {s : ℤ} (hs : Sign s) :
    ∃! b : Bool, (i,b) ∈ block z s := by
  simp_rw [mem]
  change ∃! b : Bool, eps b * χ (ev z i) = s
  rcases off_pair h with he|he <;> rcases hs with rfl|rfl <;> rw [he] <;>
    first | exact ⟨true, by decide, by intro b hb; cases b <;> first | rfl | contradiction⟩
          | exact ⟨false, by decide, by intro b hb; cases b <;> first | rfl | contradiction⟩

theorem fiber_count (z i : Option F) {s : ℤ} (hs : Sign s) :
    (∑ b : Bool, if val z (i,b) = s then (1 : ℤ) else 0) =
      1 - (if z = i then 1 else 0) := by
  rw [Fintype.sum_bool]
  change (if eps true * χ (ev z i) = s then (1 : ℤ) else 0) +
    (if eps false * χ (ev z i) = s then 1 else 0) = _
  by_cases h : z = i
  · rw [if_pos h, (ev_zero z i).mpr h, MulChar.map_zero]
    rcases hs with rfl|rfl <;> decide
  rw [if_neg h]
  rcases off_pair h with he|he <;> rcases hs with rfl|rfl <;> rw [he] <;> decide

/-- Lemma 3.1(1). -/
theorem block_card (z : Option F) {s : ℤ} (hs : Sign s) : (block z s).card = q := by
  have h : ((block z s).card : ℤ) = q := by
    unfold block
    rw [← sum_boole, Fintype.sum_prod_type]
    simp_rw [fun i => fiber_count z i hs]
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_option, nsmul_eq_mul,
        Fintype.sum_ite_eq z (fun _ => (1 : ℤ))]
    omega
  omega

theorem orthogonal (hF : ringChar F ≠ 2) {z w : Option F} (h : z ≠ w) :
    ∑ i : Option F, χ (ev z i)*χ (ev w i) = 0 := by
  rw [Fintype.sum_option]
  cases z <;> cases w
  · exact (h rfl).elim
  · rename_i b
    simp only [ev, atPoint, pt, coeff, mul_zero, mul_one, zero_add, add_zero,
      neg_add_eq_sub, MulChar.map_zero, map_one, zero_mul, one_mul]
    exact ((Equiv.subLeft b).sum_comp χ).trans (quadraticChar_sum_zero hF)
  · rename_i a
    simp only [ev, atPoint, pt, coeff, mul_zero, mul_one, zero_add, add_zero,
      neg_add_eq_sub, MulChar.map_zero, map_one, one_mul]
    exact ((Equiv.subLeft a).sum_comp χ).trans (quadraticChar_sum_zero hF)
  · rename_i a b
    have hab : a ≠ b := by intro e; exact h (by rw [e])
    have he : ∀ i : F, χ (ev (some a) (some i))*χ (ev (some b) (some i)) =
        χ (i-a)*χ (i-b) := by
      intro i
      rw [← map_mul, ← map_mul]
      congr 1
      unfold ev atPoint
      simp only [coeff,pt]
      ring
    simp_rw [he]
    rw [pair_sum hF hab]
    simp [ev, atPoint, pt, coeff]

theorem common_fiber {z w : Option F} (h : z ≠ w) (i : Option F)
    {s t : ℤ} (hs : Sign s) (ht : Sign t) :
    2 * (∑ b : Bool, if val z (i,b) = s ∧ val w (i,b) = t then (1 : ℤ) else 0) =
      1 - (if z = i then 1 else 0) - (if w = i then 1 else 0) +
      s*t*(χ (ev z i)*χ (ev w i)) := by
  rw [Fintype.sum_bool]
  unfold val
  by_cases hz : z = i
  · have hw : w ≠ i := by exact hz ▸ Ne.symm h
    rw [if_pos hz, if_neg hw, (ev_zero z i).mpr hz, MulChar.map_zero]
    simp only [mul_zero,zero_mul, Ne.symm hs.ne, false_and, if_false]
    norm_num
  by_cases hw : w = i
  · rw [if_neg hz, if_pos hw, (ev_zero w i).mpr hw, MulChar.map_zero]
    simp only [mul_zero, Ne.symm ht.ne, and_false, if_false]
    norm_num
  rw [if_neg hz,if_neg hw]
  rcases off_pair hz with he|he <;> rcases off_pair hw with hf|hf <;>
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> rw [he,hf] <;> norm_num [eps]

/-- Lemma 3.1(2). -/
theorem common_card (hF : ringChar F ≠ 2) {z w : Option F} (h : z ≠ w)
    {s t : ℤ} (hs : Sign s) (ht : Sign t) :
    (block z s ∩ block w t).card = q / 2 := by
  have hc : 2 * ((block z s ∩ block w t).card : ℤ) = q - 1 := by
    unfold block
    rw [inter_filter, inter_univ, filter_filter, ← sum_boole, Fintype.sum_prod_type, mul_sum]
    simp_rw [fun i => common_fiber h i hs ht]
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,orthogonal hF h,
      Fintype.sum_ite_eq z (fun _ => (1 : ℤ)),Fintype.sum_ite_eq w (fun _ => (1 : ℤ)),
      sum_const, card_univ,Fintype.card_option,nsmul_eq_mul, mul_zero]
    omega
  omega


section Contact

def slope (z i : Option F) : F :=
  match z with
  | none => (coeff i).1
  | some _ => (coeff i).2

omit [Fintype F] [DecidableEq F] in
theorem slope_diag (z : Option F) : slope z z = 1 := by cases z <;> rfl

omit [Fintype F] [DecidableEq F] in
theorem wronskian (z : Option F) {i j : Option F} (h : i ≠ j) :
    slope z i * ev z j ≠ slope z j * ev z i := by
  intro he
  apply independent h
  cases z
  · simp only [slope,ev,atPoint,pt] at he
    unfold det
    linear_combination he
  · simp only [slope,ev,atPoint,pt] at he
    unfold det
    linear_combination -he

omit [DecidableEq F] in
theorem nonzero_d (hF : ringChar F ≠ 2) : ((q / 2 : ℕ) : F) ≠ 0 := by
  have odd := FiniteField.odd_card_of_char_ne_two hF
  have h : 2*((q/2 : ℕ) : F) + 1 = 0 := by
    have hh := congrArg (fun n : ℕ => (n : F)) (show 2*(q/2)+1 = q by omega)
    simpa [FiniteField.cast_card_eq_zero] using hh
  intro he
  rw [he, mul_zero, zero_add] at h
  exact one_ne_zero h

/-- For z finite use the local parameter T/S-z. At infinity use S/T. -/
noncomputable def sectionAt (z : Option F) (L : Label F) : F[X] :=
  C (eps L.2 : F) * (C (ev z L.1) + C (slope z L.1) * X)^(q/2)

theorem section_value (hF : ringChar F ≠ 2) (z : Option F) (L : Label F) :
    (sectionAt z L).eval 0 = (val z L : F) := by
  simp only [sectionAt, val, eval_mul, eval_C, eval_pow, eval_add, eval_X,
    mul_zero, add_zero, Int.cast_mul, quadraticChar_eq_pow_of_char_ne_two' hF]

omit [DecidableEq F] in
theorem jet (z : Option F) (L : Label F) :
    ev z L.1 * (derivative (sectionAt z L)).eval 0 =
      ((q/2 : ℕ) : F) * slope z L.1 * (sectionAt z L).eval 0 := by
  have hq : 1 < q := Fintype.one_lt_card
  have hpow : ev z L.1 ^ (q / 2 - 1) * ev z L.1 = ev z L.1 ^ (q/2) := by
    rw [← pow_succ,show q/2 - 1 + 1 = q/2 by omega]
  simp only [sectionAt, derivative_mul, derivative_C, derivative_pow, map_add, derivative_X,
    eval_add, eval_mul, eval_C, eval_X, eval_pow, zero_mul, zero_add,
    mul_zero, add_zero, mul_one]
  linear_combination (eps L.2 : F)*((q/2 : ℕ) : F)*slope z L.1 * hpow

theorem distinct_pair_of_block {z : Option F} {s : ℤ} (hs : Sign s) {L M : Label F}
    (hl : L ∈ block z s) (hm : M ∈ block z s) (hne : L ≠ M) : L.1 ≠ M.1 := by
  rcases L with ⟨i,b⟩
  rcases M with ⟨j,c⟩
  intro hij
  change i = j at hij
  subst j
  have hzi : z ≠ i := by
    intro he
    exact hs.ne (((mem _ _ _).mp hl).symm.trans ((zero_pair z (i,b)).mpr he))
  obtain ⟨x,_,hx⟩ := unique_in_pair hzi hs
  exact hne (Prod.ext rfl ((hx b hl).trans (hx c hm).symm))

theorem jet_ne (hF : ringChar F ≠ 2) {z : Option F} {s : ℤ} (hs : Sign s) {L M : Label F}
    (hl : L ∈ block z s) (hm : M ∈ block z s) (hne : L ≠ M) :
    (derivative (sectionAt z L)).eval 0 ≠ (derivative (sectionAt z M)).eval 0 := by
  intro he
  have hl' := jet z L
  have hm' := jet z M
  rw [he, section_value hF, (mem _ _ _).mp hl] at hl'
  rw [section_value hF, (mem _ _ _).mp hm] at hm'
  have hs' : (s : F) ≠ 0 := by rcases hs with rfl|rfl <;> simp
  apply wronskian z (distinct_pair_of_block hs hl hm hne)
  apply mul_left_cancel₀ (mul_ne_zero (nonzero_d hF) hs')
  linear_combination -ev z M.1 * hl' + ev z L.1 * hm'

/-- Lemma 3.1(3). -/
theorem simple_contact (hF : ringChar F ≠ 2) {z : Option F} {s : ℤ} (hs : Sign s)
    {L M : Label F} (hl : L ∈ block z s) (hm : M ∈ block z s) (hne : L ≠ M) :
    rootMultiplicity 0 (sectionAt z L - sectionAt z M) = 1 := by
  have hr : IsRoot (sectionAt z L - sectionAt z M) 0 := by
    rw [IsRoot.def, eval_sub, section_value hF,section_value hF,
      (mem _ _ _).mp hl, (mem _ _ _).mp hm, sub_self]
  have hd : ¬IsRoot (derivative (sectionAt z L - sectionAt z M)) 0 := by
    rw [IsRoot.def, map_sub, eval_sub, sub_eq_zero]
    exact jet_ne hF hs hl hm hne
  have hn : sectionAt z L - sectionAt z M ≠ 0 := by
    intro he
    exact hd (by rw [he,map_zero,IsRoot.def,eval_zero])
  have h : 0 < rootMultiplicity 0 (sectionAt z L - sectionAt z M) :=
    (rootMultiplicity_pos hn).mpr hr
  have h' : ¬1 < rootMultiplicity 0 (sectionAt z L - sectionAt z M) :=
    fun contra => hd ((one_lt_rootMultiplicity_iff_isRoot hn).mp contra).2
  omega

omit [DecidableEq F] in
theorem zero_equation (z : Option F) :
    sectionAt z (z,true) - sectionAt z (z,false) = C (2 : F) * X^(q/2) := by
  rw [show C (2 : F) = (2 : F[X]) by rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]]
  simp [sectionAt,eps,(ev_zero z z).mpr rfl,slope_diag]
  ring

omit [DecidableEq F] in
/-- Lemma 3.1(4). -/
theorem pair_contact (hF : ringChar F ≠ 2) (z : Option F) :
    rootMultiplicity 0 (sectionAt z (z,true) - sectionAt z (z,false)) = q/2 := by
  have hc : C (2 : F) ≠ 0 := C_ne_zero.mpr (Ring.two_ne_zero hF)
  rw [zero_equation, rootMultiplicity_mul (mul_ne_zero hc (pow_ne_zero _ X_ne_zero))]
  have hz : rootMultiplicity 0 (C (2 : F)) = 0 :=
    rootMultiplicity_eq_zero (by rw [IsRoot.def,eval_C]; exact Ring.two_ne_zero hF)
  rw [hz,zero_add]
  simpa using (rootMultiplicity_X_sub_C_pow (0 : F) (q/2))

end Contact

section Extension
variable {K : Type*} [Field K]
variable (ι : F →+* K)

omit [DecidableEq F] in
/-- The q known roots account for all roots even in a larger field. -/
theorem rational {r : K} (hr : r ^ q = r) : ∃ a, ι a = r := by
  classical
  let P : K[X] := X ^ q - X
  have hq : 1 < q := Fintype.one_lt_card
  have hP : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hq
  have hroots (x : K) : x ∈ P.roots.toFinset ↔ x^q = x := by
    rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def]
    unfold P
    rw [eval_sub, eval_pow, eval_X,sub_eq_zero]
  have he : univ.image ι = P.roots.toFinset := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      rw [hroots, ← map_pow, FiniteField.pow_card]
    · rw [card_image_of_injective _ ι.injective,card_univ]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' P).trans
        (FiniteField.X_pow_card_sub_X_natDegree_eq K hq).le)
  have hin := (hroots r).mpr hr
  rw [← he,mem_image] at hin
  obtain ⟨a,_,ha⟩ := hin
  exact ⟨a,ha⟩

omit [Fintype F] [DecidableEq F] in
theorem affine_independent {x : K} (hx : ∀ a, ι a ≠ x) {a b : F}
    (h : ι a + ι b * x = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · rw [hb,map_zero,zero_mul,add_zero] at h
    exact ⟨ι.injective (h.trans ι.map_zero.symm),hb⟩
  exfalso
  apply hx (-a/b)
  rw [map_div₀,map_neg,div_eq_iff (show ι b ≠ 0 by intro h0; exact hb (ι.injective (h0.trans ι.map_zero.symm)))]
  linear_combination -h

def line (i : Option F) (x : K) :=
  ι (coeff i).1 + ι (coeff i).2 * x

def sectionValue (x : K) (L : Label F) :=
  ι (eps L.2 : F) * line ι L.1 x ^ (q/2)

omit [Fintype F] [DecidableEq F] in
theorem line_ne (i : Option F) {x : K} (hx : ∀ a, ι a ≠ x) : line ι i x ≠ 0 := by
  intro he
  have h := affine_independent ι hx he
  cases i <;> simp [coeff] at h

omit [DecidableEq F] in
theorem section_square (x : K) (L : Label F) :
    sectionValue ι x L ^ 2 = line ι L.1 x ^ (q/2*2) := by
  rw [sectionValue, mul_pow, ← map_pow, ← Int.cast_pow, (eps_sign _).sq,
    Int.cast_one, map_one, one_mul, ← pow_mul]

omit [DecidableEq F] in
theorem same_direction (hF : ringChar F ≠ 2) {x : K} (hx : ∀ a, ι a ≠ x) {L M : Label F}
    (he : sectionValue ι x L = sectionValue ι x M) : L.1 = M.1 := by
  have odd := FiniteField.odd_card_of_char_ne_two hF
  have hm := line_ne ι M.1 hx
  have h := congrArg (fun t => t^2) he
  change sectionValue ι x L ^ 2 = sectionValue ι x M ^ 2 at h
  rw [section_square, section_square] at h
  have hr : (line ι L.1 x / line ι M.1 x) ^ q = line ι L.1 x / line ι M.1 x := by
    calc
      _ = (line ι L.1 x / line ι M.1 x) ^ (q / 2 * 2 + 1) :=
        congrArg (fun n => (line ι L.1 x / line ι M.1 x) ^ n) (by omega)
      _ = _ := by rw [pow_succ,div_pow,h,div_self (pow_ne_zero _ hm),one_mul]
  obtain ⟨r,hr'⟩ := rational ι hr
  rw [eq_div_iff hm] at hr'
  have hzero : ι ((coeff L.1).1 - r*(coeff M.1).1) +
      ι ((coeff L.1).2 - r*(coeff M.1).2)*x = 0 := by
    rw [map_sub,map_sub,map_mul,map_mul]
    unfold line at hr'
    linear_combination -hr'
  obtain ⟨h1,h2⟩ := affine_independent ι hx hzero
  by_contra hne
  apply independent hne
  unfold det
  linear_combination (coeff M.1).2 * h1 - (coeff M.1).1 * h2

omit [DecidableEq F] in
/-- Lemma 3.1(5). All labels give distinct values at every nonrational
point of every field extension, hence also over an algebraic closure. -/
theorem no_other_collisions (hF : ringChar F ≠ 2) {x : K} (hx : ∀ a, ι a ≠ x) :
    Function.Injective (sectionValue ι x) := by
  intro L M he
  have hi := same_direction ι hF hx he
  refine Prod.ext hi ?_
  rw [sectionValue, sectionValue, hi] at he
  have h := ι.injective (mul_right_cancel₀ (pow_ne_zero _ (line_ne ι M.1 hx)) he)
  have hneg := Ring.neg_one_ne_one_of_char_ne_two hF
  cases h₁ : L.2 <;> cases h₂ : M.2 <;> simp [h₁,h₂,eps,hneg,hneg.symm] at h ⊢

end Extension

section Representatives

/-- Quotienting linear forms by square scalings gives precisely the
explicit labels. Two forms represent the same label iff all the
quadratic characters of their evaluations agree. -/
def scale (a : F) (u : F × F) := (a*u.1,a*u.2)

omit [Fintype F] [DecidableEq F] in
theorem scale_ev (z : Option F) (a : F) (u : F × F) :
    atPoint (scale a u) (pt z) = a*atPoint u (pt z) := by
  unfold atPoint scale
  ring

omit [Fintype F] [DecidableEq F] in
theorem decompose {u : F × F} (hu : u ≠ (0,0)) :
    ∃ i : Option F, ∃ a : F, a ≠ 0 ∧ u = scale a (coeff i) := by
  obtain ⟨a,b⟩ := u
  by_cases hb : b = 0
  · refine ⟨none,a,?_,?_⟩
    · intro ha; exact hu (Prod.ext ha hb)
    · simp [scale,coeff,hb]
  · refine ⟨some (-(a/b)),b,hb,?_⟩
    simp [scale,coeff,mul_div_cancel₀ _ hb]

theorem signed_label {u : F × F} (hu : u ≠ (0,0)) :
    ∃ L : Label F, ∀ z, val z L = χ (atPoint u (pt z)) := by
  obtain ⟨i,a,ha,rfl⟩ := decompose hu
  obtain ⟨b,hb⟩ : ∃ b : Bool, eps b = χ a := by
    rcases quadraticChar_dichotomy ha with h|h
    · exact ⟨true,h.symm⟩
    · exact ⟨false,h.symm⟩
  refine ⟨(i,b),fun z => ?_⟩
  rw [scale_ev,map_mul]
  exact congrArg (fun r => r * χ (ev z i)) hb

theorem representative (hF : ringChar F ≠ 2) (L : Label F) :
    ∃ u : F × F, u ≠ (0,0) ∧ ∀ z, val z L = χ (atPoint u (pt z)) := by
  obtain ⟨i,b⟩ := L
  obtain ⟨a,ha⟩ : ∃ a : F, χ a = eps b := by
    cases b
    · exact quadraticChar_exists_neg_one hF
    · exact ⟨1, map_one _⟩
  have hn : a ≠ 0 := by intro h; exact (eps_sign b).ne (by rw [← ha,h,MulChar.map_zero])
  refine ⟨scale a (coeff i),?_,fun z => ?_⟩
  · cases i <;> simp [scale,coeff,hn]
  · rw [scale_ev,map_mul,ha]
    rfl

omit [Fintype F] [DecidableEq F] in
theorem other (i : Option F) : ∃ z, z ≠ i := by
  cases i
  · exact ⟨some 0,by simp⟩
  · exact ⟨none,by simp⟩

theorem label_ext {L M : Label F} (h : ∀ z, val z L = val z M) : L = M := by
  have hi : L.1 = M.1 := (zero_pair _ M).mp ((h L.1).symm.trans ((zero_pair _ L).mpr rfl))
  refine Prod.ext hi ?_
  obtain ⟨z,hz⟩ := other M.1
  have h' := h z
  rw [val,val,hi] at h'
  have hb := mul_right_cancel₀ (off_pair hz).ne h'
  cases h₁ : L.2 <;> cases h₂ : M.2 <;> simp [eps,h₁,h₂] at hb ⊢

theorem square_scaling {u v : F × F} (hu : u ≠ (0,0)) (hv : v ≠ (0,0)) :
    (∀ z, χ (atPoint u (pt z)) = χ (atPoint v (pt z))) ↔
      ∃ a : F, a ≠ 0 ∧ IsSquare a ∧ u = scale a v := by
  constructor
  · obtain ⟨i,a,ha,rfl⟩ := decompose hu
    obtain ⟨j,b,hb,rfl⟩ := decompose hv
    intro he
    simp only [scale_ev,map_mul] at he
    have hij : i = j := by
      have h := he i
      change χ a * χ (ev i i) = χ b * χ (ev i j) at h
      rw [(ev_zero i i).mpr rfl,MulChar.map_zero,mul_zero] at h
      by_contra hne
      exact mul_ne_zero (show Sign (χ b) from quadraticChar_dichotomy hb).ne
        (off_pair hne).ne h.symm
    subst j
    obtain ⟨z,hz⟩ := other i
    have hab : χ a = χ b := mul_right_cancel₀ (off_pair hz).ne (he z)
    refine ⟨a/b, div_ne_zero ha hb, ?_, ?_⟩
    · apply (quadraticChar_one_iff_isSquare (div_ne_zero ha hb)).mp
      apply mul_right_cancel₀ (show Sign (χ b) from quadraticChar_dichotomy hb).ne
      rw [← map_mul, div_mul_cancel₀ _ hb,hab,one_mul]
    · unfold scale
      simp only [← mul_assoc,div_mul_cancel₀ _ hb]
  · rintro ⟨a,ha,hs,rfl⟩ z
    rw [scale_ev,map_mul,(quadraticChar_one_iff_isSquare ha).mpr hs,one_mul]

/-- Proposition 8.2, now for the explicit blocks used in Lemma 3.1. -/
theorem common_label (hF : ringChar F ≠ 2) (hq : 25 < q ∨ q = 19 ∨ q = 23)
    (T : Finset (Option F)) (e : Option F → ℤ)
    (hT : T.card ≤ 4) (hs : ∀ z ∈ T, Sign (e z)) :
    ∃ L : Label F, ∀ z ∈ T, L ∈ block z (e z) := by
  let project := fun u : F × F => if u.1 = 0 then none else some u.2
  have hp (z : Option F) : project (pt z) = z := by cases z <;> simp [project,pt]
  have hn : ∀ u ∈ T.image pt, u ≠ (0,0) := by
    intro u hu
    obtain ⟨z,_,rfl⟩ := mem_image.mp hu
    cases z <;> simp [pt]
  have hd : ∀ u ∈ T.image pt, ∀ v ∈ T.image pt, u ≠ v → det u v ≠ 0 := by
    intro u hu v hv huv
    obtain ⟨z,_,rfl⟩ := mem_image.mp hu
    obtain ⟨w,_,rfl⟩ := mem_image.mp hv
    exact different (fun h => huv (congrArg pt h))
  have he : ∀ u ∈ T.image pt, Sign (e (project u)) := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    rw [hp]
    exact hs z hz
  obtain ⟨u,hu,hh⟩ := proposition_8_2 hF hq (T.image pt) (fun v => e (project v))
    (card_image_le.trans hT) hn hd he
  obtain ⟨L,hL⟩ := signed_label hu
  refine ⟨L,fun z hz => ?_⟩
  rw [mem,hL,hh _ (mem_image_of_mem _ hz),hp]

end Representatives

section Incidence
open FP.Intersection

/-- The finite contact index has one entry per block and d copies of
each zero pair. Repetitions must be counted in the cotangent degree. -/
abbrev Contact (F : Type*) [Fintype F] := Option F × (Bool ⊕ Fin (Fintype.card F / 2))

def pair (z : Option F) : Finset (Label F) := univ.filter fun L => z = L.1

def recorded : Contact F → Finset (Label F)
  | (z,Sum.inl b) => block z (eps b)
  | (z,Sum.inr _) => pair z

omit [Field F] in
theorem pair_card (z : Option F) : (pair z).card = 2 := by
  have he : pair z = {(z,true),(z,false)} := by
    ext L
    obtain ⟨i,b⟩ := L
    cases b <;> simp [pair,eq_comm]
  rw [he]
  simp

theorem local_incidence (z : Option F) (L : Label F) :
    (∑ p : Bool ⊕ Fin (q/2), if L ∈ recorded (z,p) then (1 : ℚ) else 0) =
      1 - (if L.1 = z then 1 else 0) + (if L.1 = z then ((q/2 : ℕ) : ℚ) else 0) := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  simp only [recorded, mem, pair,mem_filter,mem_univ,true_and,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  by_cases he : L.1 = z
  · rw [if_pos he,if_pos he,if_pos he.symm,(zero_pair _ _).mpr he.symm]
    norm_num [eps]
  · rw [if_neg he,if_neg he,if_neg (Ne.symm he)]
    have hval : Sign (val z L) := (eps_sign L.2).mul (off_pair (Ne.symm he))
    rcases hval with h|h <;> rw [h] <;> norm_num [eps]

theorem incidence (L : Label F) :
    multiplicity recorded L = (q : ℚ) + ((q/2 : ℕ) : ℚ) := by
  unfold Intersection.multiplicity
  rw [Fintype.sum_prod_type]
  simp_rw [fun z => local_incidence z L]
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_option,
    nsmul_eq_mul, Fintype.sum_ite_eq L.1 (fun _ => (1 : ℚ)),
    Fintype.sum_ite_eq L.1 (fun _ => ((q/2 : ℕ) : ℚ))]
  push_cast
  ring

/-- Proposition 3.2, in the contact formula of §2.3. -/
theorem paired_degree (h : Height (Label F)) :
    liftedDegree h recorded ((q/2 : ℕ) : ℚ) =
    (∑ z : Option F, (h (block z 1) + h (block z (-1)) +
      ((q/2 : ℕ) : ℚ) * h (pair z))) - q * ∑ i, h {i} := by
  rw [pairedDegree h recorded q _ incidence, Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type,Fintype.sum_bool,recorded,eps, ↓reduceIte, Bool.false_eq_true,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem uniform_degree (hF : ringChar F ≠ 2) (h : Height (Label F)) (M : ℚ)
    (single : ∀ i, h {i} = M)
    (hb : ∀ z, h (block z 1) = (((q/2 : ℕ) : ℚ)+1)*M-1 ∧
      h (block z (-1)) = (((q/2 : ℕ) : ℚ)+1)*M-1)
    (hp : ∀ z, h (pair z) = 2*M) :
    liftedDegree h recorded ((q/2 : ℕ) : ℚ) = -2*((q : ℚ)+1) := by
  rw [paired_degree]
  have ho : (q : ℚ) = 2*((q/2 : ℕ) : ℚ) + 1 := by
    have hq := FiniteField.odd_card_of_char_ne_two hF
    exact_mod_cast (show q = 2*(q/2)+1 by omega)
  exact uniformDegree h (fun z => block z 1) (fun z => block z (-1)) pair q _ M
    (by rw [label_card];push_cast;rfl) (by rw [Fintype.card_option];push_cast;rfl)
    ho single hb hp


theorem block_eq (hF : ringChar F ≠ 2) {z w : Option F} {s t : ℤ} (hs : Sign s) (ht : Sign t) :
    block z s = block w t ↔ z = w ∧ s = t := by
  constructor
  · intro he
    have hzw : z = w := by
      by_contra hne
      have h := common_card hF hne hs ht
      rw [he,inter_self,block_card w ht] at h
      have hq : 1 < q := Fintype.one_lt_card
      omega
    subst w
    obtain ⟨L,hL⟩ := card_pos.mp (show 0 < (block z s).card by
      rw [block_card z hs]; exact Fintype.card_pos)
    have hM := he ▸ hL
    exact ⟨rfl, ((mem _ _ _).mp hL).symm.trans ((mem _ _ _).mp hM)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

omit [Field F] in
theorem pair_eq {z w : Option F} : pair z = pair w ↔ z = w := by
  constructor
  · intro h
    have hmem : (z,true) ∈ pair w := by rw [← h]; simp [pair]
    exact ((mem_filter.mp hmem).2).symm
  · exact congrArg pair

omit [DecidableEq F] in
theorem large_card (hF : ringChar F ≠ 2) : 2 < q := by
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  have hq : 1 < q := Fintype.one_lt_card
  omega

theorem pair_ne_block (hF : ringChar F ≠ 2) (z w : Option F) {s : ℤ} (hs : Sign s) :
    pair z ≠ block w s := by
  intro he
  have h := congrArg Finset.card he
  rw [pair_card,block_card w hs] at h
  exact (large_card hF).ne h

theorem recorded_card (p : Contact F) : (recorded p).card ≤ q := by
  obtain ⟨z,b|j⟩ := p
  · exact (block_card z (eps_sign b)).le
  · rw [recorded,pair_card]
    exact Fintype.one_lt_card

theorem no_complement (p : Contact F) {S : Finset (Label F)} (hs : S.card ≤ q) :
    recorded p ≠ Sᶜ := by
  intro h
  have h' := recorded_card p
  rw [h,card_compl,label_card] at h'
  omega

/-- A block split occurs at a unique contact. In particular the contact
is transverse and the direction can be recovered from the split. -/
theorem block_occurs (hF : ringChar F ≠ 2) (p : Contact F) (z : Option F) (b : Bool) :
    (recorded p = block z (eps b) ∨ recorded p = (block z (eps b))ᶜ) ↔
      p = (z,Sum.inl b) := by
  rw [or_iff_left (no_complement p (block_card z (eps_sign b)).le)]
  obtain ⟨w,a|j⟩ := p
  · rw [recorded,block_eq hF (eps_sign a) (eps_sign b)]
    cases a <;> cases b <;> simp [eps]
  · rw [recorded]
    simp [pair_ne_block hF w z (eps_sign b)]

theorem pair_occurs (hF : ringChar F ≠ 2) (p : Contact F) (z : Option F) :
    (recorded p = pair z ∨ recorded p = (pair z)ᶜ) ↔
      ∃ j : Fin (q/2), p = (z,Sum.inr j) := by
  rw [or_iff_left (no_complement p (by rw [pair_card]; exact Fintype.one_lt_card))]
  obtain ⟨w,a|j⟩ := p
  · rw [recorded]
    simp [(pair_ne_block hF z w (eps_sign a)).symm]
  · rw [recorded,pair_eq]
    simp

def boundaryDegree (S : Finset (Label F)) :=
  ∑ p : Contact F, if recorded p = S ∨ recorded p = Sᶜ then (1 : ℕ) else 0

theorem block_degree (hF : ringChar F ≠ 2) (z : Option F) (b : Bool) :
    boundaryDegree (block z (eps b)) = 1 := by
  unfold boundaryDegree
  simp_rw [block_occurs hF]
  simp

theorem pair_degree (hF : ringChar F ≠ 2) (z : Option F) :
    boundaryDegree (pair z) = q/2 := by
  unfold boundaryDegree
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type,pair_occurs hF]
  simp

theorem other_degree (S : Finset (Label F))
    (hb : ∀ z b, block z (eps b) ≠ S ∧ block z (eps b) ≠ Sᶜ)
    (hp : ∀ z, pair z ≠ S ∧ pair z ≠ Sᶜ) :
    boundaryDegree S = 0 := by
  apply sum_eq_zero
  rintro ⟨z,b|j⟩ _
  · exact if_neg (not_or.mpr (hb z b))
  · exact if_neg (not_or.mpr (hp z))

end Incidence

section Fibers

theorem value_cases (z : Option F) (L : Label F) :
    val z L = 0 ∨ Sign (val z L) := by
  by_cases hz : z = L.1
  · exact Or.inl ((zero_pair _ _).mpr hz)
  · exact Or.inr ((eps_sign L.2).mul (off_pair hz))

theorem value_cast_eq (hF : ringChar F ≠ 2) (z : Option F) (L M : Label F) :
    (val z L : F) = (val z M : F) ↔ val z L = val z M := by
  have hn := Ring.neg_one_ne_one_of_char_ne_two hF
  rcases value_cases z L with h|h|h <;> rcases value_cases z M with k|k|k <;>
    rw [h,k] <;> simp [hn,hn.symm]

/-- The three fibers are exactly the two blocks and the zero pair. -/
theorem collision_iff (hF : ringChar F ≠ 2) (z : Option F) (L M : Label F) :
    (sectionAt z L).eval 0 = (sectionAt z M).eval 0 ↔
      (L ∈ pair z ∧ M ∈ pair z) ∨
      (L ∈ block z 1 ∧ M ∈ block z 1) ∨ (L ∈ block z (-1) ∧ M ∈ block z (-1)) := by
  rw [section_value hF,section_value hF,value_cast_eq hF]
  simp only [pair,mem_filter,mem_univ,true_and,mem,← zero_pair]
  rcases value_cases z L with h|h|h <;> rcases value_cases z M with k|k|k <;>
    rw [h,k] <;> decide

end Fibers

section Centers
open scoped symmDiff

def signedBlock (i : Option F × Bool) := block i.1 (eps i.2)

def center (i : Option F × Bool) (large : Bool) :=
  if large then (signedBlock i)ᶜ else signedBlock i

theorem center_complement (z : Option F) (b : Bool) :
    (block z (eps b))ᶜ = block z (eps (!b)) ∪ pair z := by
  ext L
  simp only [mem_compl,mem_union,mem,pair,mem_filter,mem_univ,true_and,← zero_pair]
  rcases value_cases z L with h|h|h <;> rw [h] <;> cases b <;> decide

theorem block_distance (hF : ringChar F ≠ 2) {i j : Option F × Bool} (h : i.1 ≠ j.1) :
    (signedBlock i ∆ signedBlock j).card = q + 1 := by
  let A := signedBlock i
  let B := signedBlock j
  have hx : A ∆ B = (A ∪ B) \ (A ∩ B) := by
    ext
    simp only [mem_symmDiff,mem_sdiff,mem_union,mem_inter]
    tauto
  have ha : A.card = q := block_card _ (eps_sign _)
  have hb : B.card = q := block_card _ (eps_sign _)
  have hc : (A ∩ B).card = q/2 := common_card hF h (eps_sign _) (eps_sign _)
  have hu := card_union_add_card_inter A B
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  change (A ∆ B).card = _
  rw [hx,card_sdiff_of_subset (show A ∩ B ⊆ A ∪ B from
    Subset.trans inter_subset_left subset_union_left)]
  omega

/-- Equation (distance), for all four choices of center orientation. -/
theorem center_distance (hF : ringChar F ≠ 2) {i j : Option F × Bool} (h : i.1 ≠ j.1)
    (a b : Bool) : (center i a ∆ center j b).card = q + 1 := by
  have hc : (signedBlock i ∆ signedBlock j)ᶜ.card = q + 1 := by
    rw [card_compl,label_card,block_distance hF h]
    omega
  cases a <;> cases b
  · exact block_distance hF h
  · rw [show center i false ∆ center j true = (signedBlock i ∆ signedBlock j)ᶜ by
      ext; simp [center,mem_symmDiff]; tauto]
    exact hc
  · rw [show center i true ∆ center j false = (signedBlock i ∆ signedBlock j)ᶜ by
      ext; simp [center,mem_symmDiff]; tauto]
    exact hc
  · rw [show center i true ∆ center j true = signedBlock i ∆ signedBlock j by
      ext; simp [center,mem_symmDiff]]
    exact block_distance hF h

/-- The four-block incidence in the form used in the uniform margin argument. -/
theorem four_meet (hF : ringChar F ≠ 2) (hq : 25 < q ∨ q = 19 ∨ q = 23)
    (i j k l : Option F × Bool) (hij : i.1 ≠ j.1) (hik : i.1 ≠ k.1) (hil : i.1 ≠ l.1)
    (hjk : j.1 ≠ k.1) (hjl : j.1 ≠ l.1) (hkl : k.1 ≠ l.1) :
    ∃ x, x ∈ signedBlock i ∧ x ∈ signedBlock j ∧ x ∈ signedBlock k ∧ x ∈ signedBlock l := by
  obtain ⟨u,hu,h₁,h₂,h₃,h₄⟩ := four_forms hF hq (different hij) (different hik) (different hil)
    (different hjk) (different hjl) (different hkl)
    (eps_sign i.2) (eps_sign j.2) (eps_sign k.2) (eps_sign l.2)
  obtain ⟨x,hx⟩ := signed_label hu
  refine ⟨x,?_⟩
  simp only [signedBlock,mem,hx,h₁,h₂,h₃,h₄,and_self]

end Centers
end FP.Blocks
