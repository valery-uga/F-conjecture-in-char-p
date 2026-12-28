import BinaryBase
import Blocks
import Asymptotic
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.GaloisField

/-!
§A.5. Instantiate the sampling argument on actual projective forms.
The index of a form is its unique zero. A sample T has labels T × Bool.
All character and incidence tests below use those same labels and forms.
-/

namespace FP.Sample
open Finset FP.Asymptotic FP.Blocks FP.Four

noncomputable section

abbrev Point (F : Type) := Option F
abbrev Sites (F : Type) [Fintype F] (j : ℕ) :=
  ↥((univ : Finset (Point F)).powersetCard j)
abbrev Masks (j : ℕ) := Fin (if j = 2 then 0 else j-1) → Bool
abbrev Index (F K : Type) [Fintype F] :=
  (K × Bool) ⊕ (Σ j : ℕ, Sites F j × Masks j)

section Indices

variable {F K : Type} [Fintype F] {j : ℕ}

local notation "q" => Fintype.card F

theorem nsites (U : Sites F j) : U.val.card = j :=
  (mem_powersetCard.mp U.property).2

def order (U : Sites F j) : Fin j ≃ ↥U.val :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, nsites])).symm

def coord (U : Sites F j) (i : Fin j) : Point F := order U i

theorem coord_inj (U : Sites F j) : Function.Injective (coord U) :=
  fun _ _ h => (order U).injective (Subtype.ext h)

theorem coord_mem (U : Sites F j) (i : Fin j) : coord U i ∈ U.val :=
  (order U i).property

theorem all_coords (U : Sites F j) (P : Point F → Prop) :
    (∀ i, P (coord U i)) ↔ ∀ z ∈ U.val, P z := by
  constructor
  · intro h z hz
    obtain ⟨i,hi⟩ := (order U).surjective ⟨z,hz⟩
    have he : coord U i = z := congrArg Subtype.val hi
    exact he ▸ h i
  · exact fun h i => h _ (coord_mem U i)

/-- For pairs the only test is ++. Otherwise the first sign is +. -/
def decode (b : Masks j) (i : Fin j) : Bool :=
  if h : 0 < i.val ∧ j ≠ 2 then b ⟨i.val-1,by split <;> omega⟩ else true

def key (K : Type) (j : ℕ) : (Sites F j × Masks j) ↪ Index F K where
  toFun x := Sum.inr ⟨j,x⟩
  inj' := by intro a b h; simpa using h

def tests (F K : Type) [Fintype F] (j : ℕ) : Finset (Index F K) :=
  univ.map (key K j)

variable (F K) in
theorem tests_card (j : ℕ) :
    (tests F K j).card = 2^(if j = 2 then 0 else j-1) * (q+1).choose j := by
  simp [tests, Sites, Point, Masks, mul_comm]

def drop : Index F K → Point F
  | .inl _ => none
  | .inr ⟨j,U,_⟩ => if h : 0 < j then coord U ⟨0,h⟩ else none

theorem drop_mem (U : Sites F j) (b : Masks j) (hj : 0 < j) :
    drop (key K j (U,b)) ∈ U.val := by
  change (if h : 0 < j then coord U ⟨0,h⟩ else none) ∈ U.val
  rw [dif_pos hj]
  apply coord_mem

end Indices

section Experiments

variable {F K : Type} [Field F] [Fintype F] [DecidableEq F]
  [Field K] [Fintype K] [DecidableEq K] {j : ℕ}

local notation "q" => Fintype.card F

omit [DecidableEq F] in
theorem representatives : Representatives (univ : Finset (Point F)) coeff := by
  refine ⟨by simp [Point],?_⟩
  intro A hA
  obtain ⟨i,a,ha,rfl⟩ := decompose hA
  refine ⟨i,mem_univ _,a⁻¹,inv_ne_zero ha,?_⟩
  intro w
  unfold atPoint scale
  field_simp

def sites (U : Sites F j) (i : Fin j) := pt (coord U i)
def signs (b : Fin j → Bool) (i : Fin j) := (eps (b i) : ℝ)

def draw (U : Sites F j) (b : Fin j → Bool) (a : Point F) : ℝ :=
  joint (signed coeff (sites U) (signs b) a)

def threshold (j : ℕ) := if j = 2 then β else tol j

def deviation (T : Finset (Point F)) (U : Sites F j) (b : Fin j → Bool) : ℝ :=
  |(∑ a ∈ T, draw U b a) / m q - 4/2^j|

def population (F : Type) [Fintype F] :=
  (univ : Finset (Point F)).powersetCard (m (Fintype.card F))

def violation (U : Sites F j) (b : Masks j) : Finset (Finset (Point F)) :=
  (population F).filter fun T =>
    (∀ i, coord U i ∉ T) ∧ threshold j ≤ deviation T U (decode b)

def extra (F K : Type) [Fintype F] : (K × Bool) ↪ Index F K :=
  ⟨Sum.inl, Sum.inl_injective⟩

def extensionIndices (σ : F →+* K) : Finset (Index F K) :=
  (univ.filter (fun x : K × Bool => ∀ u, x.1 ≠ σ u)).map (extra F K)

def extensionEvent (σ : F →+* K) (t : K) (b : Bool) :=
  (population F).filter fun T => ∀ a ∈ T, quadraticChar K (line σ a t) = eps b

def event (σ : F →+* K) : Index F K → Finset (Finset (Point F))
  | .inl (t,b) => extensionEvent σ t b
  | .inr ⟨_,U,b⟩ => violation U b

omit [DecidableEq F] in
theorem extension_count (σ : F →+* K) (hK : Fintype.card K = q^2) :
    (extensionIndices σ).card ≤ 2*q^2 := by
  rw [extensionIndices,card_map]
  apply (card_filter_le _ _).trans
  simp [hK, mul_comm]

theorem signed_nonzero (U : Sites F j) (b : Fin j → Bool) (i : Fin j)
    {a : Point F} (ha : coord U i ≠ a) :
    signed coeff (sites U) (signs b) a i ≠ 0 := by
  change (eps (b i):ℝ) * (quadraticChar F (ev (coord U i) a):ℝ) ≠ 0
  exact mul_ne_zero (by exact_mod_cast (eps_sign _).ne)
    (by exact_mod_cast (off_pair ha).ne)

theorem signed_event (U : Sites F j) (b : Masks j) :
    SignedEvent univ coeff j (violation U b) := by
  refine ⟨filter_subset _ _,sites U,signs (decode b),?_,?_,?_,?_⟩
  · exact fun i k hik => different (fun he => hik (coord_inj U he))
  · intro i
    unfold signs
    rcases eps_sign (decode b i) with h|h <;> simp [h]
  · intro T ht a ha i
    apply signed_nonzero
    intro he
    exact (mem_filter.mp ht).2.1 i (he ▸ ha)
  · exact fun T ht => (mem_filter.mp ht).2.2

theorem experiments (σ : F →+* K) (hF : ringChar F ≠ 2) (hK : ringChar K ≠ 2)
    (hcard : Fintype.card K = q^2) (hq : 140000000 ≤ (q:ℝ)) :
    Tests univ q (extensionIndices σ) (tests F K) (event σ) := by
  refine tests_of_signed hF hK hcard representatives hq (extension_count σ hcard) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨⟨t,b⟩,ht,rfl⟩ := mem_map.mp hi
    change ExtensionTest univ F K (extensionEvent σ t b)
    refine extension_test hF hK hcard representatives σ t (mem_filter.mp ht).2
      (eps_sign b) (filter_subset _ _) ?_
    intro T hT a ha
    rw [mul_comm t]
    exact (mem_filter.mp hT).2 a ha
  · simpa using tests_card F K 2
  · intro k hk
    rw [tests_card,if_neg (by omega : k+1 ≠ 2),Nat.add_sub_cancel]
  · intro j _ _ i hi
    obtain ⟨⟨U,b⟩,_,rfl⟩ := mem_map.mp hi
    exact signed_event U b

def eligible (T : Finset (Point F)) := univ \ T

omit [Field F] in
theorem eligible_count (T : Finset (Point F)) (hT : T ∈ population F) :
    (eligible T).card + m q = q+1 := by
  rw [← (mem_powersetCard.mp hT).2]
  unfold eligible
  simpa [Point] using card_sdiff_add_card_eq_card (subset_univ T)

/-- The sign condition for projective nonlifting. A nonrational projective point
lies in the affine chart, with homogeneous coordinates (1,t). -/
def BothSigns (σ : F →+* K) (T : Finset (Point F)) : Prop :=
  ∀ t : K, (∀ u, t ≠ σ u) →
    (∃ a ∈ T, quadraticChar K (line σ a t) = 1) ∧
    (∃ a ∈ T, quadraticChar K (line σ a t) = -1)

theorem signs_hold (σ : F →+* K) (T : Finset (Point F)) (hT : T ∈ population F)
    (h : ∀ i ∈ extensionIndices σ, T ∉ event σ i) : BothSigns σ T := by
  intro t ht
  have hfail (b : Bool) : ¬ ∀ a ∈ T, quadraticChar K (line σ a t) = eps b := by
    intro hbad
    exact h _ (mem_map.mpr ⟨(t,b), mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩)
      (show T ∈ extensionEvent σ t b from mem_filter.mpr ⟨hT,hbad⟩)
  have hp (a : Point F) := quadraticChar_dichotomy (line_ne σ a (x:=t) (fun u => (ht u).symm))
  constructor
  · by_contra! hneg
    exact hfail false (fun a ha => (hp a).resolve_left (hneg a ha))
  · by_contra! hneg
    exact hfail true (fun a ha => (hp a).resolve_right (hneg a ha))

end Experiments

section Incidence
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  {j : ℕ} {T R : Finset (Point F)}
local notation "q" => Fintype.card F

theorem joint_flip (z : Fin j → ℝ) :
    joint (fun i => -z i) = joint z := by
  unfold joint
  have h1 : (∀ i, -z i = 1) ↔ (∀ i, z i = -1) := by
    apply forall_congr'
    intro i
    constructor <;> intro <;> linarith
  have h2 : (∀ i, -z i = -1) ↔ (∀ i, z i = 1) := by simp
  simp only [h1,h2,or_comm]

theorem draw_flip (U : Sites F j) (b : Fin j → Bool) (a : Point F) :
    draw U (fun i => !(b i)) a = draw U b a := by
  unfold draw
  rw [← joint_flip (signed coeff (sites U) (signs b) a)]
  congr 1
  funext i
  simp only [signed,signs]
  cases b i <;> simp [eps]

theorem signed_unit (U : Sites F j) (b : Fin j → Bool) (i : Fin j)
    {a : Point F} (ha : coord U i ≠ a) :
    signed coeff (sites U) (signs b) a i = 1 ∨
    signed coeff (sites U) (signs b) a i = -1 := by
  have h := (eps_sign (b i)).mul (off_pair ha)
  change (eps (b i):ℝ) * (quadraticChar F (ev (coord U i) a):ℝ) = 1 ∨
    (eps (b i):ℝ) * (quadraticChar F (ev (coord U i) a):ℝ) = -1
  rcases h with h|h
  · left; exact_mod_cast h
  · right; exact_mod_cast h

/-- For a pair any single sign change sends the joint frequency to its
reflection about 1. Thus a single test controls all four choices. -/
theorem pair_reduction (U : Sites F 2) (b : Fin 2 → Bool)
    (hT : T ∈ population F) (hel : ∀ i, coord U i ∉ T)
    (hm : 0 < (m q:ℝ)) :
    deviation T U b = deviation T U (fun _ => true) := by
  let c := signs b 0 * signs b 1
  have hc : |c| = 1 := by
    unfold c signs
    cases b 0 <;> cases b 1 <;> norm_num [eps]
  have hd (a) (ha : a ∈ T) :
      draw U b a - 1 = c * (draw U (fun _ => true) a - 1) := by
    have h (s : Fin 2 → Bool) := pair_identity (signed coeff (sites U) (signs s) a)
      (fun i => signed_unit U s i (fun h => hel i (h ▸ ha)))
    unfold draw c
    rw [h,h,Fin.prod_univ_two,Fin.prod_univ_two]
    simp only [signed, signs, eps, if_true, Int.cast_one]
    ring
  have hs := sum_congr (s₁:=T) rfl hd
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one,
    (mem_powersetCard.mp hT).2] at hs
  unfold deviation
  rw [show (4:ℝ)/2^2 = 1 by norm_num]
  have hcent (x : ℝ) : x / m q - 1 = (x - m q) / m q := by field_simp
  rw [hcent,hcent,hs,mul_div_assoc,abs_mul,hc,one_mul]

def normalize (b : Fin j → Bool) (hj : 0 < j) : Masks j :=
  fun i => if b ⟨0,hj⟩ then b ⟨i.val+1,by have := i.isLt; split at this <;> omega⟩
           else !(b ⟨i.val+1,by have := i.isLt; split at this <;> omega⟩)

theorem normal_form (b : Fin j → Bool) (hj : 0 < j) (hne : j ≠ 2) :
    decode (normalize b hj) =
      if b ⟨0,hj⟩ then b else fun i => !(b i) := by
  funext i
  by_cases hi : 0 < i.val
  · have e : (⟨i.val-1+1,by omega⟩ : Fin j) = i := Fin.ext (by simp; omega)
    simp only [decode, dif_pos (show 0 < i.val ∧ j ≠ 2 from ⟨hi,hne⟩), normalize,e]
    split <;> rfl
  · have e : i = ⟨0,hj⟩ := Fin.ext (by simp; omega)
    subst i
    simp only [decode]
    cases h : b ⟨0,hj⟩ <;> simp [h]

theorem reduction (U : Sites F j) (b : Fin j → Bool) (hj : 0 < j)
    (hT : T ∈ population F) (hel : ∀ i, coord U i ∉ T)
    (hm : 0 < (m q:ℝ)) :
    deviation T U b = deviation T U (decode (normalize b hj)) := by
  by_cases hj2 : j = 2
  · subst j
    rw [pair_reduction U b hT hel hm]
    congr 1
    funext i
    simp [decode]
  rw [normal_form b hj hj2]
  split
  · rfl
  · simp only [deviation, draw_flip U]

/-- A label of the actual restricted family. Its Boolean selects one of the
two opposite sections belonging to a form. -/
abbrev Marks {F : Type} (T : Finset (Point F)) := ↥T × Bool

def original (u : Marks T) : Label F := (u.1.val,u.2)

def piece (T : Finset (Point F)) (z : Point F) (s : Bool) :=
  univ.filter fun u : Marks T => val z (original u) = eps s

def overlap (T : Finset (Point F)) (U : Finset (Point F)) (s : Point F → Bool) :=
  univ.filter fun u : Marks T => ∀ z ∈ U, val z (original u) = eps (s z)

theorem mem_piece (z : Point F) (s : Bool) (u : Marks T) :
    u ∈ piece T z s ↔ val z (original u) = eps s := by simp [piece]

theorem mem_overlap (U : Finset (Point F)) (s : Point F → Bool) (u : Marks T) :
    u ∈ overlap T U s ↔ ∀ z ∈ U, u ∈ piece T z (s z) := by
  simp only [overlap,mem_filter, mem_univ,true_and,mem_piece]

theorem mark_sign {x : ℤ} (b s : Bool) :
    eps b * x = eps s ↔ (eps s:ℝ) * x = eps b := by
  cases b <;> cases s <;> norm_num [eps] <;> norm_cast <;> omega

theorem mark_eval (U : Sites F j) (s : Point F → Bool) (a : ↥T) (b : Bool) :
    (∀ z ∈ U.val, val z (original (T:=T) (a,b)) = eps (s z)) ↔
      ∀ i, signed coeff (sites U) (signs (s ∘ coord U)) a.val i = (eps b:ℝ) := by
  rw [← all_coords U]
  exact forall_congr' fun i => mark_sign b (s (coord U i))

theorem joint_count (hj : 0 < j) (z : Fin j → ℝ) :
    2 * (∑ b : Bool, if ∀ i, z i = (eps b:ℝ) then (1:ℝ) else 0) = joint z := by
  rw [Fintype.sum_bool]
  simp only [eps,if_true,Bool.false_eq_true,if_false,Int.cast_one,Int.cast_neg,joint]
  by_cases hp : ∀ i, z i = 1
  · have hn : ¬ ∀ i, z i = -1 := by
      intro hn
      let i : Fin j := ⟨0,hj⟩
      linarith [hp i, hn i]
    rw [if_pos hp, if_neg hn, if_pos (Or.inl hp)]; norm_num
  · rw [if_neg hp]
    by_cases hn : ∀ i, z i = -1
    · rw [if_pos hn,if_pos (Or.inr hn)]; norm_num
    · rw [if_neg hn,if_neg (not_or.mpr ⟨hp,hn⟩)]; norm_num

/-- Translate empirical frequencies into the cardinality of a genuine
intersection of blocks on the 2m labels. -/
theorem overlap_sum (T : Finset (Point F)) (U : Sites F j)
    (hj : 0 < j) (s : Point F → Bool) :
    2 * ((overlap T U.val s).card:ℝ) = ∑ a ∈ T, draw U (s ∘ coord U) a := by
  unfold overlap
  rw [← sum_boole,Fintype.sum_prod_type,mul_sum,← sum_coe_sort T]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [mark_eval U s a]
  exact joint_count hj _

def mass (T : Finset (Point F)) (Y : Finset (Marks T)) : ℚ :=
  4 * Y.card / (2 * (T.card:ℚ))

omit [Field F] [Fintype F] [DecidableEq F] in
theorem mass_eq_real (T : Finset (Point F)) (Y : Finset (Marks T)) :
    (mass T Y : ℝ) = 2 * (Y.card:ℝ) / T.card := by
  unfold mass
  push_cast
  rw [show (4:ℝ)*Y.card = 2*(2*Y.card) by ring, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem empirical (U : Sites F j) (hj : 0 < j) (s : Point F → Bool)
    (hT : T ∈ population F) :
    |(mass T (overlap T U.val s) : ℝ) - 4/2^j| = deviation T U (s ∘ coord U) := by
  rw [mass_eq_real,overlap_sum T U hj, (mem_powersetCard.mp hT).2]
  rfl

/-- The exact four columns of the incidence table in §A.1. -/
def lo (j : ℕ) : ℚ :=
  if j = 2 then 0.9895 else if j = 3 then 0.486 else if j = 4 then 0.234 else 0.105
def hi (j : ℕ) : ℚ :=
  if j = 2 then 1.0105 else if j = 3 then 0.514 else if j = 4 then 0.266 else 0.145

def Bounds (T R : Finset (Point F)) : Prop :=
  ∀ U ⊆ R, 2 ≤ U.card → U.card ≤ 5 → ∀ s : Point F → Bool,
    lo U.card ≤ mass T (overlap T U s) ∧ mass T (overlap T U s) ≤ hi U.card

theorem interval {x : ℚ} (hj : 2 ≤ j) (hj' : j ≤ 5)
    (h : |(x:ℝ)-4/2^j| < threshold j) : lo j ≤ x ∧ x ≤ hi j := by
  suffices (lo j:ℝ) ≤ x ∧ (x:ℝ) ≤ hi j by exact_mod_cast this
  rw [abs_lt] at h
  rcases (show j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl|rfl|rfl|rfl <;>
    norm_num [lo,hi,threshold,β,tol] at h ⊢ <;> constructor <;> linarith

theorem bounds_of_no_violation {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (σ : F →+* K) (hT : T ∈ population F) (hR : R ⊆ eligible T) (hm : 0 < (m q:ℝ))
    (hvalid : ∀ j : ℕ, 2 ≤ j → j ≤ 5 → ∀ i ∈ tests F K j, drop i ∈ R → T ∉ event σ i) :
    Bounds T R := by
  intro U hU h₂ h₅ s
  let u : Sites F U.card := ⟨U,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  have hp : 0 < U.card := by omega
  let b := normalize (s ∘ coord u) hp
  have hel (i) := (mem_sdiff.mp (hR (hU (coord_mem u i)))).2
  have hmiss : T ∉ violation u b :=
    hvalid U.card h₂ h₅ (key K U.card (u,b)) (mem_map.mpr ⟨(u,b),mem_univ _,rfl⟩)
      (hU (drop_mem u b hp))
  apply interval h₂ h₅
  change |(mass T (overlap T u.val s) : ℝ)-4/2^U.card| < _
  rw [empirical u hp s hT, reduction u _ hp hT hel hm]
  exact lt_of_not_ge (fun h => hmiss (mem_filter.mpr ⟨hT,hel,h⟩))

end Incidence

section Selection

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {T R : Finset (Point F)}
local notation "q" => Fintype.card F

structure Good (T R : Finset (Point F)) : Prop where
  size : T.card = m q
  eligible : R ⊆ FP.Sample.eligible T
  bounds : Bounds T R
  margin : 2 * ((q:ℝ)-1) - 2*(R.card:ℝ)*(1+θ) < 0

theorem select_over (σ : F →+* K) (hF : ringChar F ≠ 2)
    (hK : ringChar K ≠ 2) (hcard : Fintype.card K = q^2) (hq : 140000000 ≤ q) :
    ∃ T R, Good T R ∧ BothSigns σ T := by
  have hq' : 140000000 ≤ (q:ℝ) := by exact_mod_cast hq
  obtain ⟨T,ht,R,hr,hs,hv,hm,_⟩ :=
    selection_and_degree hq' (experiments σ hF hK hcard hq') eligible eligible_count drop
  have hp : 0 < (m q:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide) (m_eight hq')
  exact ⟨T,R,⟨(mem_powersetCard.mp ht).2,hr,bounds_of_no_violation σ ht hr hp hv,hm⟩,
    signs_hold σ T ht hs⟩

omit [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] in
theorem char_transfer (σ : F →+* K) (hF : ringChar F ≠ 2) : ringChar K ≠ 2 := by
  have : CharP K (ringChar F) := (σ.charP_iff σ.injective _).mp (ringChar.charP F)
  rwa [ringChar.eq K (ringChar F)]

/-- The sign condition is independent of the chosen realization of the
quadratic extension and its embedding of the ground field. -/
def NonliftingSigns (T : Finset (Point F)) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (σ : F →+* K),
    Fintype.card K = q^2 → BothSigns σ T

omit [DecidableEq F] in
theorem all_extensions (σ : F →+* K) (hF : ringChar F ≠ 2)
    (hcard : Fintype.card K = q^2) (hb : BothSigns σ T) : NonliftingSigns T := by
  intro L _ _ _ τ hl t ht
  let : Algebra F K := σ.toAlgebra
  let : Algebra F L := τ.toAlgebra
  have hrk : Module.finrank F L = Module.finrank F K := by
    apply (Nat.pow_right_inj (Fintype.one_lt_card (α:=F))).mp
    rw [← Module.card_eq_pow_finrank, ← Module.card_eq_pow_finrank, hcard, hl]
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (dvd_of_eq hrk)
  have hinj : Function.Injective φ := φ.toRingHom.injective
  have hcomm (u : F) : φ (τ u) = σ u := φ.commutes u
  have ht' (u : F) : φ t ≠ σ u := by
    rw [← hcomm]
    exact fun h => ht u (hinj h)
  have hχ (a : Point F) :
      quadraticChar K (line σ a (φ t)) = quadraticChar L (line τ a t) := by
    have hn := line_ne τ a (x:=t) (fun u => (ht u).symm)
    have heq : line σ a (φ t) = φ (line τ a t) := by
      simp only [line,map_add,map_mul,hcomm]
    have he : φ (line τ a t) ≠ 0 := by
      rw [← map_zero φ]; exact fun h => hn (hinj h)
    rw [heq,quadraticChar_eq_pow_of_char_ne_two (char_transfer σ hF) he,
      quadraticChar_eq_pow_of_char_ne_two (char_transfer τ hF) hn,hcard,hl,← map_pow]
    have hf (u : L) : φ u = 1 ↔ u = 1 := by
      rw [← map_one φ,hinj.eq_iff]
    simp only [hf]
  simpa only [hχ] using hb (φ t) ht'

/-- There are no external sampling, incidence or extension hypotheses here.
This statement applies to the field of any odd prime power in the range. -/
theorem select (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hq : 140000000 ≤ Fintype.card F) :
    ∃ T R : Finset (Point F), Good T R ∧ NonliftingSigns T := by
  classical
  let p := ringChar F
  have : Fact p.Prime := ⟨(FiniteField.card F p).choose_spec.1⟩
  let : Algebra (ZMod p) F := ZMod.algebra F p
  let d := Module.finrank (ZMod p) F
  have hd : 0 < d := Module.finrank_pos
  let K := GaloisField p (d*2)
  let : Fintype K := Fintype.ofFinite _
  have hc : Fintype.card K = (Fintype.card F)^2 := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p _ (by positivity),
      pow_mul,FiniteField.pow_finrank_eq_card]
  have hdiv : Module.finrank (ZMod p) F ∣ Module.finrank (ZMod p) K := by
    rw [GaloisField.finrank p (by positivity)]
    exact dvd_mul_right d 2
  obtain ⟨σ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdiv
  obtain ⟨T,R,H,hb⟩ := select_over σ.toRingHom hF (char_transfer σ.toRingHom hF) hc hq
  exact ⟨T,R,H,all_extensions σ.toRingHom hF hc hb⟩

end Selection

section Directions
open FP.BinF
open FP.Matching (Cross)
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  {T R : Finset (Point F)} {z w : Point F}
local notation "q" => Fintype.card F

abbrev Face {F : Type} (T : Finset (Point F)) := Finset (Marks T)
abbrev Family {F : Type} (T : Finset (Point F)) := Finset (Face T)
def weight {F : Type} (T : Finset (Point F)) : ℚ := 4 / (2*(T.card:ℚ))

omit [Field F] [Fintype F] [DecidableEq F] in
theorem weighted (Y : Face T) : Matching.mass (weight T) Y = mass T Y := by
  rw [Matching.mass,sum_const,nsmul_eq_mul,mass,weight]
  ring

omit [Field F] [Fintype F] [DecidableEq F] in
theorem marks_card (T : Finset (Point F)) :
    Fintype.card (Marks T) = 2*T.card := by simp [Marks,mul_comm]

theorem Good.large (g : Good T R) (hq : 140000000 ≤ q) : 8 ≤ T.card := by
  rw [g.size]
  exact m_eight (by exact_mod_cast hq)

theorem Good.available (g : Good T R) (hz : z ∈ R) : z ∉ T :=
  (mem_sdiff.mp (g.eligible hz)).2

def interchange {F : Type} (T : Finset (Point F)) : Marks T ≃ Marks T where
  toFun u := (u.1,!u.2)
  invFun u := (u.1,!u.2)
  left_inv u := by simp
  right_inv u := by simp

theorem piece_exclusive (hz : z ∉ T) (u : Marks T) : Sign (val z (original u)) :=
  (eps_sign u.2).mul (off_pair (fun h => hz (h.symm ▸ u.1.property)))

theorem piece_complement (hz : z ∉ T) (b : Bool) :
    (piece T z b)ᶜ = piece T z (!b) := by
  ext u
  rw [mem_compl,mem_piece,mem_piece]
  rcases piece_exclusive hz u with h|h <;> rw [h] <;> cases b <;> decide

theorem piece_interchange (hz : z ∉ T) (b : Bool) (u : Marks T) :
    interchange T u ∈ piece T z b ↔ u ∉ piece T z b := by
  rw [mem_piece, mem_piece]
  have h : val z (original (interchange T u)) = -val z (original u) := by
    rcases u with ⟨a,c⟩
    cases c <;> simp [interchange, original, Blocks.val, eps]
  rw [h]
  rcases piece_exclusive hz u with e|e <;> rw [e] <;> cases b <;> decide

theorem piece_card (T : Finset (Point F)) (z : Point F) (b : Bool) :
    (piece T z b).card + (if z ∈ T then 1 else 0) = T.card := by
  have hc : ((piece T z b).card : ℤ) =
      ∑ a ∈ T, (1 - if z = a then (1:ℤ) else 0) := by
    unfold piece
    rw [← sum_boole,Fintype.sum_prod_type,← sum_coe_sort T]
    refine sum_congr rfl fun a _ => ?_
    exact fiber_count z a.val (eps_sign b)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sum_ite_eq] at hc
  by_cases h : z ∈ T <;> simp only [h,if_true,if_false] at hc ⊢ <;> omega

theorem piece_half (hT : 0 < T.card) (hz : z ∉ T) (b : Bool) :
    mass T (piece T z b) = 2 := by
  have hc := piece_card T z b
  rw [if_neg hz,add_zero] at hc
  have hp : 0 < (T.card:ℚ) := by exact_mod_cast hT
  rw [mass,hc]
  field_simp
  norm_num

def faces (T R : Finset (Point F)) : Family T :=
  (R ×ˢ univ).image fun p : Point F × Bool => piece T p.1 p.2

theorem mem_faces (Z : Face T) :
    Z ∈ faces T R ↔ ∃ z ∈ R, ∃ b, Z = piece T z b := by
  constructor
  · intro h
    obtain ⟨⟨z,b⟩,hz,hv⟩ := mem_image.mp h
    exact ⟨z,(mem_product.mp hz).1,b,hv.symm⟩
  · rintro ⟨z,hz,b,rfl⟩
    exact mem_image.mpr ⟨(z,b),mem_product.mpr ⟨hz,mem_univ _⟩,rfl⟩

theorem face_comp (g : Good T R) {Z : Face T} (hZ : Z ∈ faces T R) :
    Zᶜ ∈ faces T R := by
  obtain ⟨z,hz,b,rfl⟩ := (mem_faces _).mp hZ
  exact (mem_faces _).mpr ⟨z,hz,!b,piece_complement (g.available hz) b⟩

theorem pair_interval (g : Good T R) (hz : z ∈ R) (hw : w ∈ R) (hne : z ≠ w)
    (b c : Bool) :
    0.9895 ≤ mass T (piece T z b ∩ piece T w c) ∧
    mass T (piece T z b ∩ piece T w c) ≤ 1.0105 := by
  let s (u : Point F) := if u = z then b else c
  have hc : ({z,w} : Finset (Point F)).card = 2 := card_eq_two.mpr ⟨z,w,hne,rfl⟩
  have hh := g.bounds {z,w} (insert_subset hz (singleton_subset_iff.mpr hw)) (by omega) (by omega) s
  have he : overlap T {z,w} s = piece T z b ∩ piece T w c := by
    ext u
    simp [mem_overlap,s,hne.symm]
  rw [hc,he] at hh
  exact hh

theorem directions_distinct (g : Good T R) (hT : 0 < T.card)
    (hz : z ∈ R) (hw : w ∈ R) (hne : z ≠ w) (b c : Bool) :
    Different (piece T z b) (piece T w c) := by
  have h (u : Bool) : piece T z u ≠ piece T w c := by
    intro he
    have hh := (pair_interval g hz hw hne u c).2
    rw [he,inter_self,piece_half hT (g.available hw)] at hh
    norm_num at hh
  exact ⟨h b, by rw [piece_complement (g.available hz)]; exact h _⟩

/-- An intersection of a family of blocks. -/
def meet (A : Family T) : Face T := univ.filter fun x => ∀ Z ∈ A, x ∈ Z
def compatible (A : Family T) := ∀ Z ∈ A, Zᶜ ∉ A

variable {A B : Family T} {Z W : Face T}

omit [Field F] [Fintype F] in
theorem mem_meet (x : Marks T) : x ∈ meet A ↔ ∀ Z ∈ A, x ∈ Z := by simp [meet]

omit [Field F] [Fintype F] in
theorem meet_union (A B : Family T) : meet (A ∪ B) = meet A ∩ meet B := by
  ext x
  simp only [mem_inter,mem_meet,mem_union]
  constructor
  · intro h
    exact ⟨fun Z hz => h Z (.inl hz), fun Z hz => h Z (.inr hz)⟩
  · rintro ⟨ha,hb⟩ Z (hz|hz)
    · exact ha Z hz
    · exact hb Z hz

omit [Field F] [Fintype F] in
theorem meet_insert (Z : Face T) (A : Family T) : meet (insert Z A) = meet A ∩ Z := by
  ext x
  simp [mem_meet,and_comm]

omit [Field F] [Fintype F] in
theorem meet_pair (Z W : Face T) : meet {Z,W} = Z ∩ W := by
  ext x
  simp [mem_meet]

omit [Field F] [Fintype F] in
theorem meet_compatible (h : (meet A).Nonempty) : compatible A := by
  obtain ⟨x,hx⟩ := h
  intro Z hz hcomp
  exact (mem_compl.mp ((mem_meet x).mp hx _ hcomp)) ((mem_meet x).mp hx _ hz)

/-- Pull an unlabelled family of compatible blocks back to a set of
parameters and an ordinary choice of signs. -/
theorem meet_bounds (g : Good T R) (hs : A ⊆ faces T R) (hc : compatible A)
    (hl : 2 ≤ A.card) (hu : A.card ≤ 5) :
    lo A.card ≤ mass T (meet A) ∧ mass T (meet A) ≤ hi A.card := by
  choose z hz b hb using fun Z : ↥A => (mem_faces Z.val).mp (hs Z.property)
  have hinj : Function.Injective z := by
    intro X Y hxy
    have h : X.val = piece T (z Y) (b X) := (hb X).trans (by rw [hxy])
    by_cases heq : b X = b Y
    · exact Subtype.ext (by rw [h,heq,hb Y])
    have hne : (!(b X)) = b Y := by
      revert heq
      cases b X <;> cases b Y <;> decide
    have he : X.valᶜ = Y.val := by rw [h,piece_complement (g.available (hz Y)),hne,hb Y]
    exact (hc X.val X.property (he.symm ▸ Y.property)).elim
  let U := univ.image z
  let s := Function.extend z b (fun _ => false)
  have hsub : U ⊆ R := image_subset_iff.mpr (fun i _ => hz i)
  have he : meet A = overlap T U s := by
    ext x
    rw [mem_meet,mem_overlap]
    constructor
    · intro h y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      unfold s
      rw [hinj.extend_apply, ← hb]
      exact h _ i.property
    · intro h Z hZ
      let i : ↥A := ⟨Z,hZ⟩
      have hh := h (z i) (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
      unfold s at hh
      rw [hinj.extend_apply, ← hb] at hh
      exact hh
  have hcard : U.card = A.card := by rw [card_image_of_injective _ hinj,card_univ,Fintype.card_coe]
  have h := g.bounds U hsub (by omega) (by omega) s
  rwa [hcard,← he] at h

omit [Field F] [Fintype F] in
theorem cross_absent (hc : Cross (meet A) Z) : Z ∉ A :=
  fun hz => hc.1 fun x hx => (mem_meet x).mp hx Z hz

omit [Field F] [Fintype F] in
theorem comp_insert (ha : compatible A) (hz : Zᶜ ∉ A) (hne : Zᶜ ≠ Z) :
    compatible (insert Z A) := by
  intro W hw hw'
  rcases mem_insert.mp hw with he|h
  · subst W
    exact (mem_insert.mp hw').elim hne hz
  rcases mem_insert.mp hw' with he|h'
  · apply hz
    rw [← he,compl_compl]
    exact h
  exact ha W h h'

omit [Field F] [Fintype F] in
theorem unequal_comp (hT : 0 < T.card) (Z : Face T) : Zᶜ ≠ Z := by
  obtain ⟨a,ha⟩ := card_pos.mp hT
  let x : Marks T := (⟨a,ha⟩,true)
  intro h
  have h' := mem_compl (a:=x) (s:=Z)
  rw [h] at h'
  exact (iff_not_self h')

open scoped Classical
def edges (T R : Finset (Point F)) : Family T :=
  univ.filter fun X => ∃ A ⊆ faces T R, A.card = 2 ∧ compatible A ∧ X = meet A

theorem edge_spec (i : ↥(edges T R)) :
    ∃ A ⊆ faces T R, A.card = 2 ∧ compatible A ∧ i.val = meet A :=
  (mem_filter.mp i.property).2

theorem edge_full (hT : 0 < T.card) (hz : Z ∈ faces T R) (hw : W ∈ faces T R)
    (hne : Different Z W) : ∃ i : ↥(edges T R), i.val = Z ∩ W := by
  refine ⟨⟨Z ∩ W,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,rfl⟩
  refine ⟨{Z,W}, insert_subset hz (singleton_subset_iff.mpr hw),
    card_eq_two.mpr ⟨Z,W,hne.1,rfl⟩,?_,(meet_pair Z W).symm⟩
  refine comp_insert ?_ (by simpa only [mem_singleton] using hne.2) (unequal_comp hT Z)
  intro U hU
  rw [mem_singleton.mp hU,mem_singleton]
  exact unequal_comp hT W

omit [Field F] [Fintype F] in
theorem card_union_three (ha : A.card = 2) (hb : B.card = 2)
    (hne : meet A ≠ meet B) : 3 ≤ (A ∪ B).card := by
  by_contra! h
  have h1 := eq_of_subset_of_card_le (show A ⊆ A ∪ B from subset_union_left) (by omega)
  have h2 := eq_of_subset_of_card_le (show B ⊆ A ∪ B from subset_union_right) (by omega)
  exact hne (congrArg _ (h1.trans h2.symm))

theorem bounds_union (g : Good T R) (hs : A ⊆ faces T R) (ht : B ⊆ faces T R)
    (ha : A.card = 2) (hb : B.card = 2) (hn : (meet A ∩ meet B).Nonempty) :
    0.234 ≤ mass T (meet A ∩ meet B) ∧
    (meet A ≠ meet B → mass T (meet A ∩ meet B) ≤ 0.514) := by
  rw [← meet_union] at hn ⊢
  have hl := card_le_card (show A ⊆ A ∪ B from subset_union_left)
  have hu := card_union_le A B
  have hh := meet_bounds g (union_subset hs ht) (meet_compatible hn) (by omega) (by omega)
  constructor
  · refine le_trans ?_ hh.1
    rcases (show (A ∪ B).card = 2 ∨ (A ∪ B).card = 3 ∨ (A ∪ B).card = 4 by omega)
      with h|h|h <;> norm_num [lo,h]
  · intro hne
    have := card_union_three ha hb hne
    refine le_trans hh.2 ?_
    rcases (show (A ∪ B).card = 3 ∨ (A ∪ B).card = 4 by omega)
      with h|h <;> norm_num [hi,h]

theorem edge_bounds (g : Good T R) (i : ↥(edges T R)) :
    0.9895 ≤ mass T i.val ∧ mass T i.val ≤ 1.0105 := by
  obtain ⟨A,hs,ha,hc,he⟩ := edge_spec i
  have h := meet_bounds g hs hc ha.ge (by omega)
  rw [ha,← he] at h
  exact h

theorem edge_sep (g : Good T R) (i k : ↥(edges T R)) (hik : i ≠ k) :
    mass T (i.val ∩ k.val) ≤ 0.514 := by
  by_cases hn : (i.val ∩ k.val).Nonempty
  · obtain ⟨A,hs,ha,_,he⟩ := edge_spec i
    obtain ⟨B,ht,hb,_,hf⟩ := edge_spec k
    rw [he,hf] at hn ⊢
    exact (bounds_union g hs ht ha hb hn).2 (fun h => hik
      (Subtype.ext (he.trans (h.trans hf.symm))))
  · rw [not_nonempty_iff_eq_empty.mp hn]
    norm_num [mass]

theorem edge_cross (g : Good T R) (i : ↥(edges T R)) (hz : Z ∈ faces T R)
    (hc : Cross i.val Z) : 0.486 ≤ mass T (i.val ∩ Z) := by
  obtain ⟨A,hs,ha,_,he⟩ := edge_spec i
  rw [he] at hc ⊢
  have hn := not_disjoint_iff_nonempty_inter.mp hc.2
  rw [← meet_insert] at hn ⊢
  have hcard : (insert Z A).card = 3 := by rw [card_insert_of_notMem (cross_absent hc),ha]
  have hh := meet_bounds g (insert_subset hz hs) (meet_compatible hn) (by omega) (by omega)
  rw [hcard] at hh
  exact hh.1

theorem edge_four (g : Good T R) (i k : ↥(edges T R)) (hn : (i.val ∩ k.val).Nonempty) :
    0.234 ≤ mass T (i.val ∩ k.val) := by
  obtain ⟨A,hs,ha,_,he⟩ := edge_spec i
  obtain ⟨B,ht,hb,_,hf⟩ := edge_spec k
  rw [he,hf] at hn ⊢
  exact (bounds_union g hs ht ha hb hn).1

theorem triple_card (g : Good T R) (i k : ↥(edges T R)) (hz : Z ∈ faces T R)
    (hn : (i.val ∩ k.val ∩ Z).Nonempty) :
    0.105 ≤ mass T (i.val ∩ k.val ∩ Z) ∧
    (i ≠ k → Cross i.val Z → Cross k.val Z → mass T (i.val ∩ k.val ∩ Z) ≤ 0.266) := by
  obtain ⟨A,hs,ha,_,he⟩ := edge_spec i
  obtain ⟨B,ht,hb,_,hf⟩ := edge_spec k
  have hu := card_insert_le Z (A ∪ B)
  have h4 := card_union_le A B
  have hl := card_le_card (show A ⊆ insert Z (A ∪ B) from
    Subset.trans subset_union_left (subset_insert _ _))
  rw [he,hf,← meet_union,← meet_insert] at hn ⊢
  have hh := meet_bounds g (insert_subset hz (union_subset hs ht)) (meet_compatible hn)
    (by omega) (by omega)
  constructor
  · refine le_trans ?_ hh.1
    unfold lo
    split_ifs <;> norm_num
  · intro hne hc hd
    have h3 := card_union_three ha hb
      (show meet A ≠ meet B from fun h => hne (Subtype.ext (he.trans (h.trans hf.symm))))
    have hnot : Z ∉ A ∪ B := by
      rw [mem_union]
      exact not_or.mpr ⟨cross_absent hc,cross_absent hd⟩
    have heq := card_insert_of_notMem hnot
    refine le_trans hh.2 ?_
    rcases (show (insert Z (A ∪ B)).card = 4 ∨ (insert Z (A ∪ B)).card = 5 by omega)
      with h|h <;> norm_num [hi,h]

theorem edge_compatible (g : Good T R) (hT : 0 < T.card) (i : ↥(edges T R))
    (hz : Z ∈ faces T R) (hw : W ∈ faces T R) (hd : Different Z W)
    (hZ : Cross i.val Z) (hW : Cross i.val W) :
    0.234 ≤ mass T (i.val ∩ (Z ∩ W)) := by
  obtain ⟨A,hs,ha,hc,he⟩ := edge_spec i
  rw [he] at hZ hW ⊢
  have hnc : Zᶜ ∉ insert W A := fun h =>
    (mem_insert.mp h).elim hd.2 (cross_absent ((cross_comp _ _).mpr hZ))
  have hpc := comp_insert (comp_insert hc (cross_absent ((cross_comp _ _).mpr hW))
    (unequal_comp hT W)) hnc (unequal_comp hT Z)
  have hz' : Z ∉ insert W A := fun h => (mem_insert.mp h).elim hd.1 (cross_absent hZ)
  have hcard : (insert Z (insert W A)).card = 4 := by
    rw [card_insert_of_notMem hz',card_insert_of_notMem (cross_absent hW),ha]
  have hh := meet_bounds g (insert_subset hz (insert_subset hw hs)) hpc (by omega) (by omega)
  rw [hcard,meet_insert,meet_insert,inter_assoc,inter_comm W Z] at hh
  exact hh.1

theorem edge_upper (g : Good T R) (i k : ↥(edges T R)) (hz : Z ∈ faces T R)
    (hne : i ≠ k) (hc : Cross i.val Z) (hd : Cross k.val Z) :
    mass T (i.val ∩ k.val ∩ Z) ≤ 0.266 := by
  by_cases hn : (i.val ∩ k.val ∩ Z).Nonempty
  · exact (triple_card g i k hz hn).2 hne hc hd
  · rw [not_nonempty_iff_eq_empty.mp hn]
    norm_num [mass]

theorem edge_five (g : Good T R) (i k : ↥(edges T R)) (hz : Z ∈ faces T R)
    (hn : ((i.val ∩ k.val) \ Z).Nonempty) :
    0.105 ≤ mass T ((i.val ∩ k.val) \ Z) := by
  have he : (i.val ∩ k.val) \ Z = i.val ∩ k.val ∩ Zᶜ := by ext; simp [and_assoc]
  rw [he] at hn ⊢
  exact (triple_card g i k (face_comp g hz) hn).1

/-- The actual height input. Edges are indexed by the underlying sets, so
the same intersection is never counted twice. -/
def data (g : Good T R) (hT : 0 < T.card) : BinF.Data (Marks T) ↥(edges T R) where
  w := weight T
  pos := by unfold weight; positivity
  total := by
    rw [weighted,mass,card_univ,marks_card]
    push_cast
    field_simp
  blocks := faces T R
  comp := fun _ => face_comp g
  half := by
    intro Z hZ
    obtain ⟨z,hz,b,rfl⟩ := (mem_faces _).mp hZ
    rw [weighted]
    exact piece_half hT (g.available hz) b
  swap := interchange T
  flip := by
    intro Z hZ x
    obtain ⟨z,hz,b,rfl⟩ := (mem_faces _).mp hZ
    exact piece_interchange (g.available hz) b x
  E := Subtype.val
  full := fun _ hz _ hw hd => edge_full hT hz hw hd
  size := by intro i; rw [weighted]; exact edge_bounds g i
  sep := by intro i k h; rw [weighted]; exact edge_sep g i k h
  cross := by intro i Z hz hc; rw [weighted]; exact edge_cross g i hz hc
  four := by intro i k hn; rw [weighted]; exact edge_four g i k hn
  upper := by intro i k Z hz hne hc hd; rw [weighted]; exact edge_upper g i k hz hne hc hd
  compatible := by
    intro i Z W hz hw hd hZ hW
    rw [weighted]
    exact edge_compatible g hT i hz hw hd hZ hW
  five := by intro i k Z hz hn; rw [weighted]; exact edge_five g i k hz hn

end Directions

section BasicHeight
open scoped Classical
open Finset FP.BinF FP.Matching
variable {α δ : Type} [Fintype α] [DecidableEq α] [Fintype δ]
  (D : BinF.Data α δ)

theorem height_bound (Y : Finset α) : D.h Y ≤ D.μ Y :=
  D.cost_bound (D.mem_ord Y)

theorem singleton_height (hw : D.w ≤ 1/4) (x : α) : D.h {x} = D.w := by
  have hx : D.μ {x} = D.w := by simp [BinF.Data.μ,Matching.mass]
  have hz (i : δ) : correction D.w (D.E i) {x} = 0 := by
    have h1 : Matching.mass D.w (D.E i ∩ {x}) ≤ D.w :=
      (monotone_mass D.pos.le inter_subset_right).trans_eq hx
    have he := BinF.split D.w (D.E i) {x}
    have hl := (D.size i).1
    unfold correction
    exact max_eq_left (by linarith)
  let t := (D.best {x}).choose
  have ht : D.h {x} = t.2 := rfl
  have ht' : t ∈ D.retained {x} := (D.best {x}).choose_spec.1
  obtain ⟨hm,hr⟩ := mem_filter.mp ht'
  have hc : t.1 ≤ D.w + 0.196 := (hr _ (D.mem_ord {x})).trans_eq (by rw [Data.ord,hx])
  simp only [Data.entries, mem_insert,mem_image] at hm
  rcases hm with he|he|⟨Z,_,he⟩
  · rw [ht,he]
    change D.μ {x} - 0.4 * (∑ i, correction D.w (D.E i) {x}) = _
    simp only [hx,hz,sum_const_zero,mul_zero,sub_zero]
  · rw [he] at hc
    change D.μ {x}ᶜ ≤ _ at hc
    rw [D.compl,hx] at hc
    linarith
  · rw [← he] at hc
    change 1 + D.μ (delta {x} Z) ≤ _ at hc
    linarith [D.nn (delta {x} Z)]

theorem block_height {Z : Finset α} (hz : Z ∈ D.blocks) : D.h Z ≤ 1-0.0057 := by
  have he : D.μ (delta Z Z) = 0 := by simp [delta,Data.μ,Matching.mass]
  have hk : D.Keep Z (D.cen Z Z) := by
    intro t ht
    change 1+D.μ (delta Z Z) ≤ _
    rw [he]
    simp only [Data.entries,mem_insert,mem_image] at ht
    rcases ht with h|h|⟨W,_,h⟩
    · rw [h]
      change 1+(0:ℚ) ≤ D.μ Z + _
      rw [show D.μ Z = 2 from D.half Z hz]
      norm_num
    · rw [h]
      change 1+(0:ℚ) ≤ D.μ Zᶜ + _
      rw [D.compl,show D.μ Z = 2 from D.half Z hz]
      norm_num
    · rw [← h]
      change 1+(0:ℚ) ≤ 1+D.μ (delta Z W)+_
      linarith [D.nn (delta Z W)]
  apply (D.bound (D.mem_cen hz Z) hk).trans
  have hn : 0 ≤ ∑ i, center D.w (D.E i) Z Z := by
    apply sum_nonneg
    intro i _
    unfold Matching.center
    split
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact le_rfl
  change 1 + D.μ (delta Z Z) - (0.0057 + 0.4 * ∑ i, center D.w (D.E i) Z Z) ≤ _
  linarith

theorem height_cleared (n : ℕ) (hn : n ≠ 0) (hw : D.w = 4/n) (Y : Finset α) :
    Binary.Cleared n (D.h Y) := by
  have hmass (X : Finset α) : Matching.mass D.w X = 4*X.card/n := by
    rw [Matching.mass,sum_const,nsmul_eq_mul,hw]
    ring
  have hor (X : Finset α) : Binary.Cleared n (D.O X) := by
    unfold Data.O ordValue
    rw [mul_sum,hmass]
    apply Binary.clear_sum _ _ _ _ (Binary.clear_size _ _ hn)
    intro i
    unfold correction
    rw [hmass]
    exact Binary.clear_ramp n _ hn
  have hcen (Z : Finset α) : Binary.Cleared n (D.C Z Y) := by
    unfold Data.C cenValue
    rw [← sub_sub,mul_sum]
    apply Binary.clear_sum
    · obtain ⟨z,hz⟩ := Binary.clear_size n (delta Y Z).card hn
      refine ⟨9943*(n:ℤ)+z,?_⟩
      rw [hmass]
      push_cast
      linarith
    · intro i
      unfold Matching.center
      split
      · unfold ramp correction
        rcases le_total (max 0 (0.0405 - Matching.mass D.w (D.E i ∩ Z ∩ Y)))
          (max 0 (0.0405 - Matching.mass D.w (D.E i \ (Z ∪ Y)))) with h|h
        · rw [max_eq_right h,hmass]; exact Binary.clear_ramp _ _ hn
        · rw [max_eq_left h,hmass]; exact Binary.clear_ramp _ _ hn
      · exact ⟨0,by simp⟩
  let t := (D.best Y).choose
  have ht : D.h Y = t.2 := rfl
  have hm : t ∈ D.entries Y := (mem_filter.mp (D.best Y).choose_spec.1).1
  rw [ht]
  simp only [Data.entries,mem_insert,mem_image] at hm
  rcases hm with he|he|⟨Z,_,he⟩
  · rw [he]; exact hor _
  · rw [he]; exact hor _
  · rw [← he]; exact hcen Z
end BasicHeight

section Projected
open FP.Intersection
open Polynomial

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {T R : Finset (Point F)}
local notation "q" => Fintype.card F

/-- Both signed contacts remain at every rational parameter. A zero pair
is recorded only for a selected form, with multiplicity d. -/
abbrev ContactIndex {F : Type} [Fintype F] (T : Finset (Point F)) :=
  (Point F × Bool) ⊕ (↥T × Fin (Fintype.card F / 2))

def project : ContactIndex T → Blocks.Contact F
  | .inl (z,b) => (z,.inl b)
  | .inr (a,i) => (a.val,.inr i)

def zeroPair (T : Finset (Point F)) (a : ↥T) : Face T :=
  univ.filter fun u : Marks T => u.1 = a

def contacts (T : Finset (Point F)) : ContactIndex T → Face T
  | .inl (z,b) => piece T z b
  | .inr (a,_) => zeroPair T a

theorem projected_mem (p : ContactIndex T) (u : Marks T) :
    u ∈ contacts T p ↔ original u ∈ Blocks.recorded (project p) := by
  rcases p with ⟨z,b⟩ | ⟨a,k⟩
  · rw [contacts,project,Blocks.recorded,Blocks.mem,mem_piece]
  · rw [contacts,project,Blocks.recorded]
    simp only [zeroPair,Blocks.pair,original,mem_filter,mem_univ,true_and]
    exact ⟨fun h => congrArg Subtype.val h.symm, fun h => Subtype.ext h.symm⟩

omit [Field F] [Fintype F] in
theorem zero_pair_card (a : ↥T) : (zeroPair T a).card = 2 := by
  have h : zeroPair T a = {(a,true),(a,false)} := by
    ext ⟨b,s⟩; cases s <;> simp [zeroPair]
  simp [h]

theorem stable_contacts (hT : 8 ≤ T.card) (p : ContactIndex T) :
    2 ≤ (contacts T p).card ∧ (contacts T p).card+2 ≤ Fintype.card (Marks T) := by
  rw [marks_card]
  rcases p with ⟨z,b⟩ | ⟨a,k⟩
  · rw [contacts]
    have := piece_card T z b
    split at this <;> omega
  · rw [contacts,zero_pair_card]; omega

omit [Field F] [Fintype F] [DecidableEq F] in
theorem original_inj : Function.Injective (original (T:=T)) := by
  rintro ⟨u,b⟩ ⟨v,c⟩ h
  simp only [original,Prod.mk.injEq] at h ⊢
  exact ⟨Subtype.ext h.1,h.2⟩

theorem projected_simple (hF : ringChar F ≠ 2) (z : Point F) (b : Bool)
    {u v : Marks T} (hu : u ∈ piece T z b) (hv : v ∈ piece T z b) (hne : u ≠ v) :
    rootMultiplicity 0 (sectionAt z (original u) - sectionAt z (original v)) = 1 :=
  simple_contact hF (eps_sign b) ((Blocks.mem _ _ _).mpr ((mem_piece _ _ _).mp hu))
    ((Blocks.mem _ _ _).mpr ((mem_piece _ _ _).mp hv)) (fun h => hne (original_inj h))

omit [DecidableEq F] in
theorem projected_zero (hF : ringChar F ≠ 2) (a : ↥T) :
    rootMultiplicity 0 (sectionAt a.val (original (T:=T) (a,true)) -
      sectionAt a.val (original (T:=T) (a,false))) = q/2 :=
  pair_contact hF a.val

omit [DecidableEq F] in
theorem projected_other {K : Type} [Field K] (σ : F →+* K) (hF : ringChar F ≠ 2)
    {t : K} (ht : ∀ u, σ u ≠ t) :
    Function.Injective (fun x : Marks T => sectionValue σ t (original x)) :=
  (no_other_collisions σ hF ht).comp original_inj

def retained (T R : Finset (Point F)) : Finset (ContactIndex T) :=
  (R ×ˢ univ).map ⟨Sum.inl, Sum.inl_injective⟩

omit [Field F] [DecidableEq F] in
theorem retained_card (T R : Finset (Point F)) : (retained T R).card = 2*R.card := by
  simp [retained,mul_comm]

/-- Height of §A.1, including both signs of every selected direction. -/
def height (g : Good T R) (hT : 8 ≤ T.card) : Height (Marks T) :=
  (data g (by omega)).h

theorem symmetric (g : Good T R) (hT : 8 ≤ T.card) (Y : Face T) :
    height g hT Yᶜ = height g hT Y :=
  (data g (by omega)).symm Y

theorem integral_height (g : Good T R) (hT : 8 ≤ T.card) (Y : Face T) :
    Binary.Cleared (2*T.card) (height g hT Y) := by
  refine height_cleared (data g (by omega)) _ (by omega) ?_ Y
  change weight T = _
  unfold weight
  push_cast
  rfl

theorem mark_height (g : Good T R) (hT : 8 ≤ T.card) (u : Marks T) :
    height g hT {u} = weight T := by
  refine singleton_height (data g (by omega)) ?_ u
  change weight T ≤ _
  have hp : 8 ≤ (T.card:ℚ) := by exact_mod_cast hT
  unfold weight
  rw [div_le_iff₀ (by linarith : 0 < 2 * (T.card:ℚ))]
  linarith

omit [Field F] [Fintype F] [DecidableEq F] in
theorem total_weight (hT : 8 ≤ T.card) :
    ∑ _u : Marks T, weight T = 4 := by
  have hp : 0 < T.card := by omega
  rw [sum_const,nsmul_eq_mul,card_univ,marks_card,weight]
  push_cast
  field_simp

theorem all_losses (g : Good T R) (hT : 8 ≤ T.card) (p : ContactIndex T) :
    height g hT (contacts T p) - mass T (contacts T p) ≤ 0 := by
  apply sub_nonpos.mpr
  rw [← weighted]
  exact height_bound (data g (by omega)) _

theorem retained_losses (g : Good T R) (hT : 8 ≤ T.card)
    (p : ContactIndex T) (hp : p ∈ retained T R) :
    height g hT (contacts T p) - mass T (contacts T p) ≤ 1-0.0057-2 := by
  obtain ⟨⟨z,b⟩,hz,rfl⟩ := mem_map.mp hp
  have hr : z ∈ R := (mem_product.mp hz).1
  have hf : piece T z b ∈ faces T R := (mem_faces _).mpr ⟨z,hr,b,rfl⟩
  change height g hT (piece T z b) - mass T (piece T z b) ≤ _
  rw [piece_half (by omega) (g.available hr)]
  exact sub_le_sub (block_height (data g (by omega)) hf) le_rfl

theorem sum_losses (g : Good T R) (hT : 8 ≤ T.card) :
    ∑ p, (height g hT (contacts T p) - mass T (contacts T p)) ≤
      2 * (R.card:ℚ) * (1-0.0057-2) := by
  let f := fun p => height g hT (contacts T p) - mass T (contacts T p)
  have hs : ∑ p ∈ univ \ retained T R, f p ≤ 0 :=
    sum_nonpos fun p _ => all_losses g hT p
  have hb : ∑ p ∈ retained T R, f p ≤ ∑ _p ∈ retained T R, (1-0.0057-2:ℚ) :=
    sum_le_sum (retained_losses g hT)
  rw [sum_const, nsmul_eq_mul, retained_card] at hb
  push_cast at hb
  rw [← sum_sdiff (subset_univ (retained T R))]
  exact (add_le_add hs hb).trans_eq (zero_add _)

/-- The contact formula specialized to the selected family and its actual
height. This gives the strict sign before clearing denominators. -/
theorem negative (g : Good T R) (hT : 8 ≤ T.card) (hF : ringChar F ≠ 2) :
    liftedDegree (height g hT) (contacts T) ((q/2:ℕ):ℚ) < 0 := by
  rw [Intersection.contacts]
  simp only [mark_height, total_weight hT]
  have hm (Y : Face T) : ∑ _i ∈ Y, weight T = mass T Y := weighted Y
  simp_rw [hm]
  have hmargin : 2*((q:ℚ)-1) - 2*(R.card:ℚ)*(1+(0.0057:ℚ)) < 0 := by
    have h := g.margin
    unfold θ at h
    apply (Rat.cast_lt_zero (K:=ℝ)).mp
    norm_num at h ⊢
    exact h
  have hq : (q:ℚ) = 2*((q/2:ℕ):ℚ)+1 := by
    exact_mod_cast (show q = 2*(q/2)+1 by have := FiniteField.odd_card_of_char_ne_two hF; omega)
  linarith only [sum_losses g hT,hmargin,hq]

end Projected

/-- Selection, all four incidence bounds, the sign criterion and the
integral height with strictly negative contact degree. -/
theorem selection (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (hq : 140000000 ≤ Fintype.card F) :
    ∃ (T R : Finset (Point F)) (g : Good T R) (hT : 8 ≤ T.card),
      NonliftingSigns T ∧ T.card = m (Fintype.card F) ∧
      Fintype.card (Marks T) = 2*m (Fintype.card F) ∧
      (∀ Y, Binary.Cleared (2*T.card) (height g hT Y)) ∧
      Intersection.liftedDegree (height g hT) (contacts T) ((Fintype.card F/2:ℕ):ℚ) < 0 := by
  obtain ⟨T,R,g,hs⟩ := select F hF hq
  have ht := g.large hq
  exact ⟨T,R,g,ht,hs,g.size,by rw [marks_card,g.size],integral_height g ht,negative g ht hF⟩

end
end FP.Sample
