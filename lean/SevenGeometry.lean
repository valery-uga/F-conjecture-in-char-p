import Small
import SevenCheck
import Blocks
import ProjectLift
import Mathlib.Data.ZMod.Basic

/-!
# The seventeen marked sections in characteristic seven
The finite points of the ruled surface carry exactly the sixteen signed
cubics of §3.  The extra point, encoded by none, is the infinity section,
distinct from the two *finite* sections indexed by the direction ∞.
-/
namespace FP.Seven.Geometry
open Finset Polynomial

abbrev F := ZMod 7
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
theorem charF : ringChar F ≠ 2 := by rw [ringChar.eq F 7]; decide
theorem orderF : Fintype.card F = 7 := ZMod.card _
theorem half : Fintype.card F / 2 = 3 := by rw [orderF]

def direction (i : Fin 8) : Option F :=
  if i.val = 7 then none else some (i.val : F)

def index (i : Label) : Fin 8 := ⟨i.val/2, by omega⟩

def decode (i : Label) : Blocks.Label F :=
  (direction (index i), decide (i.val % 2 = 0))

theorem direction_bijective : Function.Bijective direction := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨by change ∀ i j, direction i = direction j → i = j; decide +kernel,
    by rw [Fintype.card_option, Fintype.card_fin, orderF]⟩

theorem decode_bijective : Function.Bijective decode := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨by change ∀ i j, decode i = decode j → i = j; decide +kernel,
    by rw [Blocks.label_card, Fintype.card_fin, orderF]⟩

/-- Evaluate the signed homogeneous cubic at the chosen rational vector. -/
def cubic (z : Option F) (i : Label) : F :=
  (Blocks.eps (decode i).2 : F) * Blocks.ev z (decode i).1 ^ 3

theorem cubic_eq (z : Option F) (i : Label) :
    (Blocks.sectionAt z (decode i)).eval 0 = cubic z i := by
  simp only [Blocks.sectionAt,eval_mul,eval_pow,eval_C,eval_add,eval_X,mul_zero,add_zero,
    half,cubic]

set_option maxHeartbeats 1500000 in
theorem signed_fiber : ∀ j i : Label,
    cubic (decode j).1 i = (Blocks.eps (decode j).2 : F) ↔ i ∈ block j := by
  decide +kernel

theorem zero_fiber : ∀ z : Fin 8, ∀ i : Label,
    direction z = (decode i).1 ↔ i ∈ pair z := by decide +kernel

/-- Relabel a subset of §3 by the code in Seven.lean. -/
def number (s : Finset (Blocks.Label F)) : Sub := univ.filter fun i => decode i ∈ s

theorem number_block (j : Label) : number (Blocks.signedBlock (decode j)) = block j := by
  ext i
  rw [number,mem_filter,and_iff_right (mem_univ _),Blocks.signedBlock, Blocks.mem,
    ← signed_fiber, ← cubic_eq, Blocks.section_value charF]
  rcases Blocks.value_cases (decode j).1 (decode i) with he|he|he <;>
    rcases Blocks.eps_sign (decode j).2 with hs|hs <;> rw [he,hs] <;> decide +kernel

theorem number_pair (z : Fin 8) : number (Blocks.pair (direction z)) = pair z := by
  ext i
  simp only [number,Blocks.pair,mem_filter,mem_univ,true_and,zero_fiber]

theorem number_singleton (i : Label) : number {decode i} = {i} := by
  ext j
  simp [number,decode_bijective.1.eq_iff]

theorem size : Fintype.card (Option Label) = 17 := by
  rw [Fintype.card_option,Fintype.card_fin]

def weight (I : Marked) : ℚ := (h I : ℚ)

def restrict (w : Marked → ℚ) : Intersection.Height (Blocks.Label F) :=
  fun s => w (side (number s))

abbrev Point := Blocks.Label F
abbrev Forms := Point → F × F × F
abbrev Large := Option F → Bool → Finset Point
abbrev SmallFiber := Option F → Finset Point

/-- Coefficients (u,a,b) give the graph u(aS+bT)^3. -/
def forms : Forms := fun L => ((Blocks.eps L.2 : F), Blocks.coeff L.1)

noncomputable def chart (s : Forms) (z : Option F) (L : Point) : F[X] :=
  C (s L).1 * (C (Four.atPoint (s L).2 (Blocks.pt z)) +
    C (match z with | none => (s L).2.1 | some _ => (s L).2.2) * X)^3

theorem chart_eq (z : Option F) (L : Point) :
    chart forms z L = Blocks.sectionAt z L := by
  rw [Blocks.sectionAt,half]
  cases z <;> rfl

variable {K : Type} [Field K]

def affine (s : Forms) (ι : F →+* K) (x : K) (L : Point) :=
  ι (s L).1 * (ι (s L).2.1 + ι (s L).2.2 * x)^3

theorem affine_eq (ι : F →+* K) (x : K) :
    affine forms ι x = Blocks.sectionValue ι x := by
  funext L
  rw [Blocks.sectionValue,half]
  rfl

/-- The graph of the infinity section is disjoint from all the cubics,
including the graphs of the two constant sections. -/
def values (s : Forms) (ι : F →+* K) (x : K) : Option Label → Option K :=
  Option.map (affine s ι x ∘ decode)

theorem star_disjoint (s : Forms) (ι : F →+* K) (x : K) (i : Label) :
    values s ι x none ≠ values s ι x (some i) := by simp [values]

theorem away (ι : F →+* K) (x : K) (hx : ∀ a, ι a ≠ x) :
    Function.Injective (values forms ι x) := by
  have inj := (Blocks.no_other_collisions ι charF hx).comp decode_bijective.1
  intro i j
  cases i <;> cases j <;> simp [values,affine_eq]
  exact fun h => inj h

/-- Conditions on arbitrary cubics and proposed collision sets. One
blow-up separates a transverse group. For two branches the contact
order gives the number of consecutive blow-ups. -/
structure Contacts (s : Forms) (U : Large) (Z : SmallFiber) : Prop where
  rational : ∀ z L M, (chart s z L).eval 0 = (chart s z M).eval 0 ↔
    (L ∈ Z z ∧ M ∈ Z z) ∨ (L ∈ U z true ∧ M ∈ U z true) ∨
      (L ∈ U z false ∧ M ∈ U z false)
  disjoint : ∀ z, Disjoint (U z true) (U z false) ∧
    Disjoint (U z true) (Z z) ∧ Disjoint (U z false) (Z z)
  large : ∀ z b, 2 ≤ (U z b).card ∧ (U z b).card ≤ 15
  simple : ∀ z b L M, L ∈ U z b → M ∈ U z b → L ≠ M →
    rootMultiplicity 0 (chart s z L - chart s z M) = 1
  triple : ∀ z, ∃ L M, L ≠ M ∧ Z z = {L,M} ∧
    rootMultiplicity 0 (chart s z L - chart s z M) = 3
  elsewhere : ∀ {E : Type} [Field E] (ι : F →+* E) (x : E), (∀ a, ι a ≠ x) →
    Function.Injective (values s ι x)

def groups : Large := fun z b => Blocks.block z (Blocks.eps b)

private theorem disjoint_zero (z : Option F) (b : Bool) :
    Disjoint (groups z b) (Blocks.pair z) := by
  refine disjoint_left.mpr fun L hl hp => ?_
  have he := (Blocks.zero_pair z L).mpr (mem_filter.mp hp).2
  exact (Blocks.eps_sign b).ne (((Blocks.mem _ _ _).mp hl).symm.trans he)

theorem cubic_contacts : Contacts forms groups Blocks.pair where
  rational z L M := by
    rw [chart_eq,chart_eq]
    exact Blocks.collision_iff charF z L M
  disjoint z := by
    refine ⟨disjoint_left.mpr fun L hp hn => ?_,disjoint_zero z true,disjoint_zero z false⟩
    have he : (1 : ℤ) = -1 := ((Blocks.mem _ _ _).mp hp).symm.trans ((Blocks.mem _ _ _).mp hn)
    contradiction
  large z b := by rw [groups,Blocks.block_card _ (Blocks.eps_sign _),orderF]; decide
  simple z b L M hl hm hne := by
    rw [chart_eq,chart_eq]
    exact Blocks.simple_contact charF (Blocks.eps_sign _) hl hm hne
  triple z := by
    refine ⟨(z,true),(z,false),by simp,?_,?_⟩
    · ext L
      obtain ⟨i,b⟩ := L
      cases b <;> simp [Blocks.pair,eq_comm]
    · rw [chart_eq,chart_eq,Blocks.pair_contact charF,half]
  elsewhere := away

def records (U : Large) (Z : SmallFiber) : Blocks.Contact F → Finset Point
  | (z,Sum.inl b) => U z b
  | (z,Sum.inr _) => Z z

theorem record_identity : records groups Blocks.pair = Blocks.recorded := by
  funext p
  obtain ⟨z,b|j⟩ := p <;> rfl

abbrev Weight := Marked → ℚ

def Symmetric (w : Weight) := ∀ I, w Iᶜ = w I

theorem symmetric : Symmetric weight := fun I => by rw [weight,weight,h_compl]

/-- The coefficients in D_h on stable splits (rooted at the added mark)
and the ψ coefficients, with the minus sign in (D_h) included. -/
theorem divisor_coefficients :
    (∀ I : Sub, weight (side I) = -(g I : ℚ)) ∧
    -weight {none} = 37 ∧ ∀ i, -weight {some i} = 0 := by
  simp [weight,h_side,star,finite_singleton]

theorem stable_range (I : Sub) :
    2 ≤ (side I).card ∧ 2 ≤ (side I)ᶜ.card ↔ 2 ≤ I.card ∧ I.card ≤ 15 := by
  have hi : Function.Injective (some : Label → Option Label) := @Option.some.inj _
  rw [card_compl, size, side, card_image_of_injective _ hi]
  omega

theorem flag_formula {I J K L : Marked} (p : Partition I J K L) :
    Intersection.fDegree weight I J K L = (fDegree I J K L : ℚ) := by
  have ad : I ∪ L = (J ∪ K)ᶜ := by
    apply complements
    · rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
      exact ⟨⟨p.ij.symm,p.jl⟩,p.ik.symm,p.kl⟩
    · rw [← union_assoc,union_comm _ I,← union_assoc,p.cover]
  rw [Intersection.fDegree,ad,symmetric _]
  simp only [weight,fDegree,Int.cast_sub,Int.cast_add]
  ring

open Numerical

/-- Inputs from §2. The two rules are generic in the weight. The second
applies to arbitrary signed cubics admitting the indicated local
description and is (lifted) with the ψ contribution of the section at
infinity included. No test values, table entries, or final degrees are
inputs. The curve constructor is used only on families with Contacts. -/
structure IntersectionFacts (X : Space) where
  divisor : Weight → X.Divisor
  curve : Forms → X.Curve
  flags : ∀ w, Symmetric w → ∀ f, X.IsF f →
    ∃ I J K L, Partition I J K L ∧
      X.degree (divisor w) f = Intersection.fDegree w I J K L
  sections : ∀ s U Z, Contacts s U Z → ∀ w, Symmetric w →
    X.degree (divisor w) (curve s) =
      Intersection.liftedDegree (restrict w) (records U Z) 3 - 3 * w {none}

variable {X : Space} (G : IntersectionFacts X)

theorem flag_values (f : X.Curve) (hf : X.IsF f) :
    ∃ I J K L, Partition I J K L ∧ X.degree (G.divisor weight) f = (fDegree I J K L : ℚ) := by
  obtain ⟨I,J,K,L,p,e⟩ := G.flags weight symmetric f hf
  exact ⟨I,J,K,L,p,e.trans (flag_formula p)⟩

/-- The complete intersection functional in the exact indexing used
for the table. This also computes all the ψ and boundary degrees for
the lifted map before forming the particular divisor. -/
theorem section_formula (w : Weight) (hw : Symmetric w) :
    X.degree (G.divisor w) (G.curve forms) =
      (∑ j, w (side (block j))) + 3 * (∑ i, w (side (pair i))) -
        7 * (∑ i : Label, w {some i}) - 3 * w {none} := by
  have he := Fintype.sum_bijective decode decode_bijective
    (fun j => w (side (block j))) (fun x => restrict w (Blocks.signedBlock x))
    (fun j => by rw [restrict,number_block])
  rw [Fintype.sum_prod_type] at he
  simp only [Fintype.sum_bool,Blocks.signedBlock,Blocks.eps,↓reduceIte,Bool.false_eq_true] at he
  have hp := Fintype.sum_bijective direction direction_bijective
    (fun i => w (side (pair i))) (fun z => restrict w (Blocks.pair z))
    (fun i => by rw [restrict,number_pair])
  have hs := Fintype.sum_bijective decode decode_bijective
    (fun i => w {some i}) (fun L => restrict w {L})
    (fun i => by simp [restrict,number_singleton,side])
  have hh := Blocks.paired_degree (restrict w)
  rw [show ((Fintype.card F / 2 : ℕ) : ℚ) = 3 by rw [half]; norm_num,
    show (Fintype.card F : ℚ) = 7 by rw [orderF]; norm_num,sum_add_distrib,← mul_sum] at hh
  rw [G.sections _ _ _ cubic_contacts _ hw,record_identity,hh,he,hp,hs]

def starWeight (I : Marked) : ℚ := if I = {none} ∨ Iᶜ = {none} then -1 else 0

theorem star_symmetric : Symmetric starWeight := by
  intro I
  simp only [starWeight,compl_compl,or_comm]

private theorem not_star {I : Sub} (hI : I.card < 16) : starWeight (side I) = 0 := by
  have hi : Function.Injective (some : Label → Option Label) := @Option.some.inj _
  have hn : side I ≠ {none} := fun e => by
    have hh : (none : Option Label) ∈ side I := by rw [e]; simp
    simp [side] at hh
  have hc : (side I)ᶜ ≠ {none} := by
    intro e
    have h := congrArg Finset.card e
    rw [card_compl,size,side,card_image_of_injective _ hi,card_singleton] at h
    omega
  simp only [starWeight,if_neg (not_or.mpr ⟨hn,hc⟩)]

theorem psi_star : X.degree (G.divisor starWeight) (G.curve forms) = 3 := by
  have h₁ (i : Label) : starWeight {some i} = 0 := by
    simpa only [side,image_singleton] using not_star (I := {i}) (by simp)
  have h₂ (i : Fin 8) := not_star (I := pair i) (by rw [pair_size]; decide)
  have h₃ (j : Label) := not_star (I := block j) (by rw [block_size]; decide)
  rw [section_formula _ _ star_symmetric]
  norm_num [h₁,h₂,h₃,show starWeight {none} = -1 by simp [starWeight]]

theorem section_values :
    X.degree (G.divisor weight) (G.curve forms) =
      ((3 * g univ - (∑ i, g (block i)) - 3 * (∑ j, g (pair j)) : ℤ) : ℚ) := by
  rw [section_formula _ _ symmetric, full_value]
  simp only [weight,h_side,finite_singleton,star,Int.cast_neg,Int.cast_zero,
    sum_neg_distrib,sum_const_zero,mul_zero,sub_zero,Int.cast_sub,Int.cast_mul,Int.cast_sum]
  norm_num
  ring

theorem witness : X.FNef (G.divisor weight) ∧
    X.degree (G.divisor weight) (G.curve forms) = -1 := by
  constructor
  · intro f hf
    obtain ⟨I,J,K,L,p,e⟩ := flag_values G f hf
    rw [e]
    exact_mod_cast certified_F_curves p
  · rw [section_values,pullback_degree]
    norm_num

include G in
theorem seven : X.AtDegree (-1) :=
  FP.Small.seven finiteCheck _ _ (flag_values G) (section_values G)

include G in
theorem failure : ¬ X.FConjecture := X.fails (seven G) (by decide)

section Embedding

/-- The marked point at infinity forces a projective equivalence of
the finite configurations to be affine. The fixed marks ±1 force that
affine transformation to be the identity. -/
theorem affine_test (ι : F →+* K) (x y a b : K)
    (e : ∀ L, a * affine forms ι x L + b = affine forms ι y L) : x = y := by
  have ep := e (none,true)
  have en := e (none,false)
  simp [affine,forms,Blocks.coeff,Blocks.eps] at ep en
  have h2 : (2 : K) ≠ 0 := by
    intro h2
    exact (by decide +kernel : (2 : F) ≠ 0) (ι.injective (by rw [map_ofNat,h2,map_zero]))
  have ha : a = 1 := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ h2
    linear_combination ep - en
  have hb : b = 0 := by linear_combination ep - ha
  have e0 := e (some 0,true)
  have e1 := e (some 1,true)
  have em := e (some (-1),true)
  simp [affine,forms,Blocks.coeff,Blocks.eps,ha,hb] at e0 e1 em
  have h6 : (6 : K) ≠ 0 := by
    intro h6
    exact (by decide +kernel : (6 : F) ≠ 0) (ι.injective (by rw [map_ofNat,h6,map_zero]))
  apply mul_left_cancel₀ h6
  linear_combination e1 + em - 2 * e0

/-- Derivative of u(a+bT)^3 in the chart S=1. -/
def speed (s : Forms) (ι : F →+* K) (x : K) (L : Point) :=
  ι (s L).1 * 3 * ι (s L).2.2 * (ι (s L).2.1 + ι (s L).2.2 * x)^2

theorem velocity_test (ι : F →+* K) (x : K) (hx : ∀ i, ι i ≠ x) (a b : K)
    (e : ∀ L, a * affine forms ι x L + b = speed forms ι x L) : False := by
  have ep := e (none,true)
  have en := e (none,false)
  have e0 := e (some 0,true)
  simp [affine,speed,forms,Blocks.coeff,Blocks.eps] at ep en e0
  have h2 : (2 : K) ≠ 0 := by
    intro h2
    exact (by decide +kernel : (2 : F) ≠ 0) (ι.injective (by rw [map_ofNat,h2,map_zero]))
  have ha : a = 0 := by
    apply mul_left_cancel₀ h2
    linear_combination ep - en
  have hb : b = 0 := by linear_combination ep - ha
  have hx0 : x ≠ 0 := by simpa using (hx 0).symm
  have h3 : (3 : K) ≠ 0 := by
    intro h3
    exact (by decide +kernel : (3 : F) ≠ 0) (ι.injective (by rw [map_ofNat,h3,map_zero]))
  rw [ha,hb,zero_mul,zero_add] at e0
  exact mul_ne_zero h3 (pow_ne_zero 2 hx0) e0.symm

/-- A given positive block occurs once, and only over its own parameter.
There is no need to compare complementary sets after adding the star. -/
theorem positive_unique (z : Option F) (p : Blocks.Contact F) :
    records groups Blocks.pair p = groups z true ↔ p = (z,Sum.inl true) := by
  rw [record_identity]
  constructor
  · exact fun h => (Blocks.block_occurs charF p z true).mp (Or.inl h)
  · rintro rfl
    rfl

abbrev Ordinary (ι : F →+* K) := {x : K // ∀ i, ι i ≠ x}
abbrev Parameter (ι : F →+* K) := Option F ⊕ Ordinary ι

/-- The geometric point and tangent tests for a proper map. In the
interior use coordinates fixing the star, so the infinitesimal vector
fields have the form ax+b. At the boundary use the local multiplicity
of a stable rooted split. -/
structure MapFacts (G : IntersectionFacts X) (ι : F →+* K) where
  ModuliPoint : Type
  image : X.Curve → Parameter ι → ModuliPoint
  tangentZero : X.Curve → Parameter ι → Prop
  closedImmersion : X.Curve → Prop
  interior : ModuliPoint → Prop
  boundary : Finset Point → ModuliPoint → Prop
  properTest : ∀ s U Z, Contacts s U Z → Function.Injective (image (G.curve s)) →
    (∀ p, ¬ tangentZero (G.curve s) p) → closedImmersion (G.curve s)
  separate : ∀ S v, boundary S v → ¬ interior v
  recorded : ∀ s U Z, Contacts s U Z → ∀ S : Finset Point, 2 ≤ S.card → S.card ≤ 15 → ∀ z,
    boundary S (image (G.curve s) (.inl z)) ↔ ∃ j, records U Z (z,j) = S
  transverse : ∀ s U Z, Contacts s U Z → ∀ S : Finset Point, 2 ≤ S.card → S.card ≤ 15 → ∀ z,
    (∃! j, records U Z (z,j) = S) → ¬ tangentZero (G.curve s) (.inl z)
  smooth : ∀ s U Z, Contacts s U Z → ∀ x : Ordinary ι,
    Function.Injective (values s ι x.val) → interior (image (G.curve s) (.inr x))
  iso : ∀ s U Z, Contacts s U Z → ∀ x y : Ordinary ι,
    image (G.curve s) (.inr x) = image (G.curve s) (.inr y) →
    ∃ a b, ∀ L, a * affine s ι x.val L + b = affine s ι y.val L
  stationary : ∀ s U Z, Contacts s U Z → ∀ x : Ordinary ι,
    tangentZero (G.curve s) (.inr x) →
    ∃ a b, ∀ L, a * affine s ι x.val L + b = speed s ι x.val L

variable {G} {ι : F →+* K} (R : MapFacts G ι)

theorem in_boundary (z w : Option F) :
    R.boundary (groups z true) (R.image (G.curve forms) (.inl w)) ↔ w = z := by
  obtain ⟨hl,hu⟩ := cubic_contacts.large z true
  rw [R.recorded _ _ _ cubic_contacts _ hl hu]
  simp [positive_unique]

theorem in_interior (x : Ordinary ι) :
    R.interior (R.image (G.curve forms) (.inr x)) :=
  R.smooth _ _ _ cubic_contacts x (away ι _ x.property)

theorem points : Function.Injective (R.image (G.curve forms)) := by
  rintro (z|x) (w|y) e
  · have hz := (in_boundary R z z).mpr rfl
    rw [e,in_boundary] at hz
    rw [hz]
  · have hz := (in_boundary R z z).mpr rfl
    rw [e] at hz
    exact (R.separate _ _ hz (in_interior R y)).elim
  · have hw := (in_boundary R w w).mpr rfl
    rw [← e] at hw
    exact (R.separate _ _ hw (in_interior R x)).elim
  · obtain ⟨a,b,h⟩ := R.iso _ _ _ cubic_contacts x y e
    exact congrArg Sum.inr (Subtype.ext (affine_test ι _ _ a b h))

theorem tangents (p : Parameter ι) : ¬ R.tangentZero (G.curve forms) p := by
  rcases p with z|x
  · obtain ⟨hl,hu⟩ := cubic_contacts.large z true
    apply R.transverse _ _ _ cubic_contacts _ hl hu z
    exact ⟨.inl true,rfl,fun j e => congrArg Prod.snd ((positive_unique z (z,j)).mp e)⟩
  · intro h
    obtain ⟨a,b,e⟩ := R.stationary _ _ _ cubic_contacts x h
    exact velocity_test ι x.val x.property a b e

theorem embedding : R.closedImmersion (G.curve forms) :=
  R.properTest _ _ _ cubic_contacts (points R) (tangents R)

theorem meets_interior [Infinite K] :
    ∃ p, R.interior (R.image (G.curve forms) p) := by
  obtain ⟨x,hx⟩ := (Set.finite_range ι).exists_notMem
  let t : Ordinary ι := ⟨x,fun i hi => hx ⟨i,hi⟩⟩
  exact ⟨.inr t,in_interior R t⟩

end Embedding

section Boundary

/-- Rooting at the star gives exactly one side of every split. -/
theorem rooted_side (S : Sub) : rooted (side S) = S := by
  ext i
  simp [rooted,side]

theorem rooted_compl (I : Marked) : rooted Iᶜ = rooted I := by
  ext i
  by_cases hn : none ∈ I <;> simp [rooted,hn]

theorem canonical_side (I : Marked) :
    side (rooted I) = if none ∈ I then Iᶜ else I := by
  split <;> rename_i hn <;> ext x <;> cases x <;> simp [side,rooted,hn]

def delta (S : Sub) (I : Marked) : ℚ := if rooted I = S then 1 else 0

theorem delta_symmetric (S : Sub) : Symmetric (delta S) := by
  intro I
  simp only [delta,rooted_compl]

theorem delta_degree (S : Sub) (hs : 2 ≤ S.card) (hs' : S.card ≤ 15) :
    X.degree (G.divisor (delta S)) (G.curve forms) =
      (∑ j, if block j = S then (1 : ℚ) else 0) +
      3 * (∑ i, if pair i = S then (1 : ℚ) else 0) := by
  have hn : rooted {none} ≠ S := by
    rw [show rooted {none} = univ by ext i; simp [rooted]]
    intro he
    have hc : S.card = 16 := by rw [← he]; exact card_fin _
    omega
  have hf (i : Label) : rooted {some i} ≠ S := by
    rw [show rooted {some i} = {i} by ext j; simp [rooted]]
    intro e
    rw [← e,card_singleton] at hs
    omega
  rw [section_formula _ _ (delta_symmetric S)]
  simp [delta,rooted_side,hn,hf]

private theorem distinct_kinds (i : Fin 8) (j : Label) : pair i ≠ block j := by
  intro h
  have e := congrArg Finset.card h
  rw [pair_size,block_size] at e
  contradiction

private theorem pair_injective : Function.Injective pair := by
  intro i j e
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (pair i).card by rw [pair_size]; decide)
  have hk' : k ∈ pair j := e ▸ hk
  exact Fin.ext ((mem_filter.mp hk).2.symm.trans (mem_filter.mp hk').2)

theorem delta_block (j : Label) : X.degree (G.divisor (delta (block j))) (G.curve forms) = 1 := by
  rw [delta_degree G _ (by rw [block_size]; decide) (by rw [block_size]; decide)]
  simp [block_injective.eq_iff,distinct_kinds]

theorem delta_pair (i : Fin 8) : X.degree (G.divisor (delta (pair i))) (G.curve forms) = 3 := by
  rw [delta_degree G _ (by rw [pair_size]) (by rw [pair_size]; decide)]
  simp [pair_injective.eq_iff,fun j => (distinct_kinds i j).symm]

theorem delta_other (S : Sub) (hs : 2 ≤ S.card) (hs' : S.card ≤ 15)
    (hb : ∀ j, block j ≠ S) (hp : ∀ i, pair i ≠ S) :
    X.degree (G.divisor (delta S)) (G.curve forms) = 0 := by
  rw [delta_degree _ _ hs hs']
  simp [hb,hp]

theorem psi_finite (i : Label) :
    X.degree (G.divisor (fun I => -delta {i} I)) (G.curve forms) = 7 := by
  have hs : Symmetric (fun I => -delta {i} I) :=
    fun I => congrArg Neg.neg (delta_symmetric _ I)
  have hn : rooted {none} ≠ {i} := by
    rw [show rooted {none} = univ by ext k; simp [rooted]]
    intro e
    have he := congrArg Finset.card e
    rw [card_singleton,card_univ,Fintype.card_fin] at he
    contradiction
  have hf (j : Label) : rooted {some j} = {j} := by ext k; simp [rooted]
  have hb (j) : block j ≠ {i} := by
    intro e
    have he := congrArg Finset.card e
    rw [block_size,card_singleton] at he
    contradiction
  have hp (j) : pair j ≠ {i} := by
    intro e
    have he := congrArg Finset.card e
    rw [pair_size,card_singleton] at he
    contradiction
  rw [section_formula _ _ hs]
  simp [delta,rooted_side,hf,hn,hb,hp]

end Boundary

section Projection

/-- Retaining all eight pairs in the notation of §3.3. -/
def allPairs : Finset (Option F) := univ
theorem count_pairs : allPairs.card = 8 := by
  rw [allPairs,card_univ,Fintype.card_option,orderF]

abbrev Remaining := Sample.Marks allPairs

def original : Remaining ≃ Point where
  toFun := Sample.original
  invFun L := (⟨L.1,mem_univ _⟩,L.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem count_remaining : Fintype.card Remaining = 16 := by
  rw [Sample.marks_card,count_pairs]

theorem kept_contact (p : Sample.ContactIndex allPairs) (u : Remaining) :
    u ∈ Sample.contacts allPairs p ↔ original u ∈ records groups Blocks.pair (Sample.project p) := by
  rw [record_identity]
  exact Sample.projected_mem p u

abbrev FiniteCharts := Option F → Remaining → F[X]
noncomputable def projectedCharts (s : Forms) : FiniteCharts :=
  fun z u => chart s z (original u)
noncomputable def pairedCharts : FiniteCharts :=
  fun z u => Blocks.sectionAt z (Sample.original u)

theorem projected_cubics : projectedCharts forms = pairedCharts := by
  funext z u
  exact chart_eq z (original u)

/-- Compatibility with forgetting a section, pullback of a stable
boundary after forgetting, and functoriality of a lift under composition.
The type of lifted finite covers of the paired family is identified with
the one in §3.3. -/
structure ForgetFacts (G : IntersectionFacts X) where
  Y : Space
  forget : X.Curve → Y.Curve
  family : FiniteCharts → Y.Curve
  projection : ∀ s U Z, Contacts s U Z → forget (G.curve s) = family (projectedCharts s)
  boundary : ∀ s U Z, Contacts s U Z → ∀ S : Finset Point, 2 ≤ S.card → S.card ≤ 14 →
    ∃ δ, Y.degree δ (forget (G.curve s)) =
      ((∑ p, if records U Z p = S ∨ records U Z p = Sᶜ then 1 else 0 : ℕ) : ℚ)
  covers : X.Curve → Type 1
  covers16 : Y.Curve → Type 1
  compose : ∀ f, covers f → covers16 (forget f)
  paired : ProjectLift.Geometry allPairs
  identify : covers16 (family pairedCharts) ≃ paired.Cover

variable {G} (J : ForgetFacts G)

theorem forget_star : J.forget (G.curve forms) = J.family pairedCharts := by
  rw [J.projection _ _ _ cubic_contacts,projected_cubics]

theorem projected_nonconstant : ¬ J.Y.Constant (J.family pairedCharts) := by
  have h : (groups none true).card = 7 := by
    rw [groups,Blocks.block_card _ (Blocks.eps_sign _),orderF]
  obtain ⟨δ,he⟩ := J.boundary _ _ _ cubic_contacts (groups none true)
    (by rw [h]; decide) (by rw [h]; decide)
  rw [record_identity,forget_star] at he
  change J.Y.degree δ (J.family pairedCharts) =
    (Blocks.boundaryDegree (Blocks.block (none : Option F) (Blocks.eps true)) : ℚ) at he
  rw [Blocks.block_degree charF,Nat.cast_one] at he
  intro hc
  exact one_ne_zero (he.symm.trans (J.Y.degree_constant δ _ hc))

theorem projected_no_specialization : ¬ J.paired.specializes :=
  (ProjectLift.full charF orderF.ge J.paired).1

theorem no_lift : IsEmpty (J.covers (G.curve forms)) := by
  refine ⟨fun v => ?_⟩
  have h := J.compose _ v
  rw [forget_star] at h
  exact (ProjectLift.full charF orderF.ge J.paired).2.false (J.identify h)

end Projection

section LinearChange
open Four
local notation "χ" => quadraticChar F

/-- Precomposition by (S,T) ↦ (aS+bT,cS+dT) on the linear forms. -/
def changeForm (a b c d : F) (u : F × F) :=
  (a*u.1 + c*u.2,b*u.1 + d*u.2)

private theorem change_injective {a b c d : F} (h : a*d-b*c ≠ 0) :
    Function.Injective (changeForm a b c d) := by
  intro u v e
  obtain ⟨hx,hy⟩ := Prod.mk.inj e
  refine Prod.ext (mul_left_cancel₀ h ?_) (mul_left_cancel₀ h ?_)
  · linear_combination d * hx - c * hy
  · linear_combination a * hy - b * hx

private theorem transform {a b c d : F} (h : a*d-b*c ≠ 0) (z : Option F) :
    ∃ w : Option F, ∃ s : F, s ≠ 0 ∧ ∀ u, atPoint (changeForm a b c d u) (Blocks.pt z) =
      s * atPoint u (Blocks.pt w) := by
  let v := changeForm a c b d (Blocks.pt z)
  have hv : v ≠ (0,0) := by
    have hz : Blocks.pt z ≠ (0,0) := by cases z <;> simp [Blocks.pt]
    have hinj := change_injective (a:=a) (b:=c) (c:=b) (d:=d) (by rw [mul_comm c b]; exact h)
    simpa only [show changeForm a c b d (0,0) = (0,0) by simp [changeForm]] using hinj.ne hz
  have hd : ∃ w : Option F, ∃ s : F, s ≠ 0 ∧ v = Blocks.scale s (Blocks.pt w) := by
    by_cases hv1 : v.1 = 0
    · refine ⟨none,v.2,fun hv2 => hv (Prod.ext hv1 hv2),?_⟩
      ext <;> simp [Blocks.scale,Blocks.pt,hv1]
    · refine ⟨some (v.2/v.1),v.1,hv1,?_⟩
      ext <;> simp [Blocks.scale,Blocks.pt,mul_div_cancel₀ _ hv1]
  obtain ⟨w,s,hs,hv'⟩ := hd
  refine ⟨w,s,hs,fun u => ?_⟩
  calc
    _ = atPoint u v := by simp only [atPoint,v,changeForm]; ring
    _ = _ := by rw [hv']; simp only [atPoint,Blocks.scale]; ring

private theorem numbered_mem (j i : Label) :
    i ∈ block j ↔ Blocks.val (decode j).1 (decode i) = Blocks.eps (decode j).2 := by
  rw [← number_block,number,mem_filter,and_iff_right (mem_univ _),Blocks.signedBlock,Blocks.mem]

private theorem label_for (u : F × F) (hu : u ≠ (0,0)) :
    ∃ i : Label, ∀ z, Blocks.val z (decode i) = χ (atPoint u (Blocks.pt z)) := by
  obtain ⟨L,hL⟩ := Blocks.signed_label hu
  obtain ⟨i,rfl⟩ := decode_bijective.2 L
  exact ⟨i,hL⟩

/-- The permutation on labels for every nonsingular substitution is a
symmetry of the block system, hence of the table. The formula is
independent of the representative modulo square scalars. -/
theorem linear_substitution {a b c d : F} (h : a*d-b*c ≠ 0) :
    ∃ σ : Symmetry,
      (∀ (i : Label) (u : F × F), u ≠ (0,0) →
        (∀ z, Blocks.val z (decode i) = χ (atPoint u (Blocks.pt z))) →
        ∀ z, Blocks.val z (decode (σ.p i)) = χ (atPoint (changeForm a b c d u) (Blocks.pt z))) ∧
      ∀ I : Sub, g (I.image σ.p) = g I := by
  choose u hu he using fun i => Blocks.representative charF (decode i)
  have hne (i) : changeForm a b c d (u i) ≠ (0,0) := by
    simpa only [show changeForm a b c d (0,0) = (0,0) by simp [changeForm]]
      using (change_injective h).ne (hu i)
  choose p hp using fun i => label_for _ (hne i)
  have hi : Function.Injective p := by
    intro i j e
    obtain ⟨s,hs,hq,eq⟩ := (Blocks.square_scaling (hne i) (hne j)).mp (fun z => by
      rw [← hp,← hp,e])
    have eq' : u i = Blocks.scale s (u j) := by
      apply change_injective h
      rw [eq]
      ext <;> simp only [Blocks.scale,changeForm] <;> ring
    apply decode_bijective.1
    apply Blocks.label_ext
    intro z
    rw [he,he]
    exact (Blocks.square_scaling (hu i) (hu j)).mpr ⟨s,hs,hq,eq'⟩ z
  let P := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨hi,rfl⟩)
  have pre (j : Label) : ∃ k : Label, ∀ i, p i ∈ block j ↔ i ∈ block k := by
    obtain ⟨w,s,hs,hw⟩ := transform h (decode j).1
    obtain ⟨b,hb⟩ : ∃ b, Blocks.eps b = χ s * Blocks.eps (decode j).2 := by
      have sign : Sign (χ s) := quadraticChar_dichotomy hs
      rcases sign.mul (Blocks.eps_sign (decode j).2) with e|e
      · exact ⟨true,e.symm⟩
      · exact ⟨false,e.symm⟩
    obtain ⟨k,hk⟩ := decode_bijective.2 (w,b)
    refine ⟨k,fun i => ?_⟩
    rw [numbered_mem,numbered_mem,hp,hw,map_mul,← he,hk]
    change χ s * _ = _ ↔ Blocks.val w (decode i) = Blocks.eps b
    rw [hb]
    rcases (show Sign (χ s) from quadraticChar_dichotomy hs) with e|e <;>
      (rw [e]; simp)
    omega
  choose q hq using pre
  have hqinj : Function.Injective q := by
    intro i j e
    apply block_injective
    ext x
    obtain ⟨y,rfl⟩ := P.surjective x
    change p y ∈ block i ↔ p y ∈ block j
    rw [hq,hq,e]
  let Q := Equiv.ofBijective q ((Fintype.bijective_iff_injective_and_card q).mpr ⟨hqinj,rfl⟩)
  have perm (j) : (block j).image P = block (Q.symm j) := by
    ext x
    obtain ⟨y,rfl⟩ := P.surjective x
    simp only [mem_image,P.injective.eq_iff,exists_eq_right]
    have eq : q (Q.symm j) = j := Q.apply_symm_apply j
    change y ∈ block j ↔ p y ∈ block (Q.symm j)
    rw [hq,eq]
  let σ : Symmetry := ⟨P,Q.symm,perm⟩
  refine ⟨σ,?_,invariant σ⟩
  intro i v _ ev z
  change Blocks.val z (decode (p i)) = _
  obtain ⟨w,s,_,hw⟩ := transform h z
  rw [hp,hw,hw,map_mul,map_mul,← he,← ev]

end LinearChange

/-- Theorem 7.1. The geometric field is taken infinite (in particular
an algebraic closure works). No finite computation is a premise. -/
theorem theorem_7_1 {ι : F →+* K} [Infinite K] (R : MapFacts G ι) (J : ForgetFacts G) :
    R.closedImmersion (G.curve forms) ∧
    (∃ p, R.interior (R.image (G.curve forms) p)) ∧
    X.FNef (G.divisor weight) ∧ X.degree (G.divisor weight) (G.curve forms) = -1 ∧
    IsEmpty (J.covers (G.curve forms)) :=
  ⟨embedding R,meets_interior R,(witness G).1,(witness G).2,no_lift J⟩

theorem bound_seven (M : ℕ → ℕ → Space) (A : IntersectionFacts (M 7 17)) :
    Bound M 7 17 :=
  Numerical.bound M (by decide) (seven A) (by decide)

#print axioms seven
#print axioms linear_substitution
#print axioms theorem_7_1
#print axioms bound_seven
end FP.Seven.Geometry
