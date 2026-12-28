import BoundaryPencil
import Specialization

/-! Projected paired-power curves. This file relates the signed labels
to the incidence data in BoundaryPencil.lean, and collects the numerical
consequences of specialization for the graph and image. -/
namespace FP.Projected
open FP.Four FP.Blocks FP.Pencil FP.SpecialMap FP.BoundaryPencil FP.Specialization
open Finset Polynomial

section Restriction

variable {F I : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

def retain (ι : I → Option F) (x : I × Bool) : Label F := (ι x.1, x.2)
def restricted (ι : I → Option F) (z : Option F) (s : ℤ) :=
  univ.filter fun x => retain ι x ∈ block z s

omit [Field F] [Fintype F] [DecidableEq I] in
theorem omission (ι : I → Option F) (hi : Function.Injective ι) :
    ∃ omitPair : Option F → Option I, ∀ z i, omitPair z = some i ↔ z = ι i := by
  classical
  have aux (z : Option F) : ∃ o : Option I, ∀ i, o = some i ↔ z = ι i := by
    by_cases h : ∃ i, z = ι i
    · obtain ⟨i,rfl⟩ := h
      exact ⟨some i, fun j => by rw [Option.some.injEq,hi.eq_iff]⟩
    · push Not at h
      exact ⟨none,fun i => by simp [h i]⟩
  exact Classical.axiomOfChoice aux

theorem restricted_fiber (ι : I → Option F) (z : Option F) (s : ℤ) (hs : Sign s) (i : I) :
    (∑ b : Bool, if (i,b) ∈ restricted ι z s then (1 : ℤ) else 0) =
      1 - (if z = ι i then 1 else 0) := by
  simp only [restricted,mem_filter,mem_univ,true_and,retain,FP.Blocks.mem]
  exact fiber_count z (ι i) hs

omit [DecidableEq I] in
theorem restricted_card (ι : I → Option F) (hi : Function.Injective ι)
    (z : Option F) (s : ℤ) (hs : Sign s) :
    (restricted ι z s).card + 1 ≥ Fintype.card I ∧ (restricted ι z s).card ≤ Fintype.card I := by
  classical
  have hh : ((restricted ι z s).card : ℤ) =
      (Fintype.card I : ℤ) - ∑ i, if z = ι i then (1 : ℤ) else 0 := by
    unfold restricted
    rw [← sum_boole, Fintype.sum_prod_type]
    simp only [retain,FP.Blocks.mem]
    simp_rw [fun i => fiber_count z (ι i) hs]
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  by_cases h : ∃ i, z = ι i
  · obtain ⟨i,rfl⟩ := h
    simp only [hi.eq_iff,Fintype.sum_ite_eq] at hh
    omega
  · push Not at h
    simp [h] at hh
    omega

omit [DecidableEq I] in
/-- The cut blocks and surviving zero pairs have stable sizes. A cut
does not become a pair split on either side, even if it omits a pair. -/
theorem stable_cut (ι : I → Option F) (hi : Function.Injective ι)
    (hm : 8 ≤ Fintype.card I) (z : Option F) (s : ℤ) (hs : Sign s) :
    7 ≤ (restricted ι z s).card ∧ 8 ≤ Fintype.card (I × Bool) - (restricted ι z s).card := by
  have hh := restricted_card ι hi z s hs
  rw [Fintype.card_prod,Fintype.card_bool]
  omega

end Restriction

section Degrees

variable {I P D : Type} [Fintype I] [Fintype P] [Fintype D] [DecidableEq I]

/-- The two cuts at z are counted separately, including when they
correspond to the same split after forgetting the remaining pairs. -/
def expected (o : D → Option I) (k : ℤ) (j : Kind I) :=
  (∑ z : D, if Sum.inl (o z) = j then (2 : ℤ) else 0) +
  ∑ i : I, if Sum.inr i = j then k-1 else 0

theorem expectation (o : D → Option I) (k : ℤ) (h : Kind I → ℤ) :
    (∑ j, expected o k j * h j) =
      (∑ z, 2 * h (Sum.inl (o z))) + ∑ i, (k-1) * h (Sum.inr i) := by
  unfold expected
  simp only [add_mul,sum_add_distrib,sum_mul]
  congr 1 <;> rw [sum_comm] <;> simp

/-- Flat constancy is used separately for each type of boundary divisor. -/
def contacts {e k : ℤ} (v : I → D) (o : D → Option I)
    (ho : ∀ z i, o z = some i ↔ z = v i)
    (hk : (Fintype.card D : ℤ) = 2*k)
    (t : P → Kind I → ℤ) (hn : ∀ p j, 0 ≤ t p j)
    (flat : ∀ j, ∑ p, t p j = e * expected o k j) :
    Contacts P I e k := by
  have change (h : Kind I → ℤ) :
      (∑ p, ∑ j, t p j * h j) =
        e * ((∑ z, 2*h (Sum.inl (o z))) + ∑ i, (k-1)*h (Sum.inr i)) := by
    rw [sum_comm,← expectation]
    simp_rw [← sum_mul,flat,mul_assoc]
    rw [mul_sum]
  refine ⟨t,hn,?_,?_,?_⟩
  · rw [change cut]
    simp [cut,hk]
    ring
  · intro i
    rw [change (fun j => missed j i)]
    classical
    simp [missed,ho]
    ring
  · intro i
    rw [change (fun j => paired j i)]
    simp [paired]

end Degrees


section Cycles
variable {T J G Y : Type} [Fintype T] [Fintype J] [Fintype G] [Fintype Y]

/-- An effective specialization supported on one component stays supported
there after passing to any one of its generic components. Positive ample
degree rules out a component specializing to the zero cycle. -/
theorem isolate (A : T → ℤ) (n : J → ℤ) (m : J → T → ℤ)
    (hn : ∀ j, 0 < n j) (hm : ∀ j t, 0 ≤ m j t)
    (hample : ∀ j, 0 < ∑ t, m j t * A t)
    (t₀ : T) (h : ∀ t, t ≠ t₀ → ∑ j, n j * m j t = 0)
    (j : J) : 0 < m j t₀ ∧ ∀ t, t ≠ t₀ → m j t = 0 := by
  have only (t : T) (ht : t ≠ t₀) : m j t = 0 := by
    have hle := single_le_sum (f := fun i => n i * m i t)
      (fun i _ => mul_nonneg (hn i).le (hm i t)) (mem_univ j)
    rw [h t ht] at hle
    exact (mul_eq_zero.mp (le_antisymm hle (mul_nonneg (hn j).le (hm j t)))).resolve_left (hn j).ne'
  refine ⟨?_,only⟩
  by_contra! hzero
  have hz (t : T) : m j t = 0 := by
    by_cases he : t = t₀
    · subst t; exact le_antisymm hzero (hm j _)
    · exact only t he
  have hpos := hample j
  simp [hz] at hpos

omit [Fintype G] in
/-- Sum a function on the irreducible components of the special image
when each component is dominated by a graph component of positive
hyperplane degree. The graph itself may have contracted components. -/
theorem sum_image (g : G) (y : Y) (φ : G → Option Y)
    (H : G → ℤ) (main : φ g = some y)
    (cover : ∀ i, ∃ j, φ j = some i ∧ 0 < H j)
    (collapsed : ∀ j, j ≠ g → H j = 0) (f : Y → ℤ) :
    ∑ i, f i = f y := by
  have only (i : Y) : i = y := by
    obtain ⟨j,hj,hH⟩ := cover i
    have he : j = g := by
      by_contra hn
      exact hH.ne' (collapsed j hn)
    rw [he,main] at hj
    exact (Option.some.inj hj).symm
  apply sum_eq_single y
  · exact fun i _ hi => False.elim (hi (only i))
  · simp

/-- Arithmetic of the flat graph and the Cartier image. The hypotheses are
the two flat degree equalities, coverage, the canonical intersection,
adjunction, and the normalization formula. The special image is initially
allowed an arbitrary number of components with arbitrary multiplicities. -/
theorem image_of_graph
    (m k e degree : ℤ) (hm : 8 ≤ m) (hk : 0 < k)
    (mult H : G → ℤ) (g : G) (hmult : ∀ j, 0 < mult j) (hH : ∀ j, 0 ≤ H j)
    (he : mult g = e) (hmain : H g = k) (total : ∑ j, mult j * H j = degree)
    (bound : degree ≤ e*k)
    (φ : G → Option Y) (y : Y) (main : φ g = some y)
    (cover : ∀ i, ∃ j, φ j = some i ∧ 0 < H j)
    (r deg KC : Y → ℤ) (inter : Y → Y → ℤ)
    (hr : ∀ i, 1 ≤ r i) (hC : deg y = k)
    (canonical : KC y = (m-6)*deg y)
    (adjunction : inter y y + KC y = -2)
    (d pa genus δ : ℤ)
    (flatDegree : d = ∑ i, r i * deg i)
    (flatGenus : 2*pa-2 = ∑ i, r i * ((∑ j, r j * inter i j) + KC i))
    (normalization : pa = genus + δ) (hg : 0 ≤ genus) (hd : 0 ≤ δ) :
    degree = e*k ∧ r y = 1 ∧ d = k ∧ pa = 0 ∧ genus = 0 ∧ δ = 0 := by
  have hh := graph_degree g mult H e k degree hmult hH he hmain total bound
  have hsum := sum_image g y φ H main cover hh.2
  rw [hsum] at flatDegree
  rw [hsum,hsum] at flatGenus
  rw [hC] at canonical
  obtain ⟨hr',hpa,hg',hd'⟩ := image_genus m k (r y) (inter y y) (KC y) pa genus δ
    hm hk (hr y) canonical adjunction (by rw [flatGenus];ring) normalization hg hd
  rw [hr',one_mul,hC] at flatDegree
  exact ⟨hh.1,hr',flatDegree,hpa,hg',hd'⟩

end Cycles

section LocalChart
variable {A K L F E : Type} [CommRing A] [Field K] [Field L] [Field F] [Field E]

/-- Three framed evaluations at (1,0), (0,1), (1,1). These are local
representatives of projective coordinates at a generic special point;
the entire generic parametrization need not have good reduction. -/
structure Chart (A K L F E : Type) [CommRing A] [Field K] [Field L] [Field F] [Field E]
    (a b c : K[X]) (k : ℕ) where
  gen : A →+* L
  faithful : Function.Injective gen
  frac : K[X] →+* L
  red : A →+* E
  constants : F →+* E
  α : L
  β : E
  unit : β ≠ 0
  u : A
  v : A
  w : A
  gu : gen u = α * frac a
  gv : gen v = α * frac b
  gw : gen w = α * frac c
  x : E
  y : E
  distinct : x ≠ y
  irrX : ∀ r, constants r ≠ x
  irrY : ∀ r, constants r ≠ y
  ru : red u = β
  rv : red v = β*x^k
  rw : red w = β*(1+x)^k
  power : (x^k)^2 = x*y
  sumPower : ((1+x)^k)^2 = (1+x)*(1+y)
  normalization : ∀ s t : K, s ≠ 0 ∨ t ≠ 0 →
    ∃ a b : A, ∃ r : L, ∃ p q : F,
      gen a = r * frac (C s) ∧ gen b = r * frac (C t) ∧
      red a = constants p ∧ red b = constants q ∧ (p ≠ 0 ∨ q ≠ 0)

theorem powers {B : Type} [Field B] [Fintype B] (ι : B →+* E)
    (h : ringChar B ≠ 2) (x : E) :
    (x^(Fintype.card B / 2 + 1))^2 = x*x^(Fintype.card B) ∧
    ((1+x)^(Fintype.card B / 2 + 1))^2 = (1+x)*(1+x^(Fintype.card B)) := by
  have odd := FiniteField.odd_card_of_char_ne_two h
  have pow (t : E) : (t^(Fintype.card B/2+1))^2 = t*t^(Fintype.card B) := by
    rw [← pow_mul,show (Fintype.card B/2+1)*2 = Fintype.card B+1 by omega,pow_succ,mul_comm]
  have h1 := frob ι 1 1 x
  simp only [linear,map_one,one_mul] at h1
  exact ⟨pow x,by rw [pow,h1]⟩

theorem transcendent (j : F →+* E) (t : E) (h : Function.Injective (eval₂RingHom j t))
    (q : ℕ) (hq : 1 < q) :
    t ≠ t^q ∧ (∀ r, j r ≠ t) ∧ (∀ r, j r ≠ t^q) := by
  have hx : ∀ n : ℕ, (eval₂RingHom j t) (X^n) = t^n := by
    intro n; rw [map_pow];simp
  have hX : (eval₂RingHom j t) X = t := by simp
  refine ⟨?_,?_,?_⟩
  · intro he
    have hh := h (show (eval₂RingHom j t) X = (eval₂RingHom j t) (X^q) by rw [hX,hx];exact he)
    have hdeg := congrArg natDegree hh
    rw [natDegree_X,natDegree_X_pow] at hdeg
    omega
  · intro r he
    have hh := h (show (eval₂RingHom j t) (C r) = (eval₂RingHom j t) X by simpa)
    have hdeg := congrArg natDegree hh
    simp at hdeg
  · intro r he
    have hh := h (show (eval₂RingHom j t) (C r) = (eval₂RingHom j t) (X^q) by simpa)
    have hdeg := congrArg natDegree hh
    rw [natDegree_C,natDegree_X_pow] at hdeg
    omega

def comparison {a b c : K[X]} {k : ℕ} (H : Chart A K L F E a b c k)
    (Q : Quad K[X]) (ha : value Q 1 0 = a^2) (hb : value Q 0 1 = b^2)
    (hc : value Q 1 1 = c^2) : Comparison A K L F E Q := by
  simp only [value,one_pow,show (0:K[X])^2=0 by simp,mul_one,mul_zero,
    add_zero,zero_add] at ha hb hc
  have h₀ := congrArg H.frac ha
  have h₁ := congrArg H.frac hb
  have h₂ := congrArg H.frac hc
  simp only [map_add,map_pow] at h₀ h₁ h₂
  refine { generic := H.gen
           faithful := H.faithful
           fraction := H.frac
           residue := H.red
           constants := H.constants
           α := H.α^2
           β := H.β^2
           nonzero := pow_ne_zero _ H.unit
           u := ⟨H.u^2,H.w^2-H.u^2-H.v^2,H.v^2⟩
           a := ?_
           b := ?_
           c := ?_
           x := H.x
           y := H.y
           distinct := H.distinct
           transcendentalX := H.irrX
           transcendentalY := H.irrY
           reduceA := ?_
           reduceB := ?_
           reduceC := ?_
           normalize := H.normalization }
  · simp only [map_pow,H.gu,mul_pow,h₀]
  · simp only [map_sub,map_pow,H.gu,H.gv,H.gw]
    linear_combination H.α^2 * (h₀ + h₁ - h₂)
  · simp only [map_pow,H.gv,mul_pow,h₁]
  · simp only [map_pow,H.ru]
  · simp only [map_sub,map_pow,H.ru,H.rv,H.rw]
    linear_combination H.β^2 * (H.sumPower-H.power)
  · simp only [map_pow,H.rv];linear_combination H.β^2 * H.power


/-- The final contradiction from a parametrized characteristic-zero image
and three primitive representatives at its special point. -/
theorem no_framed_image [CharZero K] [IsAlgClosed K] {I : Type} [Fintype I]
    (Q : Quad K[X]) (s t : I → K) (z : I → K[X]) (k : ℕ)
    (hm : 8 ≤ Fintype.card I) (hk : 0 < k)
    (hd : Independent s t)
    (hdeg : ∀ i, (z i).natDegree = k)
    (hb : ∀ x : K, ∃ i, (z i).eval x ≠ 0)
    (he : ∀ i, value Q (C (s i)) (C (t i)) = z i ^ 2)
    (i j l : I) (hi : s i = 1 ∧ t i = 0) (hj : s j = 0 ∧ t j = 1)
    (hl : s l = 1 ∧ t l = 1)
    (H : Chart A K L F E (z i) (z j) (z l) k) : False := by
  have h₀ := he i
  have h₁ := he j
  have h₂ := he l
  rw [hi.1, hi.2, map_one,map_zero] at h₀
  rw [hj.1, hj.2, map_one,map_zero] at h₁
  rw [hl.1, hl.2, map_one] at h₂
  exact obstruction (comparison H Q h₀ h₁ h₂) s t z k hm hk hd hdeg hb he

end LocalChart

section GenericPencil

variable {K R P I : Type} [Field K] [CommRing R] [IsDomain R] [Fintype P]
  [Fintype I] [DecidableEq I]

/-- Fixing three parameters A,B,C as zero, one, infinity. -/
def framed (r : I → K) (A B C x : I) :=
  ((r A-r x)*(r B-r C))/((r C-r x)*(r B-r A))

/-- Apply the two divisor tests to the generic monic quadratics.
The geometric hypotheses below are the effectivity pullback for the
triple invariant and constancy of a function with trivial divisor.
Const records the constant field in the function field. -/
theorem generic_pencil {e k : ℤ} (he : 0 < e) (hk : 4 ≤ k)
    (t : Contacts P I e k) (f : ∀ j : Kind I, Frame R I j)
    (b c : I → K) (V : I → Quad K) (hV : ∀ i, V i = row (b i) (c i))
    (distinct : ∀ i j, i ≠ j → res (V i) (V j) ≠ 0)
    (pull : ∀ i j l : I, i ≠ j → i ≠ l → j ≠ l → triple (V i) (V j) (V l) ≠ 0 →
      (∀ u, triple ((f u).form i) ((f u).form j) ((f u).form l) ≠ 0) ∧
      ∃ ordB : P → ℤ, ∑ p, ordB p = 0 ∧
        ∀ p, ∑ u, t.t p u * (f u).detVal i j l ≤ ordB p)
    (Const : K → Prop) (sqrt : ∀ r, Const (r^2) → Const r)
    (regular : ∀ i j l n : I, i ≠ j → l ≠ n → i ≠ l → j ≠ n →
      (∀ u, (f u).pairVal i j + (f u).pairVal l n - (f u).pairVal i l - (f u).pairVal j n = 0) →
      Const ((res (V i) (V j)*res (V l) (V n))/(res (V i) (V l)*res (V j) (V n))))
    (A B C : I) (hab : A ≠ B) (hcb : C ≠ B) :
    ∃ r : I → K, Function.Injective r ∧
      (∀ i, V i = combine (V A) (V B) (1-r i) (r i)) ∧
      ∀ i, i ≠ A → i ≠ C → Const (framed r A B C i) := by
  have coll := pencil_forced t f he hk V pull
  obtain ⟨r,inj,hr⟩ := parameterize b c (by simpa only [hV] using distinct)
    (by simpa only [hV] using coll) A B hab
  have rep : ∀ i, V i = combine (V A) (V B) (1-r i) (r i) := by
    simp only [hV];exact hr
  refine ⟨r,inj,rep,?_⟩
  intro i hi hi'
  have det (x y : I) : (1-r x)*r y-r x*(1-r y) = r y-r x := by ring
  have hd : Independent (fun x => 1-r x) r := by
    intro x y hxy
    rw [det]
    exact sub_ne_zero.mpr (inj.ne hxy.symm)
  have hh := constant_cross_ratio f i A C B hi hcb hi' hab (V A) (V B)
    (fun x => 1-r x) r hd (distinct A B hab) Const sqrt (by
      intro h
      simp only [← rep]
      exact regular i A C B hi hcb hi' hab h)
  simp only [det] at hh
  exact hh

end GenericPencil

section LocalConstants

variable {R A K L E : Type} [CommRing R] [CommRing A] [Field K] [Field L] [Field E]

/-- Intersection of a dominating local ring A with the fraction field K
of a valuation ring R. The common overfield is L. -/
theorem valuation_intersection (v : R →+* K) (u : R →+* A) (i : A →+* L) (j : K →+* L)
    (hi : Function.Injective i) (commutes : ∀ a, i (u a) = j (v a))
    (dom : ∀ r, IsUnit (u r) → IsUnit r)
    (valuation : ∀ x : K, x ≠ 0 → (∃ r, v r = x) ∨ ∃ r, v r = x⁻¹)
    (a : A) (x : K) (h : i a = j x) :
    ∃ r : R, v r = x ∧ u r = a := by
  have reduce (r : R) (hr : v r = x) : u r = a := by
    apply hi
    rw [commutes,hr,h]
  by_cases hx : x = 0
  · exact ⟨0,map_zero v |>.trans hx.symm,reduce _ ((map_zero v).trans hx.symm)⟩
  rcases valuation x hx with ⟨r,hr⟩|⟨s,hs⟩
  · exact ⟨r,hr,reduce r hr⟩
  have one : u s * a = 1 := by
    apply hi
    rw [map_mul,commutes,h,← map_mul,hs,inv_mul_cancel₀ hx,map_one,map_one]
  obtain ⟨w,hw⟩ := dom s ⟨⟨u s,a,one,(mul_comm _ _).trans one⟩,rfl⟩
  have hval : v ↑(w⁻¹) = x := by
    have h1 : v ↑(w⁻¹) * v s = 1 := by rw [← map_mul,← hw,show (↑(w⁻¹) : R)*↑w = 1 from w.inv_val,map_one]
    rw [hs] at h1
    calc
      _ = v ↑(w⁻¹) * x⁻¹ * x := by rw [mul_assoc,inv_mul_cancel₀ hx,mul_one]
      _ = x := by rw [h1,one_mul]
  exact ⟨_,hval,reduce _ hval⟩

variable {I : Type}

/-- Framing a pencil uses only units in denominators, away from the
chosen point at infinity. Hence each cross ratio extends with the
prescribed residue. -/
theorem extend_framed (gen : A →+* L) (red : A →+* E)
    (unit : ∀ a, red a ≠ 0 → IsUnit a) (r : I → A) (a b c x : I)
    (hcx : red (r c) ≠ red (r x)) (hba : red (r b) ≠ red (r a)) :
    ∃ y : A, gen y = framed (gen ∘ r) a b c x ∧ red y = framed (red ∘ r) a b c x := by
  let N := (r a-r x)*(r b-r c)
  let D := (r c-r x)*(r b-r a)
  have hu : IsUnit D := by
    apply unit
    unfold D;rw [map_mul,map_sub,map_sub]
    exact mul_ne_zero (sub_ne_zero.mpr hcx) (sub_ne_zero.mpr hba)
  obtain ⟨y,hy⟩ := (hu.dvd : D ∣ N)
  have g : gen D ≠ 0 := (hu.map gen).ne_zero
  have s : red D ≠ 0 := (hu.map red).ne_zero
  refine ⟨y,?_,?_⟩
  · have hh : gen y = gen N / gen D := by
      rw [eq_div_iff g,hy,← map_mul,mul_comm]
    simpa only [framed,Function.comp_apply,N,D,map_mul,map_sub] using hh
  · have hh : red y = red N / red D := by
      rw [eq_div_iff s,hy,← map_mul,mul_comm]
    simpa only [framed,Function.comp_apply,N,D,map_mul,map_sub] using hh

end LocalConstants
end FP.Projected
