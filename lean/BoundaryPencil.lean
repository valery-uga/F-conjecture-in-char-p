import SpecialMap
import Nonlifting
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
§3.3. A codimension-one calculation in an affine frame. Boundary
components having the same incidence with the pairs can be grouped:
a cut omits zero or one pair, or the divisor separates just one pair.
The order hypotheses describe the ordinary local smoothing parameter.
-/
namespace FP.BoundaryPencil
open FP.Pencil Finset

variable {I R : Type} [DecidableEq I] [CommRing R] [IsDomain R]

abbrev Kind (I : Type) := (Option I) ⊕ I
def cut : Kind I → ℤ
  | .inl _ => 1
  | .inr _ => 0
def missed (j : Kind I) (i : I) : ℤ := if j = .inl (some i) then 1 else 0
def paired (j : Kind I) (i : I) : ℤ := if j = .inr i then 1 else 0

def shared (j : Kind I) (a b : I) : ℤ := cut j - missed j a - missed j b

def tripleBound (j : Kind I) (a b c : I) :=
  2*(cut j - missed j a - missed j b - missed j c - paired j a - paired j b - paired j c)

def pairOrder (j : Kind I) (a b : I) :=
  cut j - missed j a - missed j b - 2*paired j a - 2*paired j b

theorem cross_cancellation (j : Kind I) (a b c d : I) :
    pairOrder j a b + pairOrder j c d - pairOrder j a c - pairOrder j b d = 0 := by
  unfold pairOrder
  ring

def monic (x y : R) : Quad R := ⟨1,-(x+y),x*y⟩

def triple (x y z : Quad R) :=
  x.a*(y.b*z.c-y.c*z.b) - x.b*(y.a*z.c-y.c*z.a) + x.c*(y.a*z.b-y.b*z.a)

omit [IsDomain R] in
theorem disc_roots (x y : R) : disc (monic x y) = (x-y)^2 := by
  simp only [monic,disc]; ring

omit [IsDomain R] in
theorem res_roots (x y u v : R) :
    res (monic x y) (monic u v) = (x-u)*(x-v)*(y-u)*(y-v) := by
  simp only [monic,res];ring

omit [IsDomain R] in
theorem triple_roots (x y u v w z : R) :
    triple (monic x y) (monic u v) (monic w z) =
      (x+y-u-v)*(x-w)*(x-z) - (x+y-w-z)*(x-u)*(x-v) := by
  simp only [monic,triple];ring

/-- All coordinates are regular in this frame. An order of zero at the
zero element is never used, since the multiplicativity and lower bound
are only required on nonzero products and nonzero differences. -/
structure Frame (R I : Type) [CommRing R] [DecidableEq I] (j : Kind I) where
  x : I → R
  y : I → R
  ord : R → ℤ
  pos : ∀ z, 0 ≤ ord z
  mul : ∀ a b : R, a*b ≠ 0 → ord (a*b) = ord a + ord b
  sub : ∀ a b : R, a-b ≠ 0 → min (ord a) (ord b) ≤ ord (a-b)
  within : ∀ i, x i - y i ≠ 0 ∧ ord (x i - y i) = paired j i
  xx : ∀ i k, i ≠ k → x i - x k ≠ 0 ∧ ord (x i - x k) = shared j i k
  xy : ∀ i k, i ≠ k → x i - y k ≠ 0 ∧ ord (x i - y k) = 0
  yx : ∀ i k, i ≠ k → y i - x k ≠ 0 ∧ ord (y i - x k) = 0
  yy : ∀ i k, i ≠ k → y i - y k ≠ 0 ∧ ord (y i - y k) = 0

namespace Frame
variable {j : Kind I} (f : Frame R I j)

def form (a : I) := monic (f.x a) (f.y a)

theorem discr (a : I) : f.ord (disc (f.form a)) = 2 * paired j a := by
  rw [form,disc_roots,pow_two,f.mul _ _ (mul_ne_zero (f.within a).1 (f.within a).1),
    (f.within a).2]
  ring

def pairVal (a b : I) := f.ord (res (f.form a) (f.form b)) -
  f.ord (disc (f.form a)) - f.ord (disc (f.form b))

theorem resultant (a b : I) (hab : a ≠ b) : f.pairVal a b = pairOrder j a b := by
  obtain ⟨hx,ox⟩ := f.xx a b hab
  obtain ⟨hy,oy⟩ := f.xy a b hab
  obtain ⟨hz,oz⟩ := f.yx a b hab
  obtain ⟨hw,ow⟩ := f.yy a b hab
  rw [pairVal, discr, discr, form, form, res_roots,
      f.mul _ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hz) hw),
      f.mul _ _ (mul_ne_zero (mul_ne_zero hx hy) hz),f.mul _ _ (mul_ne_zero hx hy),
      ox,oy,oz,ow,pairOrder,shared]
  ring

def detVal (a b c : I) := 2*f.ord (triple (f.form a) (f.form b) (f.form c)) -
  f.ord (disc (f.form a)) - f.ord (disc (f.form b)) - f.ord (disc (f.form c))

theorem product_lower (r s t : R) (h : r*s*t ≠ 0) : f.ord s ≤ f.ord (r*s*t) := by
  obtain ⟨hh,ht⟩ := mul_ne_zero_iff.mp h
  rw [f.mul _ _ h,f.mul _ _ hh]
  have := f.pos r
  have := f.pos t
  linarith [f.pos r,f.pos t]

theorem difference_lower (r s : R) (n : ℤ)
    (h : r-s ≠ 0) (a : r ≠ 0 → n ≤ f.ord r) (b : s ≠ 0 → n ≤ f.ord s) :
    n ≤ f.ord (r-s) := by
  by_cases hr : r = 0
  · have hs : s ≠ 0 := by intro hs; exact h (by rw [hr,hs,sub_zero])
    have h' : (-1)*s ≠ 0 := mul_ne_zero (neg_ne_zero.mpr one_ne_zero) hs
    rw [hr, zero_sub,← neg_one_mul,f.mul _ _ h']
    exact (b hs).trans (le_add_of_nonneg_left (f.pos _))
  by_cases hs : s = 0
  · rw [hs,sub_zero]; exact a hr
  exact (le_min (a hr) (b hs)).trans (f.sub _ _ h)

theorem triple_lower (a b c : I) (hab : a ≠ b) (hac : a ≠ c)
    (hn : triple (f.form a) (f.form b) (f.form c) ≠ 0) :
    tripleBound j a b c ≤ f.detVal a b c := by
  let n := cut j - missed j a - missed j b - missed j c
  have hd : n ≤ f.ord (triple (f.form a) (f.form b) (f.form c)) := by
    simp only [form,triple_roots] at hn ⊢
    apply f.difference_lower _ _ _ hn
    · intro h
      refine le_trans ?_ (f.product_lower _ _ _ h)
      rw [(f.xx a c hac).2,shared]
      have hm : 0 ≤ missed j b := by unfold missed; split <;> decide
      unfold n; omega
    · intro h
      refine le_trans ?_ (f.product_lower _ _ _ h)
      rw [(f.xx a b hab).2,shared]
      have hm : 0 ≤ missed j c := by unfold missed; split <;> decide
      unfold n; omega
  rw [detVal,discr,discr,discr]
  unfold n at hd
  unfold tripleBound
  omega

end Frame

section Global
variable {P K : Type} [Fintype I] [Fintype P] [Field K]

/-- All points in the supports of the relevant divisors can be taken
in P. The weights are intersections with the indicated boundary type. -/
structure Contacts (P I : Type) [Fintype I] [Fintype P] [DecidableEq I] (e k : ℤ) where
  t : P → Kind I → ℤ
  eff : ∀ p j, 0 ≤ t p j
  D : ∑ p, ∑ j : Kind I, t p j * cut j = 4*e*k
  M : ∀ i, ∑ p, ∑ j : Kind I, t p j * missed j i = 2*e
  zeroPair : ∀ i, ∑ p, ∑ j : Kind I, t p j * paired j i = e*(k-1)

variable {e k : ℤ} (c : Contacts P I e k)
variable (f : ∀ j : Kind I, Frame R I j)

theorem triple_degree (a b d : I) :
    ∑ p, ∑ j, c.t p j * tripleBound j a b d =
      2*(4*e*k - 3*(2*e) - 3*(e*(k-1))) := by
  have two (x y : ℤ) : x*(2*y) = 2*(x*y) := by ring
  simp only [tripleBound, two, mul_sub, sum_sub_distrib,← mul_sum,c.D,c.M,c.zeroPair]
  ring

/-- Apply the degree-zero property of a principal divisor after the
codimension-one inequality is pulled back to the normalization. -/
theorem pencil_forced (he : 0 < e) (hk : 4 ≤ k)
    (V : I → Quad K)
    (pullback : ∀ a b d : I, a ≠ b → a ≠ d → b ≠ d → triple (V a) (V b) (V d) ≠ 0 →
      (∀ j, triple ((f j).form a) ((f j).form b) ((f j).form d) ≠ 0) ∧
      ∃ ordB : P → ℤ, ∑ p, ordB p = 0 ∧
        ∀ p, ∑ j, c.t p j * (f j).detVal a b d ≤ ordB p)
    (a b d : I) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    triple (V a) (V b) (V d) = 0 := by
  by_contra hne
  obtain ⟨hn,ordB,hdeg,hord⟩ := pullback a b d hab had hbd hne
  have h : ∑ p, ∑ j, c.t p j * tripleBound j a b d ≤ ∑ p, ordB p := by
    apply sum_le_sum
    intro p _
    apply le_trans _ (hord p)
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      ((f j).triple_lower a b d hab had (hn j)) (c.eff p j)
  rw [triple_degree,hdeg] at h
  exact (contact_degree e k he hk).not_ge h

omit [Fintype I] in
theorem constant_cross_ratio
    (a b d g : I) (hab : a ≠ b) (hdg : d ≠ g) (had : a ≠ d) (hbg : b ≠ g)
    (U V : Quad K) (s t : I → K)
    (hd : FP.SpecialMap.Independent s t) (hn : res U V ≠ 0)
    (Const : K → Prop) (sqrt : ∀ r, Const (r^2) → Const r)
    (regular : (∀ j, (f j).pairVal a b + (f j).pairVal d g -
        (f j).pairVal a d - (f j).pairVal b g = 0) →
      Const ((res (combine U V (s a) (t a)) (combine U V (s b) (t b)) *
             res (combine U V (s d) (t d)) (combine U V (s g) (t g))) /
            (res (combine U V (s a) (t a)) (combine U V (s d) (t d)) *
             res (combine U V (s b) (t b)) (combine U V (s g) (t g))))) :
    Const (((s a*t b-t a*s b)*(s d*t g-t d*s g)) /
      ((s a*t d-t a*s d)*(s b*t g-t b*s g))) := by
  have h := regular (by
    intro j
    rw [(f j).resultant _ _ hab, (f j).resultant _ _ hdg,
      (f j).resultant _ _ had, (f j).resultant _ _ hbg]
    exact cross_cancellation _ _ _ _ _)
  apply sqrt
  simp only [pencil_resultant] at h
  rw [div_pow,mul_pow,mul_pow]
  have h1 := hd _ _ had
  have h2 := hd _ _ hbg
  convert! h using 1
  field_simp

/-- A nonzero coordinate avoids the corresponding hyperplane divisor.
The pencil identities and normality give the exact pair pullback.
The choice of two avoiding indices may depend on the point. -/
theorem hyperplane_bound
    (hm : 4 ≤ Fintype.card I) (s t : I → K) (hd : FP.SpecialMap.Independent s t)
    (Q : P → Quad K) (z : P → I → K)
    (he : ∀ p i, value (Q p) (s i) (t i) = z p i ^ 2)
    (hn : ∀ p, ∃ i, z p i ≠ 0)
    (Δ : P → ℤ) (Z : P → I → ℤ) (H : ℤ)
    (support : ∀ p i, z p i ≠ 0 → Z p i = 0)
    (deg : ∑ p, Δ p = 4*H)
    (pullback : ∀ p i l, i ≠ l → Δ p - 2*Z p i - 2*Z p l =
      ∑ j, c.t p j * (f j).pairVal i l) :
    H ≤ e*k := by
  have h : ∑ p, Δ p ≤ ∑ p, ∑ j, c.t p j * cut j := by
    apply sum_le_sum
    intro p _
    obtain ⟨i,l,hil,hi,hl⟩ := FP.SpecialMap.two_nonzero hd _ _ (he p) (hn p) hm
    have hp := pullback p i l hil
    rw [support p i hi, support p l hl, mul_zero,sub_zero,sub_zero] at hp
    rw [hp]
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (c.eff p j)
    rw [(f j).resultant _ _ hil,pairOrder]
    unfold paired missed
    split_ifs <;> omega
  rw [deg,c.D] at h
  linarith

end Global

section LocalPencil
variable {K : Type} [Field K]

/-- The monic chart avoids the finitely many marked points at infinity. -/
def row (b c : R) : Quad R := ⟨1,b,c⟩

omit [IsDomain R] in
theorem coeff_triple (b c d e s t : R) :
    triple (row b c) (row d e) (row s t) = (d-b)*(t-c)-(e-c)*(s-b) := by
  simp only [triple,row]
  ring

omit [IsDomain R] in
theorem line_unit (b c d e s t : R) (hu : IsUnit (d-b) ∨ IsUnit (e-c))
    (h : triple (row b c) (row d e) (row s t) = 0) :
    ∃ r, row s t = combine (row b c) (row d e) (1-r) r := by
  rw [coeff_triple] at h
  suffices ∃ r, s-b = (d-b)*r ∧ t-c = (e-c)*r by
    obtain ⟨r,hr,hr'⟩ := this
    refine ⟨r,?_⟩
    simp only [row,combine]
    congr 1
    · ring
    · linear_combination hr
    · linear_combination hr'
  rcases hu with hu|hu
  · obtain ⟨r,hr⟩ := (hu.dvd : d-b ∣ s-b)
    refine ⟨r,hr,hu.mul_left_cancel ?_⟩
    linear_combination h + (e-c) * hr
  · obtain ⟨r,hr⟩ := (hu.dvd : e-c ∣ t-c)
    refine ⟨r,hu.mul_left_cancel ?_,hr⟩
    linear_combination -h + (d-b) * hr

omit [IsDomain R] in
/-- In a local ring, distinct monic reductions give a unit minor. Thus
the parameter extends over the local ring, without a choice of lifts. -/
theorem local_extension (ρ : R →+* K) (local_unit : ∀ a, ρ a ≠ 0 → IsUnit a)
    (b c d e s t : R) (hne : ρ d ≠ ρ b ∨ ρ e ≠ ρ c)
    (h : triple (row b c) (row d e) (row s t) = 0) :
    ∃ r, row s t = combine (row b c) (row d e) (1-r) r := by
  apply line_unit _ _ _ _ _ _ _ h
  rcases hne with hne|hne
  · exact Or.inl (local_unit _ (by rw [map_sub];exact sub_ne_zero.mpr hne))
  · exact Or.inr (local_unit _ (by rw [map_sub];exact sub_ne_zero.mpr hne))

omit [DecidableEq I] in
theorem parameterize (b c : I → K)
    (distinct : ∀ i j, i ≠ j → res (row (b i) (c i)) (row (b j) (c j)) ≠ 0)
    (collinear : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      triple (row (b i) (c i)) (row (b j) (c j)) (row (b k) (c k)) = 0)
    (i j : I) (hij : i ≠ j) :
    ∃ r : I → K, Function.Injective r ∧ ∀ k, row (b k) (c k) =
      combine (row (b i) (c i)) (row (b j) (c j)) (1-r k) (r k) := by
  have hu : IsUnit (b j-b i) ∨ IsUnit (c j-c i) := by
    by_cases h : b j = b i
    · right
      have hc : c j ≠ c i := by
        intro he
        apply distinct i j hij
        rw [h,he]
        unfold res; ring
      exact (sub_ne_zero.mpr hc).isUnit
    · exact Or.inl (sub_ne_zero.mpr h).isUnit
  have hc (k : I) :
      triple (row (b i) (c i)) (row (b j) (c j)) (row (b k) (c k)) = 0 := by
    by_cases h : i = k
    · rw [← h,coeff_triple];ring
    by_cases h' : j = k
    · rw [← h',coeff_triple];ring
    exact collinear i j k hij h h'
  choose r hr using fun k => line_unit _ _ _ _ _ _ hu (hc k)
  refine ⟨r,?_,hr⟩
  intro x y he
  by_contra hne
  apply distinct x y hne
  rw [hr x,hr y,he]
  unfold res; ring

end LocalPencil
end FP.BoundaryPencil
