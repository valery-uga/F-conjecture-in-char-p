import Projected

/-!
# Pullback of the determinant and resultant functions in §3.3

We check descent under the two changes of coordinates, absence of
interior poles, and the codimension-one orders in a boundary frame.
The geometric input in Divisors consists of the usual normality and
pullback rule for a principal divisor, the valuation laws, degree zero
and constancy on the proper normalization. P is a finite set containing
the supports of the finitely many functions being tested.
-/
namespace FP.ProjectLift
open Finset FP.Pencil FP.Projected FP.BoundaryPencil FP.Nonlifting

variable {I P W K L : Type} [Fintype I] [DecidableEq I] [Fintype P]
  [CommRing W] [IsDomain W] [Field K] [IsAlgClosed K] [Field L] {e k : ℤ}

inductive Test (I : Type) where
  | det (i j l : I) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
  | direct (i j : I) (ij : i ≠ j)
  | inverse (i j : I) (ij : i ≠ j)

namespace Test

variable {R : Type} [CommRing R]

def num (Q : I → Quad R) : Test I → R
  | det i j l .. => triple (Q i) (Q j) (Q l) ^ 2
  | direct i j _ => res (Q i) (Q j)
  | inverse i j _ => disc (Q i) * disc (Q j)

def den (Q : I → Quad R) : Test I → R
  | det i j l .. => disc (Q i) * disc (Q j) * disc (Q l)
  | direct i j _ => disc (Q i) * disc (Q j)
  | inverse i j _ => res (Q i) (Q j)

def ratio (Q : I → Quad L) (r : Test I) := r.num Q / r.den Q

def scale (x : R) (U : Quad R) : Quad R := ⟨x*U.a,x*U.b,x*U.c⟩

theorem scale_disc (x : R) (U : Quad R) :
    disc (scale x U) = x^2 * disc U := by
  simp only [scale,disc]
  ring

theorem scale_res (x y : R) (U V : Quad R) :
    res (scale x U) (scale y V) = x^2*y^2 * res U V := by
  simp only [scale,res]
  ring

theorem scale_triple (x y z : R) (U V W : Quad R) :
    triple (scale x U) (scale y V) (scale z W) = x*y*z * triple U V W := by
  simp only [scale,triple]
  ring

theorem reparam_disc (Q : Quad R) (s t u v : R) :
    disc (reparam Q s t u v) = (s*v-t*u)^2 * disc Q := by
  simp only [reparam,disc,value]
  ring

set_option maxHeartbeats 1700000 in
theorem reparam_det (Q P M : Quad R) (s t u v : R) :
    triple (reparam Q s t u v) (reparam P s t u v) (reparam M s t u v) =
      (s*v-t*u)^3 * triple Q P M := by
  simp only [reparam,triple,value]
  ring

def change (Q : I → Quad R) (x : I → R) (s t u v : R) : I → Quad R :=
  fun i => scale (x i) (reparam (Q i) s t u v)

structure Regular (r : Test I) : Prop where
  invariant : ∀ {R : Type} [Field R] (Q : I → Quad R) (x : I → R) (s t u v : R),
    r.num (change Q x s t u v) * r.den Q = r.num Q * r.den (change Q x s t u v)
  interior : ∀ {R : Type} [Field R] (Q : I → Quad R), (∀ i, disc (Q i) ≠ 0) →
    (∀ i j, i ≠ j → res (Q i) (Q j) ≠ 0) → r.den Q ≠ 0

omit [Fintype I] [DecidableEq I] in
theorem regular (r : Test I) : r.Regular where
  invariant := by
    intro R _ Q x s t u v
    cases r <;> simp only [num,den,change,scale_disc,scale_res,scale_triple,
      reparam_disc,reparam_res,reparam_det] <;> ring
  interior := by
    intro R _ Q hd hr
    cases r with
    | det i j l _ _ _ => exact mul_ne_zero (mul_ne_zero (hd i) (hd j)) (hd l)
    | direct i j _ => exact mul_ne_zero (hd i) (hd j)
    | inverse i j h => exact hr i j h

end Test


/-- The support condition means there are no zeros or poles outside P,
so the two global laws can be used with the indicated finite sums.
The generic boundary charts are taken before reduction. The last rule
is the codimension-one criterion on the normal open set and pullback
of an effective Cartier divisor. It applies to the three expressions,
including the inverse, with arbitrary lower bounds n. -/
structure Divisors (t : Contacts P I e k) (f : ∀ j : Kind I, Frame W I j)
    (V : I → Quad L) (c : K →+* L) where
  smooth : ∀ i, disc (V i) ≠ 0
  disjoint : ∀ i l, i ≠ l → res (V i) (V l) ≠ 0
  ord : P → L → ℤ
  mul : ∀ p x y, x ≠ 0 → y ≠ 0 → ord p (x*y) = ord p x + ord p y
  units : ∀ p x, x ≠ 0 → ord p (c x) = 0
  supported : L → Prop
  finite : ∀ r : Test I, r.num V ≠ 0 → supported (r.ratio V)
  product : ∀ x y, x ≠ 0 → y ≠ 0 → supported x → supported y → supported (x*y)
  quotient : ∀ x y, x ≠ 0 → y ≠ 0 → supported x → supported y → supported (x/y)
  principal : ∀ z, z ≠ 0 → supported z → ∑ p, ord p z = 0
  proper : ∀ z, z ≠ 0 → supported z → (∀ p, ord p z = 0) → ∃ x, c x = z
  generic : ∀ r : Test I, r.num V ≠ 0 → ∀ j, r.num (f j).form ≠ 0
  normal : ∀ r : Test I, r.Regular → r.num V ≠ 0 →
    (∀ j, r.num (f j).form ≠ 0 ∧ r.den (f j).form ≠ 0) →
    ∀ n : Kind I → ℤ, (∀ j, n j ≤ (f j).ord (r.num (f j).form) -
      (f j).ord (r.den (f j).form)) →
    ∀ p, ∑ j, t.t p j * n j ≤ ord p (r.ratio V)

namespace Divisors
variable {t : Contacts P I e k} {f : ∀ j : Kind I, Frame W I j} {V : I → Quad L}
    {c : K →+* L} (D : Divisors t f V c)

omit [IsAlgClosed K] [IsDomain W] in
theorem scale (p : P) (x : K) (hx : x ≠ 0) (z : L) (hz : z ≠ 0) :
    D.ord p (c x * z) = D.ord p z := by
  rw [D.mul p _ _ ((map_ne_zero c).mpr hx) hz,D.units _ _ hx,zero_add]

omit [IsAlgClosed K] [IsDomain W] in
theorem div (p : P) (x y : L) (hx : x ≠ 0) (hy : y ≠ 0) :
    D.ord p (x/y) = D.ord p x - D.ord p y := by
  rw [eq_sub_iff_add_eq,← D.mul p _ _ (div_ne_zero hx hy) hy,div_mul_cancel₀ _ hy]

omit [Fintype I] in
private theorem disc_ne {j : Kind I} (g : Frame W I j) (i : I) : disc (g.form i) ≠ 0 := by
  rw [Frame.form,disc_roots]
  exact pow_ne_zero _ (g.within i).1

omit [Fintype I] in
private theorem res_ne {j : Kind I} (g : Frame W I j) (i l : I) (hil : i ≠ l) :
    res (g.form i) (g.form l) ≠ 0 := by
  rw [Frame.form,Frame.form,res_roots]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (g.xx _ _ hil).1 (g.xy _ _ hil).1)
    (g.yx _ _ hil).1) (g.yy _ _ hil).1

omit [IsAlgClosed K] in
theorem pair (p : P) (i l : I) (hil : i ≠ l) :
    D.ord p (res (V i) (V l) / (disc (V i)*disc (V l))) =
      ∑ j, t.t p j * (f j).pairVal i l := by
  have hm := mul_ne_zero (D.smooth i) (D.smooth l)
  have hr := D.disjoint i l hil
  apply le_antisymm
  · have lower := D.normal (.inverse i l hil) (Test.regular _) hm
      (fun j => ⟨mul_ne_zero (disc_ne (f j) i) (disc_ne (f j) l),res_ne (f j) i l hil⟩)
      (fun j => -(f j).pairVal i l) (by
        intro j
        simp only [Test.num,Test.den,Frame.pairVal]
        rw [(f j).mul _ _ (mul_ne_zero (disc_ne (f j) i) (disc_ne (f j) l))]
        omega) p
    simp only [mul_neg,sum_neg_distrib,Test.ratio,Test.num,Test.den] at lower
    rw [D.div _ _ _ hm hr] at lower
    rw [D.div _ _ _ hr hm]
    omega
  · exact D.normal (.direct i l hil) (Test.regular _) hr
      (fun j => ⟨res_ne (f j) i l hil,mul_ne_zero (disc_ne (f j) i) (disc_ne (f j) l)⟩)
      (fun j => (f j).pairVal i l) (by
        intro j
        simp only [Test.num,Test.den,Frame.pairVal]
        rw [(f j).mul _ _ (mul_ne_zero (disc_ne (f j) i) (disc_ne (f j) l))]
        omega) p


include D in
omit [IsAlgClosed K] in
theorem det_pull (i j l : I) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hn : triple (V i) (V j) (V l) ≠ 0) :
    (∀ u, triple ((f u).form i) ((f u).form j) ((f u).form l) ≠ 0) ∧
      ∃ ordB : P → ℤ, ∑ p, ordB p = 0 ∧
        ∀ p, ∑ u, t.t p u * (f u).detVal i j l ≤ ordB p := by
  let r : Test I := .det i j l ij il jl
  have hnum : r.num V ≠ 0 := pow_ne_zero 2 hn
  have hden : r.den V ≠ 0 := (Test.regular r).interior V D.smooth D.disjoint
  have hg (u) : r.num (f u).form ≠ 0 := D.generic r hnum u
  have ht (u) : triple ((f u).form i) ((f u).form j) ((f u).form l) ≠ 0 := by
    intro h
    apply hg u
    simp [r,Test.num,h]
  have hdisc (u) := mul_ne_zero (disc_ne (f u) i) (disc_ne (f u) j)
  refine ⟨ht,fun p => D.ord p (r.ratio V),D.principal _ (div_ne_zero hnum hden)
    (D.finite r hnum),?_⟩
  apply D.normal r (Test.regular r) hnum
    (fun u => ⟨hg u,mul_ne_zero (hdisc u) (disc_ne (f u) l)⟩)
  intro u
  simp only [Frame.detVal,r,Test.num,Test.den,pow_two]
  rw [(f u).mul _ _ (mul_ne_zero (ht u) (ht u)),
    (f u).mul _ _ (mul_ne_zero (hdisc u) (disc_ne (f u) l)),(f u).mul _ _ (hdisc u)]
  omega

private theorem square_constant (c : K →+* L) (r : L) (h : ∃ x, c x = r^2) :
    ∃ x, c x = r := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq x (n:=2) (by decide)
  rw [← hy,map_pow] at hx
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with e|e
  · exact ⟨y,e⟩
  · exact ⟨-y,by rw [map_neg,e,neg_neg]⟩

include D in
omit [IsAlgClosed K] in
theorem cross (i j l n : I) (ij : i ≠ j) (ln : l ≠ n) (il : i ≠ l) (jn : j ≠ n)
    (hc : ∀ u, (f u).pairVal i j + (f u).pairVal l n -
      (f u).pairVal i l - (f u).pairVal j n = 0) :
    ∃ x, c x = ((res (V i) (V j)*res (V l) (V n))/(res (V i) (V l)*res (V j) (V n))) := by
  let d (a b) := res (V a) (V b) / (disc (V a)*disc (V b))
  have nz (a b) (h : a ≠ b) : d a b ≠ 0 :=
    div_ne_zero (D.disjoint _ _ h) (mul_ne_zero (D.smooth a) (D.smooth b))
  have supp (a b) (h : a ≠ b) : D.supported (d a b) :=
    D.finite (.direct a b h) (D.disjoint a b h)
  have hm := mul_ne_zero (nz _ _ ij) (nz _ _ ln)
  have hd := mul_ne_zero (nz _ _ il) (nz _ _ jn)
  have cancel : res (V i) (V j)*res (V l) (V n)/(res (V i) (V l)*res (V j) (V n)) =
      d i j*d l n/(d i l*d j n) := by
    unfold d
    field_simp [D.smooth,D.disjoint _ _ il,D.disjoint _ _ jn]
  rw [cancel]
  apply D.proper _ (div_ne_zero hm hd)
  · exact D.quotient _ _ hm hd
      (D.product _ _ (nz _ _ ij) (nz _ _ ln) (supp _ _ ij) (supp _ _ ln))
      (D.product _ _ (nz _ _ il) (nz _ _ jn) (supp _ _ il) (supp _ _ jn))
  intro p
  rw [D.div _ _ _ hm hd,D.mul _ _ _ (nz _ _ ij) (nz _ _ ln),D.mul _ _ _ (nz _ _ il) (nz _ _ jn)]
  unfold d
  rw [D.pair p _ _ ij,D.pair p _ _ ln,D.pair p _ _ il,D.pair p _ _ jn,
    ← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  apply sum_eq_zero
  intro u _
  rw [← mul_add,← mul_add,← mul_sub,← sub_sub,hc,mul_zero]

include D in
theorem pencil (he : 0 < e) (hk : 4 ≤ k)
    (b d : I → L) (hV : ∀ i, V i = row (b i) (d i))
    (distinct : ∀ i j, i ≠ j → res (V i) (V j) ≠ 0)
    (A B C : I) (hab : A ≠ B) (hcb : C ≠ B) :
    ∃ r : I → L, Function.Injective r ∧
      (∀ i, V i = combine (V A) (V B) (1-r i) (r i)) ∧
      ∀ i, i ≠ A → i ≠ C → ∃ x, c x = framed r A B C i :=
  generic_pencil he hk t f b d V hV distinct D.det_pull
    (fun z => ∃ x, c x = z) (square_constant c) D.cross A B C hab hcb

end Divisors
#print axioms Divisors.pair
#print axioms Divisors.pencil
end FP.ProjectLift
