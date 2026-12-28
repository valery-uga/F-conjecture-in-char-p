import ProjectLiftFrame

/-! Identifying the reduction of the framed discriminant polynomial.
The parameter after the new framing is a fractional linear transform
of the original one over the finite field. -/
namespace FP.ProjectLift
open FP.SpecialMap FP.Projected FP.BoundaryPencil FP.Pencil FP.Blocks Polynomial
noncomputable section
variable {R O K L k E I F : Type} [CommRing R] [CommRing O]
    [Field K] [Field L] [Field k] [Field E] [Field F] [Fintype F]
variable {D : Diagram R O K L k E} {a b : I → F}
local notation "q" => Fintype.card F

structure Point (D : Diagram R O K L k E) (a b : I → F) where
  base : F →+* k
  x : E
  tr : Function.Injective (eval₂RingHom D.j x)
  left : I → O
  right : I → O
  pos : ∀ i, D.red (left i) = linear (D.j (base (a i))) (D.j (base (b i))) x ^ (q/2)
  neg : ∀ i, D.red (right i) = -D.red (left i)
  ind : Independent a b

namespace Point
variable (p : Point D a b)
def σ := D.j.comp p.base
def ℓ (i : I) (x : E) := linear (p.σ (a i)) (p.σ (b i)) x
def coeffB (i) := -(p.left i + p.right i)
def coeffC (i) := p.left i * p.right i
def w (i) := p.ℓ i p.x ^ (q/2*2)
def δ (i j : I) := a i*b j - b i*a j

theorem irr : p.x ≠ p.x^q ∧ (∀ r, D.j r ≠ p.x) ∧ (∀ r, D.j r ≠ p.x^q) :=
  transcendent D.j p.x p.tr q Fintype.one_lt_card

theorem nz (i : I) (j : I) (h : i ≠ j) : p.ℓ i p.x ≠ 0 := by
  intro he
  obtain ⟨u,v⟩ := affine_independent p.σ (fun r => p.irr.2.1 (p.base r)) he
  exact p.ind i j h (by rw [u,v];ring)

theorem coeffs (i) : D.red (p.coeffB i) = 0 ∧ D.red (p.coeffC i) = -p.w i := by
  simp only [coeffB,coeffC,map_neg,map_add,p.neg,add_neg_cancel,neg_zero,map_mul,p.pos,
    w,ℓ,σ,RingHom.comp_apply,pow_mul,pow_two]
  simp

theorem translate (hF : ringChar F ≠ 2) (i) : p.w i * p.ℓ i p.x = p.ℓ i (p.x^q) := by
  have ho := FiniteField.odd_card_of_char_ne_two hF
  rw [w,← pow_succ,show q/2*2+1=q by omega,ℓ,frob]
  rfl

theorem diff (hF : ringChar F ≠ 2) (i j) :
    (p.w j - p.w i) * p.ℓ i p.x * p.ℓ j p.x =
      p.σ (δ (a:=a) (b:=b) i j) * (p.x^q-p.x) := by
  have hi := p.translate hF i
  have hj := p.translate hF j
  simp only [δ,ℓ,linear,map_sub,map_mul] at hi hj ⊢
  linear_combination (p.σ (a i)+p.σ (b i)*p.x)*hj - (p.σ (a j)+p.σ (b j)*p.x)*hi

theorem distinct (hF : ringChar F ≠ 2) (i j) (h : i ≠ j) : p.w i ≠ p.w j := by
  intro he
  have hh := p.diff hF i j
  rw [he,sub_self,zero_mul,zero_mul] at hh
  exact mul_ne_zero (map_ne_zero_iff _ p.σ.injective |>.mpr (p.ind i j h))
    (sub_ne_zero.mpr p.irr.1.symm) hh.symm

theorem frac_irr (i j) (hij : i ≠ j) (z : E) (hz : ∀ r, D.j r ≠ z)
    (s : k) (hs : s ≠ 0) (v : E) (hv : v * p.ℓ i z = D.j s * p.ℓ j z) :
    ∀ r, D.j r ≠ v := by
  rintro r rfl
  have eq : D.j (r*p.base (a i)-s*p.base (a j)) +
      D.j (r*p.base (b i)-s*p.base (b j))*z = 0 := by
    simp only [ℓ,linear,σ,RingHom.comp_apply,map_sub,map_mul] at hv ⊢
    linear_combination hv
  obtain ⟨h,h'⟩ := affine_independent D.j hz eq
  apply mul_ne_zero hs ((map_ne_zero_iff p.base p.base.injective).mpr (p.ind i j hij))
  rw [map_sub,map_mul,map_mul]
  linear_combination p.base (b i)*h - p.base (a i)*h'

end Point
end
end FP.ProjectLift
