import ProjectLiftReduction

namespace FP.ProjectLift
open FP.SpecialMap FP.Projected FP.BoundaryPencil FP.Pencil FP.Specialization Polynomial
noncomputable section
variable {R O K L k E I F : Type} [CommRing R] [CommRing O]
    [Field K] [Field L] [Field k] [Field E] [Field F] [Fintype F]
variable {D : Diagram R O K L k E} {a b : I → F}
local notation "q" => Fintype.card F

namespace Point
variable (p : Point D a b) {i j l : I}
variable (f : Framing D p.coeffB p.coeffC i j l)

def V (m) := row (D.gen (p.coeffB m)) (D.gen (p.coeffC m))

theorem vdisc (hF : ringChar F ≠ 2) (m n : I) (hmn : m ≠ n) : disc (p.V m) ≠ 0 := by
  have h2 : (2:E) ≠ 0 := by
    intro he
    exact Ring.two_ne_zero hF (p.σ.injective (by rw [map_ofNat,map_zero,he]))
  have h : D.red (p.left m - p.right m) ≠ 0 := by
    rw [map_sub,p.neg,sub_neg_eq_add,← two_mul]
    exact mul_ne_zero h2 (by rw [p.pos];exact pow_ne_zero _ (p.nz m n hmn))
  have hn : D.gen (p.left m) - D.gen (p.right m) ≠ 0 := by
    rw [← map_sub]
    exact fun hz => h (by rw [D.faithful (hz.trans (map_zero D.gen).symm), map_zero])
  simp only [V,coeffB,coeffC,map_neg,map_add,map_mul]
  exact (disc_roots _ _).trans_ne (pow_ne_zero 2 hn)

theorem vres (hF : ringChar F ≠ 2) (m n : I) (hmn : m ≠ n) : res (p.V m) (p.V n) ≠ 0 := by
  intro he
  have ho : res (p.U m) (p.U n) = 0 := by
    apply D.faithful
    simpa only [V,U,row,res,map_mul,map_sub,map_one,map_pow,map_zero] using he
  have hh := congrArg D.red ho
  simp only [U,row,res,map_mul,map_sub,map_one,map_pow,map_zero,(p.coeffs m).1,(p.coeffs m).2,
    (p.coeffs n).1,(p.coeffs n).2] at hh
  apply pow_ne_zero 2 (sub_ne_zero.mpr (p.distinct hF m n hmn))
  linear_combination hh

theorem localEq (m) : value (p.Q f) (D.u (f.s m)) (D.u (f.t m)) = p.Z f m ^ 2 := by
  rw [Q,← pencil_disc,U,W,U,f.pencil]
  have h : disc (scale (f.mult m) (p.U m)) = f.mult m ^ 2 * disc (p.U m) := by
    simp only [disc,scale]; ring
  change disc (scale _ (p.U m)) = _
  rw [h,Z,mul_pow]
  exact congrArg (_ * ·) (disc_roots (p.left m) (p.right m))

def quotient (m n : I) := D.gen (disc (p.Q f)) / ((D.gen (p.Z f m))^2 * (D.gen (p.Z f n))^2)

theorem pair_identity [CharZero K] (hF : ringChar F ≠ 2) (m n : I) (hmn : m ≠ n) :
    ∃ t : K, t ≠ 0 ∧ res (p.V m) (p.V n) / (disc (p.V m) * disc (p.V n)) =
      D.c t * p.quotient f m n := by
  let t := D.v (f.s m)*D.v (f.t n) - D.v (f.t m)*D.v (f.s n)
  have ht : t ≠ 0 := f.generic m n hmn
  have r : res (scale (f.mult m) (p.U m)) (scale (f.mult n) (p.U n)) =
      (f.mult m)^2*(f.mult n)^2 * res (p.U m) (p.U n) := by
    simp only [res,scale];ring
  have h := pencil_resultant (p.U i) (p.W f) (D.u (f.s m)) (D.u (f.t m))
    (D.u (f.s n)) (D.u (f.t n))
  rw [show combine (p.U i) (p.W f) (D.u (f.s m)) (D.u (f.t m)) = scale _ (p.U m) from f.pencil m,
      show combine (p.U i) (p.W f) (D.u (f.s n)) (D.u (f.t n)) = scale _ (p.U n) from f.pencil n,r] at h
  have hr : (D.gen (f.mult m))^2*(D.gen (f.mult n))^2 * res (p.V m) (p.V n) =
      D.c t ^ 2 * D.gen (res (p.U i) (p.W f)) := by
    have hh := congrArg D.gen h
    simp only [map_mul,map_pow,map_sub,D.commutes] at hh
    simp only [V,U,res,row,t,map_sub,map_mul,map_one,map_pow] at hh ⊢
    exact hh
  have hz (x : I) : D.gen (p.Z f x) ^ 2 = D.gen (f.mult x) ^ 2 * disc (p.V x) := by
    simp only [Z,V,coeffB,coeffC,map_mul,map_sub,map_add,map_neg,mul_pow]
    exact congrArg (_ * ·) (disc_roots (D.gen (p.left x)) (D.gen (p.right x))).symm
  refine ⟨t^2/16,div_ne_zero (pow_ne_zero 2 ht) (by norm_num),?_⟩
  have h16 : (16:L) ≠ 0 := by
    rw [← map_ofNat D.c]
    exact (map_ne_zero_iff _ D.c.injective).mpr (by norm_num)
  have hd := p.vdisc hF m n hmn
  have he := p.vdisc hF n m hmn.symm
  have hm := ((f.unit m).map D.gen).ne_zero
  have hn := ((f.unit n).map D.gen).ne_zero
  rw [quotient,hz,hz,Q,discriminant,map_mul,map_div₀,map_pow,map_ofNat,map_ofNat]
  field_simp
  linear_combination hr

end Point
end
end FP.ProjectLift
