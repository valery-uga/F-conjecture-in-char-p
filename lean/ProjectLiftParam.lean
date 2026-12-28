import ProjectLiftRatio
import ProjectLiftGraph

/-! Reconstructing the quadratic on the parametrized generic image.
Only the homogeneous coordinates of the image are parametrized. The
quadratic identity and its comparison at the special point are proved. -/
namespace FP.ProjectLift
open FP.SpecialMap FP.Projected FP.BoundaryPencil FP.Pencil FP.Specialization Polynomial
noncomputable section
variable {R O K L k E I F : Type} [CommRing R] [CommRing O]
    [Field K] [Field L] [Field k] [Field E] [Field F] [Fintype F]
variable {D : Diagram R O K L k E} {a b : I → F}
local notation "q" => Fintype.card F

theorem interpolate (s t : I → K) (hd : Independent s t) (z : I → K[X]) (i j l : I)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∃ Q : Quad K[X], value Q (C (s i)) (C (t i)) = (z i)^2 ∧
      value Q (C (s j)) (C (t j)) = (z j)^2 ∧ value Q (C (s l)) (C (t l)) = (z l)^2 := by
  let d (m n) := s m*t n-t m*s n
  let g (m n r) := z m ^ 2 * C ((d m n * d m r)⁻¹)
  let h (m n r) : Quad K[X] := ⟨g m n r*C (t n)*C (t r),
      -(g m n r*(C (t n)*C (s r)+C (t r)*C (s n))),g m n r*C (s n)*C (s r)⟩
  let x := h i j l
  let y := h j i l
  let w := h l i j
  let Q : Quad K[X] := ⟨x.a+y.a+w.a,x.b+y.b+w.b,x.c+y.c+w.c⟩
  have hv (m n r u) : value (h m n r) (C (s u)) (C (t u)) =
      g m n r*C (d u n*d u r) := by
    simp only [h,value,d,map_mul,map_sub]
    ring
  have hq (u) : value Q (C (s u)) (C (t u)) = g i j l*C (d u j*d u l) +
      g j i l*C (d u i*d u l) + g l i j*C (d u i*d u j) := by
    rw [← hv,← hv,← hv]
    simp only [Q,x,y,w,value]
    ring
  have dg (m n r) (hmn : m ≠ n) (hmr : m ≠ r) :
      g m n r*C (d m n*d m r) = z m ^ 2 := by
    unfold g
    rw [mul_assoc,← map_mul,inv_mul_cancel₀ (mul_ne_zero (hd m n hmn) (hd m r hmr)),map_one,mul_one]
  have h0 (m) : d m m = 0 := by unfold d; ring
  refine ⟨Q,?_,?_,?_⟩
  · rw [hq,dg _ _ _ hij hil]; simp [h0]
  · rw [hq,dg _ _ _ hij.symm hjl]; simp [h0]
  · rw [hq,dg _ _ _ hil.symm hjl.symm]; simp [h0]

variable [Fintype I]
theorem compare_poly (s t : I → R) (hd : Independent (D.v ∘ s) (D.v ∘ t))
    (U : Quad O) (z : I → O) (n : ℕ) (h : Param K L D.c (D.gen ∘ z) n)
    (hv : ∀ m, value U (D.u (s m)) (D.u (t m)) = z m ^ 2)
    (hm : 3 ≤ Fintype.card I) :
    ∃ Q : Quad K[X], D.gen U.a = h.α^2 * h.frac Q.a ∧ D.gen U.b = h.α^2 * h.frac Q.b ∧
      D.gen U.c = h.α^2 * h.frac Q.c ∧
      ∀ m, value Q (C (D.v (s m))) (C (D.v (t m))) = h.z m ^ 2 := by
  obtain ⟨i,j,l,hij,hil,hjl⟩ := three hm
  obtain ⟨Q,hi,hj,hl⟩ := interpolate _ _ hd h.z _ _ _ hij hil hjl
  let V : Quad L := ⟨D.gen U.a-h.α^2*h.frac Q.a,D.gen U.b-h.α^2*h.frac Q.b,
    D.gen U.c-h.α^2*h.frac Q.c⟩
  let b (m) := D.c (D.v (s m))
  let d (m) := D.c (D.v (t m))
  have hd' : Independent b d := by
    intro m n hmn
    unfold b d
    rw [← map_mul D.c,← map_mul D.c,← map_sub D.c]
    exact (map_ne_zero D.c).mpr (hd m n hmn)
  have eq (m) : value V (b m) (d m) = 0 ↔ value Q (C (D.v (s m))) (C (D.v (t m))) = h.z m ^ 2 := by
    have hx := congrArg D.gen (hv m)
    have hz : D.gen (z m) = h.α * h.frac (h.z m) := h.rep m
    simp only [value,map_add,map_mul,map_pow,D.commutes,hz] at hx
    conv_rhs => rw [← h.inj.eq_iff,← mul_right_inj' (pow_ne_zero 2 h.nz)]
    simp only [value,b,d,V,map_add,map_mul,map_pow,h.extend]
    constructor <;> intro h'
    · linear_combination hx-h'
    · linear_combination hx-h'
  obtain ⟨ha,hb,hc⟩ := interpolation V _ _ _ _ _ _ (hd' i j hij) (hd' i l hil) (hd' j l hjl)
    ((eq i).mpr hi) ((eq j).mpr hj) ((eq l).mpr hl)
  refine ⟨Q,sub_eq_zero.mp ha,sub_eq_zero.mp hb,sub_eq_zero.mp hc,fun m => (eq m).mp ?_⟩
  rw [value,ha,hb,hc];ring

theorem Point.obstruct [CharZero K] [IsAlgClosed K] (p : Point D a b)
    {i j l : I} (f : Framing D p.coeffB p.coeffC i j l)
    (hF : ringChar F ≠ 2) (hm : 8 ≤ Fintype.card I)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (h : Param K L D.c (D.gen ∘ p.Z f) (q/2+1)) : False := by
  obtain ⟨Q,ha,hb,hc,eq⟩ := compare_poly f.s f.t f.generic (p.Q f) (p.Z f) _ h (p.localEq f) (by omega)
  obtain ⟨β,x,y,hβ,hxy,hx,hy,ra,rb,rc⟩ := p.reduced f hF hij hil hjl
  have norm := normalize_from_dvr D.v D.w D.u D.valuation D.gen D.red D.j h.frac
    (fun r => by rw [h.extend,D.commutes]) D.reduces
  let H : Comparison O K L k E Q := ⟨D.gen,D.faithful,h.frac,D.red,D.j,h.α^2,β,hβ,p.Q f,
    ha,hb,hc,x,y,hxy,hx,hy,ra,rb,rc,norm⟩
  exact obstruction H _ _ h.z _ hm (by omega) f.generic h.deg h.free eq

end
end FP.ProjectLift
