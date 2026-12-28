import ProjectLiftSpecial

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

def U (i : I) := row (p.coeffB i) (p.coeffC i)
def W := scale f.ν (p.U l)
def Q := form (p.U i) (p.W f)
def Z (m : I) := f.mult m * (p.left m - p.right m)

theorem barycentric (m : I) : D.red (f.r m) * (p.w l - p.w i) = p.w m - p.w i := by
  have h := congrArg D.red (congrArg Quad.c (f.rep m))
  simp only [row,combine,map_add,map_mul,map_sub,map_one,fun m => (p.coeffs m).2] at h
  linear_combination h

theorem factor (hF : ringChar F ≠ 2) (m n : I)
    (_hm : i ≠ m) (hn : n ≠ l) (z : E) (hz : z*(p.w l - p.w n) = p.w m - p.w i) :
    z*p.ℓ i p.x*p.ℓ m p.x = D.j (p.base (δ (a:=a) (b:=b) i m / δ (a:=a) (b:=b) n l)) *
      p.ℓ n p.x*p.ℓ l p.x := by
  have nz : p.σ (δ (a:=a) (b:=b) n l) ≠ 0 := (map_ne_zero_iff _ p.σ.injective).mpr (p.ind n l hn)
  have h₁ := p.diff hF n l
  have h₂ := p.diff hF i m
  rw [show D.j (p.base _) = p.σ (δ (a:=a) (b:=b) i m / δ (a:=a) (b:=b) n l) from rfl,map_div₀]
  apply mul_right_cancel₀ (sub_ne_zero.mpr p.irr.1.symm)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div]
  rw [eq_div_iff nz]
  linear_combination -(z*p.ℓ i p.x*p.ℓ m p.x)*h₁ + p.ℓ n p.x*p.ℓ l p.x*h₂ +
    (p.ℓ i p.x*p.ℓ m p.x*p.ℓ n p.x*p.ℓ l p.x)*hz

theorem transform (hF : ringChar F ≠ 2) (hij : i ≠ j) (_hil : i ≠ l) (hjl : j ≠ l) :
    ∃ s : k, s ≠ 0 ∧ D.red f.ν * p.ℓ i p.x = D.j s * p.ℓ l p.x := by
  have h₁ := p.barycentric f j
  have h₂ := congrArg D.red f.norm
  rw [map_mul,map_sub,map_one] at h₂
  have h₃ : D.red f.ν*(p.w l - p.w j) = p.w j - p.w i := by
    linear_combination (p.w l - p.w i)*h₂ + (D.red f.ν+1)*h₁
  have h₄ := p.factor hF j j hij hjl _ h₃
  refine ⟨_,(map_ne_zero_iff _ p.base.injective).mpr (div_ne_zero (p.ind i j hij) (p.ind j l hjl)),?_⟩
  apply mul_right_cancel₀ (p.nz j l hjl)
  unfold δ at h₄
  linear_combination h₄

theorem special_image (hF : ringChar F ≠ 2) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∀ m, ∃ h : k, h ≠ 0 ∧ D.red (p.Z f m) * p.ℓ i p.x =
      2*D.j h*coords q (p.σ ∘ a) (p.σ ∘ b) p.x m := by
  intro m
  obtain ⟨s,hs,hsm⟩ : ∃ s : k, s ≠ 0 ∧ D.red (f.mult m)*p.ℓ i p.x = D.j s*p.ℓ m p.x := by
    by_cases he : m = l
    · rw [he,f.inf]
      exact p.transform f hF hij hil hjl
    have h₁ := p.barycentric f m
    have h₂ := congrArg D.red (f.left m)
    rw [f.finite m he,map_one,map_one,map_mul,map_sub,map_one] at h₂
    have h₃ : D.red (f.mult m)*(p.w l - p.w m) = p.w l - p.w i := by
      linear_combination (p.w l-p.w i)*h₂ + D.red (f.mult m)*h₁
    have h₄ := p.factor hF l m hil he _ h₃
    refine ⟨_,(map_ne_zero_iff _ p.base.injective).mpr (div_ne_zero (p.ind i l hil) (p.ind m l he)),?_⟩
    exact mul_right_cancel₀ (p.nz l i hil.symm) h₄
  refine ⟨s,hs,?_⟩
  have hL : D.red (p.left m) = p.ℓ m p.x ^ (q/2) := p.pos m
  rw [Z,map_mul,map_sub,p.neg,hL,show coords q (p.σ ∘ a) (p.σ ∘ b) p.x m = p.ℓ m p.x ^ (q/2+1) from rfl,pow_succ]
  linear_combination 2*p.ℓ m p.x ^ (q/2)*hsm

theorem reduced (hF : ringChar F ≠ 2) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∃ β x y : E, β ≠ 0 ∧ x ≠ y ∧ (∀ r, D.j r ≠ x) ∧ (∀ r, D.j r ≠ y) ∧
      D.red (p.Q f).a = β ∧ D.red (p.Q f).b = β*(x+y) ∧ D.red (p.Q f).c = β*(x*y) := by
  have hn := (f.hν.map D.red).ne_zero
  have hi : p.w i ≠ 0 := pow_ne_zero _ (p.nz i l hil)
  have h2 : (2:E) ≠ 0 := by
    intro he
    exact Ring.two_ne_zero hF (p.σ.injective (by rw [map_ofNat,map_zero,he]))
  have h4 : (4:E) ≠ 0 := by rw [show (4:E) = 2*2 by ring];exact mul_ne_zero h2 h2
  obtain ⟨s,hs,hx⟩ := p.transform f hF hij hil hjl
  let y := D.red f.ν * p.w l / p.w i
  have hy : y*p.w i = D.red f.ν*p.w l := div_mul_cancel₀ _ hi
  have hy' : y*p.ℓ i (p.x^q) = D.j s*p.ℓ l (p.x^q) := by
    rw [← p.translate hF,← p.translate hF]
    linear_combination p.ℓ i p.x*hy+p.w l*hx
  refine ⟨4*p.w i,D.red f.ν,y,mul_ne_zero h4 hi,?_,
    p.frac_irr i l hil _ p.irr.2.1 s hs _ hx,p.frac_irr i l hil _ p.irr.2.2 s hs _ hy',?_,?_,?_⟩
  · intro he
    rw [← he] at hy
    exact p.distinct hF i l hil (mul_left_cancel₀ hn hy)
  all_goals simp only [Q,U,W,scale,row,form,disc,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,
    (p.coeffs i).1,(p.coeffs i).2,(p.coeffs l).1,(p.coeffs l).2]
  · ring
  · linear_combination -4*hy
  · linear_combination -4*D.red f.ν*hy

end Point
end
end FP.ProjectLift
