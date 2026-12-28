import ProjectLiftLocal

namespace FP.ProjectLift
open FP.SpecialMap FP.Projected FP.BoundaryPencil FP.Pencil
noncomputable section
variable {R O K L k E I : Type} [CommRing R] [CommRing O]
    [Field K] [Field L] [Field k] [Field E]
variable (D : Diagram R O K L k E)

def scale {H : Type} [CommRing H] (z : H) (v : Quad H) : Quad H :=
  ⟨z*v.a,z*v.b,z*v.c⟩

structure Framing (D : Diagram R O K L k E) (b d : I → O) (a o c : I) where
  s : I → R
  t : I → R
  generic : Independent (D.v ∘ s) (D.v ∘ t)
  special : Independent (D.w ∘ s) (D.w ∘ t)
  r : I → O
  rep : ∀ i, row (b i) (d i) = combine (row (b a) (d a)) (row (b c) (d c)) (1-r i) (r i)
  ν : O
  hν : IsUnit ν
  norm : (1-r o)*ν = r o
  mult : I → O
  unit : ∀ i, IsUnit (mult i)
  left : ∀ i, mult i*(1-r i) = D.u (s i)
  right : ∀ i, mult i*r i = ν*D.u (t i)
  one : s o = 1
  inf : mult c = ν
  finite : ∀ i, i ≠ c → s i = 1

theorem framing (b d : I → O) (a o c : I) (hao : a ≠ o) (hoc : o ≠ c)
    (r : I → O) (hr : Function.Injective (D.red ∘ r)) (ha : r a = 0) (hc : r c = 1)
    (hp : ∀ i, row (b i) (d i) = combine (row (b a) (d a)) (row (b c) (d c)) (1-r i) (r i))
    (constant : ∀ i, i ≠ a → i ≠ c → ∃ t, D.c t = framed (D.gen ∘ r) a o c i) :
    Nonempty (Framing D b d a o c) := by
  classical
  obtain ⟨t,ht⟩ := frame_lift D r a o c hao hr constant
  have unit (i : I) (hi : i ≠ c) : IsUnit (1-r i) :=
    D.localUnit _ (by rw [map_sub,← hc]; exact sub_ne_zero.mpr (hr.ne hi.symm))
  have uro : IsUnit (r o) :=
    D.localUnit _ (by rw [← D.red.map_zero,← ha]; exact hr.ne hao.symm)
  have inv (i : I) : ∃ z : O, i ≠ c → (1-r i)*z = 1 := by
    by_cases hi : i = c
    · exact ⟨0,fun h => False.elim (h hi)⟩
    obtain ⟨z,hz⟩ := ((unit i hi).dvd : 1-r i ∣ 1)
    exact ⟨z,fun _ => hz.symm⟩
  choose z hz using inv
  let ν := r o * z o
  have norm : (1-r o)*ν = r o := by unfold ν; rw [mul_left_comm,hz o hoc,mul_one]
  have hν : IsUnit ν := uro.mul (isUnit_of_mul_isUnit_right (by rw [hz o hoc];exact isUnit_one :
    IsUnit ((1-r o)*z o)))
  let s (i : I) : R := if i = c then 0 else 1
  let u (i : I) : R := if i = c then 1 else t i
  let w (i : I) := if i = c then ν else z i
  have hw (i) : IsUnit (w i) := by
    by_cases hi : i = c
    · simpa [w,hi] using hν
    rw [show w i = z i by simp [w,hi]]
    exact isUnit_of_mul_isUnit_right (by rw [hz i hi]; exact isUnit_one : IsUnit ((1-r i)*z i))
  have left (i) : w i*(1-r i) = D.u (s i) := by
    by_cases hi : i = c
    · simp [s,hi,hc]
    · simp only [s,w,if_neg hi,map_one]; rw [mul_comm,hz i hi]
  have right (i) : w i*r i = ν*D.u (u i) := by
    by_cases hi : i = c
    · simp [w,u,hi,hc]
    simp only [w,u,if_neg hi]
    apply D.faithful
    rw [map_mul,map_mul,D.commutes,(ht i hi).1]
    simp only [framed,Function.comp_apply,ha,hc,map_zero,map_one,zero_sub,sub_zero]
    have hu := (uro.map D.gen).ne_zero
    have hni := ((unit i hi).map D.gen).ne_zero
    rw [map_sub,map_one] at hni
    have hi' := congrArg D.gen (hz i hi)
    have ho' := congrArg D.gen norm
    simp only [map_mul,map_sub,map_one] at hi' ho'
    rw [← mul_div_assoc,eq_div_iff (mul_ne_zero hni hu)]
    linear_combination D.gen (r i)*D.gen (r o)*hi' - D.gen (r i)*ho'
  have ind {H : Type} [Field H] (g : O →+* H) (inj : Function.Injective (g ∘ r)) :
      Independent (g ∘ D.u ∘ s) (g ∘ D.u ∘ u) := by
    intro i j hij h
    have ht' := congrArg (fun x => g ν*x) h
    simp only [Function.comp_apply,mul_zero] at ht'
    apply mul_ne_zero (mul_ne_zero ((hw i).map g).ne_zero ((hw j).map g).ne_zero)
      (sub_ne_zero.mpr (inj.ne hij.symm))
    have l (i) := congrArg g (left i)
    have b' (i) := congrArg g (right i)
    simp only [Function.comp_apply]
    simp only [map_mul,map_sub,map_one] at l b'
    rw [← l i, ← l j] at ht'
    linear_combination ht' + g (w i)*(1-g (r i))*b' j - g (w j)*(1-g (r j))*b' i
  have ig : Function.Injective (D.gen ∘ r) :=
    D.faithful.comp (fun _ _ h => hr (congrArg D.red h))
  refine ⟨⟨s,u,?_,?_,r,hp,ν,hν,norm,w,hw,left,right,by simp [s,hoc],by simp [w],
    fun i hi => by simp [s,hi]⟩⟩
  · intro i j hij h
    apply ind D.gen ig i j hij
    simpa only [Function.comp_apply,D.commutes,map_zero,map_sub,map_mul] using congrArg D.c h
  · intro i j hij h
    apply ind D.red hr i j hij
    simpa only [Function.comp_apply,D.reduces,map_zero,map_sub,map_mul] using congrArg D.j h

theorem Framing.pencil {D : Diagram R O K L k E} {b d : I → O} {a o c : I}
    (f : Framing D b d a o c) (i : I) :
    combine (row (b a) (d a)) (scale f.ν (row (b c) (d c))) (D.u (f.s i)) (D.u (f.t i)) =
      scale (f.mult i) (row (b i) (d i)) := by
  rw [f.rep i,← f.left]
  have h := f.right i
  simp only [scale,combine,row]
  congr 1
  · linear_combination -h
  · linear_combination -(b c)*h
  · linear_combination -(d c)*h

end
end FP.ProjectLift
