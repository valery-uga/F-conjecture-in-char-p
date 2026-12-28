import ProjectLiftData

/-! The nonlifting obstruction for an isolated component. -/
namespace FP.ProjectLift
open FP.Pencil FP.Projected FP.SpecialMap FP.BoundaryPencil Finset
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {T : Finset (Option F)} {e : ℤ}
local notation "q" => Fintype.card F

theorem swap_frame {I K L : Type} [Field K] [Field L] (c : K →+* L)
    (r : I → L) (hr : Function.Injective r) (i j l : I)
    (hij : i ≠ j) (hil : i ≠ l) (_hjl : j ≠ l)
    (h : ∀ m, m ≠ i → m ≠ j → ∃ x, c x = framed r i l j m) :
    ∀ m, m ≠ i → m ≠ l → ∃ x, c x = framed r i j l m := by
  intro m hmi hml
  have hj := sub_ne_zero.mpr (hr.ne hij.symm)
  have hl := sub_ne_zero.mpr (hr.ne hil.symm)
  have hm := sub_ne_zero.mpr (hr.ne hml.symm)
  by_cases he : j = m
  · subst m
    exact ⟨1,by rw [map_one,framed,eq_div_iff (mul_ne_zero hm hj)];ring⟩
  have hn := sub_ne_zero.mpr (hr.ne he)
  obtain ⟨x,hx⟩ := h m hmi (Ne.symm he)
  have eq : framed r i j l m * (c x - 1) = c x := by
    rw [hx]
    unfold framed
    field_simp
    ring
  have nz : c x - 1 ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at eq
    exact zero_ne_one (eq.trans (sub_eq_zero.mp hz))
  exact ⟨x/(x-1),by rw [map_div₀,map_sub,map_one,div_eq_iff nz,eq]⟩

theorem Component.impossible (C : Component T e) (hF : ringChar F ≠ 2) (hm : 8 ≤ T.card)
    (hs : Sample.NonliftingSigns T ∨ q/2+1 < T.card) (he : 0 < e)
    (cnt : Contacts C.P ↥T e (q/2+1 : ℕ)) (ht : cnt.t = C.t) : False := by
  have hm' : 8 ≤ Fintype.card ↥T := by rwa [Fintype.card_coe]
  have hq : 7 ≤ q := by
    have ht' : T.card ≤ Fintype.card (Option F) := card_le_univ T
    rw [Fintype.card_option] at ht'
    omega
  have hk : (4:ℤ) ≤ (q/2+1 : ℕ) := by omega
  obtain ⟨i,j,l,hij,hil,hjl⟩ := three (show 3 ≤ Fintype.card ↥T by omega)
  obtain ⟨d,hd⟩ := C.divisors cnt ht
  obtain ⟨r,inj,rep,const₀⟩ := d.pencil he hk (C.D.gen ∘ C.p.coeffB)
    (C.D.gen ∘ C.p.coeffC) (fun _ => rfl) (C.p.vres hF) i l j hil hjl
  have diff (m n : ↥T) (hmn : m ≠ n) :
      C.D.red (C.p.coeffB m) ≠ C.D.red (C.p.coeffB n) ∨
      C.D.red (C.p.coeffC m) ≠ C.D.red (C.p.coeffC n) := by
    right
    rw [(C.p.coeffs m).2,(C.p.coeffs n).2]
    exact fun h => C.p.distinct hF _ _ hmn (neg_injective h)
  obtain ⟨s,hg,hi,ha,hc,hrep⟩ := parameter_lift C.D C.p.coeffB C.p.coeffC i l hil diff r rep
  have const := swap_frame C.D.c r inj i j l hij hil hjl const₀
  rw [← hg] at const
  obtain ⟨f⟩ := framing C.D C.p.coeffB C.p.coeffC i j l hij hjl s hi ha hc hrep const
  obtain ⟨X⟩ := C.image i j l hij hil hjl f (regularMap C.p f hF hm hs hij hil hjl)
  let S := X.sections
  have pull (x : C.P) (m n : ↥T) (hmn : m ≠ n) : S.Δ x - 2*S.Z x m - 2*S.Z x n =
      ∑ u, cnt.t x u * (C.frame u).pairVal m n := by
    have H := S.order_eq x m n hmn
    obtain ⟨z,hz,hq'⟩ := C.p.pair_identity f hF m n hmn
    have nz : C.p.quotient f m n ≠ 0 := by
      intro h
      rw [h,mul_zero] at hq'
      exact div_ne_zero (C.p.vres hF m n hmn) (mul_ne_zero (d.smooth m) (d.smooth n)) hq'
    rw [H,← hd,← d.pair x m n hmn,hq',d.scale x z hz _ nz]
  have bound := hyperplane_bound cnt C.frame (by omega) _ _ f.generic S.Q S.z S.eq
    S.nz S.Δ S.Z S.H S.support S.deg pull
  obtain ⟨degree,genus,defects⟩ := X.graph.rational (by omega) (by omega) bound
  obtain ⟨param⟩ := X.param degree genus defects
  exact C.p.obstruct f hF hm' hij hil hjl param

end
end FP.ProjectLift
