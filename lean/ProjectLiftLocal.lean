import ProjectLiftSigns

/-! Local comparison of the ordered quadratics in a monic chart.
All ring maps in the specialization diagram are explicit. -/
namespace FP.ProjectLift
open Finset Polynomial FP.SpecialMap FP.Blocks FP.Projected FP.BoundaryPencil FP.Pencil
noncomputable section

structure Diagram (R O K L k E : Type) [CommRing R] [CommRing O]
    [Field K] [Field L] [Field k] [Field E] where
  v : R →+* K
  w : R →+* k
  u : R →+* O
  gen : O →+* L
  red : O →+* E
  c : K →+* L
  j : k →+* E
  faithful : Function.Injective gen
  commutes : ∀ r, gen (u r) = c (v r)
  reduces : ∀ r, red (u r) = j (w r)
  dominates : ∀ r, IsUnit (u r) → IsUnit r
  localUnit : ∀ a, red a ≠ 0 → IsUnit a
  valuation : ∀ s : K, s ≠ 0 → (∃ x, v x = s) ∨ ∃ x, v x = s⁻¹

variable {R O K L k E I : Type} [CommRing R] [CommRing O]
    [Field K] [Field L] [Field k] [Field E]
variable (D : Diagram R O K L k E)

def extend {H : Type} [CommRing H] (h : O →+* H) (U : Quad O) : Quad H :=
  ⟨h U.a,h U.b,h U.c⟩

theorem parameter_lift (b d : I → O) (a c : I) (hac : a ≠ c)
    (diff : ∀ i j, i ≠ j → D.red (b i) ≠ D.red (b j) ∨ D.red (d i) ≠ D.red (d j))
    (r : I → L)
    (rep : ∀ i, row (D.gen (b i)) (D.gen (d i)) =
      combine (row (D.gen (b a)) (D.gen (d a))) (row (D.gen (b c)) (D.gen (d c))) (1-r i) (r i)) :
    ∃ s : I → O, D.gen ∘ s = r ∧ Function.Injective (D.red ∘ s) ∧ s a = 0 ∧ s c = 1 ∧
      ∀ i, row (b i) (d i) = combine (row (b a) (d a)) (row (b c) (d c)) (1-s i) (s i) := by
  have eqs (i : I) : D.gen (b i) = (1-r i)*D.gen (b a)+r i*D.gen (b c) ∧
      D.gen (d i) = (1-r i)*D.gen (d a)+r i*D.gen (d c) :=
    ⟨congrArg Quad.b (rep i),congrArg Quad.c (rep i)⟩
  have unique (i : I) (x : O) (h : row (b i) (d i) =
      combine (row (b a) (d a)) (row (b c) (d c)) (1-x) x) : D.gen x = r i := by
    have nz (f : I → O) (hf : D.red (f c) ≠ D.red (f a)) :
        D.gen (f c)-D.gen (f a) ≠ 0 :=
      sub_ne_zero.mpr (fun he => hf (congrArg D.red (D.faithful he)))
    have elim (f : I → O) (hf : D.red (f c) ≠ D.red (f a))
        (he : f i = (1-x)*f a + x*f c)
        (hg : D.gen (f i) = (1-r i)*D.gen (f a)+r i*D.gen (f c)) : D.gen x = r i := by
      apply mul_left_cancel₀ (nz f hf)
      rw [he,map_add,map_mul,map_sub,map_one,map_mul] at hg
      linear_combination hg
    rcases diff c a hac.symm with hb|hd
    · exact elim b hb (congrArg Quad.b h) (eqs i).1
    · exact elim d hd (congrArg Quad.c h) (eqs i).2
  have col (i : I) : triple (row (b a) (d a)) (row (b c) (d c)) (row (b i) (d i)) = 0 := by
    apply D.faithful
    rw [coeff_triple]
    simp only [map_mul,map_sub,map_zero]
    rw [(eqs i).1,(eqs i).2]
    ring
  choose s hs using fun i => local_extension D.red D.localUnit _ _ _ _ _ _
    (diff c a hac.symm) (col i)
  have hg (i) := unique i _ (hs i)
  refine ⟨s,funext hg,?_,?_,?_,hs⟩
  · intro i j h
    by_contra hne
    have hr (f : I → O) (hi : f i = (1-s i)*f a+s i*f c)
        (hj : f j = (1-s j)*f a+s j*f c) : D.red (f i) = D.red (f j) := by
      rw [hi,hj]
      simp only [map_mul,map_add,map_sub,show D.red (s i) = D.red (s j) from h]
    exact (diff i j hne).elim
      (fun h' => h' (hr b (congrArg Quad.b (hs i)) (congrArg Quad.b (hs j))))
      (fun h' => h' (hr d (congrArg Quad.c (hs i)) (congrArg Quad.c (hs j))))
  · apply D.faithful
    exact (hg a).trans (unique a 0 (by simp [row,combine])).symm
  · apply D.faithful
    exact (hg c).trans (unique c 1 (by simp [row,combine])).symm

theorem frame_lift (s : I → O) (a b c : I) (hab : a ≠ b)
    (hinj : Function.Injective (D.red ∘ s))
    (constant : ∀ i, i ≠ a → i ≠ c → ∃ t, D.c t = framed (D.gen ∘ s) a b c i) :
    ∃ t : I → R, ∀ i, i ≠ c →
      D.c (D.v (t i)) = framed (D.gen ∘ s) a b c i ∧
      D.j (D.w (t i)) = framed (D.red ∘ s) a b c i := by
  classical
  refine Classical.axiomOfChoice (r:=fun i z => i ≠ c → D.c (D.v z) = framed (D.gen ∘ s) a b c i ∧ D.j (D.w z) = framed (D.red ∘ s) a b c i) ?_
  intro i
  by_cases hi : i = c
  · exact ⟨0,fun h => False.elim (h hi)⟩
  obtain ⟨y,hy,hyr⟩ := extend_framed D.gen D.red D.localUnit s a b c i
    (hinj.ne (Ne.symm hi)) (hinj.ne hab.symm)
  obtain ⟨x,hx⟩ : ∃ t, D.c t = framed (D.gen ∘ s) a b c i := by
    by_cases h : i = a
    · exact ⟨0,by simp [h,framed]⟩
    · exact constant i h hi
  obtain ⟨r,hr,hr'⟩ := valuation_intersection D.v D.u D.gen D.c D.faithful D.commutes
    D.dominates D.valuation y x (hy.trans hx.symm)
  exact ⟨r,fun _ => ⟨by rw [hr,hx],by rw [← D.reduces,hr',hyr]⟩⟩

end
end FP.ProjectLift
