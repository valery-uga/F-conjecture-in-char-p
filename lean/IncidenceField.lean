import Uniform

namespace FP.Uniform.Incidence
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
theorem field_char {p n : ℕ} (hp : Nat.Prime p) (hc : Fintype.card F = p^n) : CharP F p := by
  obtain ⟨k,hr,he⟩ := FiniteField.card F (ringChar F)
  have hd : ringChar F ∣ p^n := by
    rw [← hc,he]
    exact dvd_pow_self (ringChar F) k.property.ne'
  have hz := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd)
  rw [← hz]
  infer_instance

def signOf {p : ℕ} [NeZero p] (x : ZMod p) : ℤ :=
  if x = 0 then 0 else if x = 1 then 1 else -1

theorem character {p : ℕ} [NeZero p] [CharP F p] (hF : ringChar F ≠ 2)
    (x : F) (y : ZMod p)
    (h : x ^ (Fintype.card F / 2) = ZMod.castHom (dvd_refl p) F y) :
    quadraticChar F x = signOf y := by
  let f := ZMod.castHom (dvd_refl p) F
  have hf : Function.Injective f := ZMod.castHom_injective F
  change _ = f y at h
  by_cases hx : x = 0
  · subst x
    have hy : y = 0 := by
      apply hf
      rw [map_zero,← h]
      exact zero_pow (Nat.div_pos Fintype.one_lt_card (by decide)).ne'
    simp [signOf,hy]
  have hy : y ≠ 0 := fun he => pow_ne_zero _ hx (by rw [h,he,map_zero])
  have h₁ : f y = 1 ↔ y = 1 := by rw [← map_one f,hf.eq_iff]
  simp only [quadraticChar_eq_pow_of_char_ne_two hF hx,h,h₁,signOf,if_neg hy]

def residue (p a : ℕ) : ℤ := if a%p = 0 then 0 else if a%p = 1 then 1 else -1

def t17 (i j : Fin 17) : ℤ := residue 17 ((i.val+17-j.val)^8)
def t25 (i j : Fin 25) : ℤ :=
  let x := i.val%5+5-j.val%5
  let y := i.val/5+5-j.val/5
  residue 5 ((x^2+3*y^2)^2)

theorem t17_eq (i j : Fin 17) :
    t17 i j = signOf (((i.val : ZMod 17) - (j.val : ZMod 17))^8) := by
  have h (x : ℕ) : residue 17 x = signOf (x : ZMod 17) := by
    simp only [residue,signOf,← (ZMod.val_injective 17).eq_iff,ZMod.val_natCast,ZMod.val_zero,
      show (1 : ZMod 17).val = 1 by decide]
  rw [t17,h,Nat.cast_pow,Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_self,add_zero]

theorem t25_eq (i j : Fin 25) :
    t25 i j = signOf (((((i.val % 5 : ℕ) : ZMod 5) - ((j.val % 5 : ℕ) : ZMod 5))^2 -
      2*(((i.val / 5 : ℕ) : ZMod 5) - ((j.val / 5 : ℕ) : ZMod 5))^2)^2) := by
  have h (x : ℕ) : residue 5 x = signOf (x : ZMod 5) := by
    simp only [residue,signOf,← (ZMod.val_injective 5).eq_iff,ZMod.val_natCast,ZMod.val_zero,
      show (1 : ZMod 5).val = 1 by decide]
  unfold t25
  dsimp only
  rw [h,Nat.cast_pow,Nat.cast_add,Nat.cast_pow,Nat.cast_sub (by omega),Nat.cast_add,
    ZMod.natCast_self,add_zero,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (by omega),
    Nat.cast_add,ZMod.natCast_self,add_zero,show ((3 : ℕ) : ZMod 5) = -2 by decide]
  congr 1
  ring

def Coord (F : Type) [Field F] [Fintype F] [DecidableEq F] {q : ℕ} [NeZero q]
    (t : Fin q → Fin q → ℤ) : Prop :=
  ∃ e : Fin q ≃ F, e 0 = 0 ∧ ∀ i j, quadraticChar F (e i - e j) = t i j

theorem coord17 (hF : ringChar F ≠ 2) (ho : Fintype.card F = 17) : Coord F t17 := by
  have : CharP F 17 := field_char (n := 1) (by decide) (by simpa using ho)
  let f := ZMod.castHom (dvd_refl 17) F
  let g : Fin 17 → F := fun i => f (i.val : ZMod 17)
  have h : ∀ i j, quadraticChar F (g i - g j) = t17 i j := by
    intro i j
    rw [t17_eq]
    apply character hF
    rw [ho,map_pow,map_sub]
  have hg : Function.Injective g := by
    intro i j he
    have hv := h i j
    rw [he,sub_self,MulChar.map_zero] at hv
    exact (by decide +kernel : ∀ i j, 0 = t17 i j → i = j) i j hv
  let eq := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hg,by rw [Fintype.card_fin,ho]⟩)
  exact ⟨eq,show g 0 = 0 by simp [g],h⟩

theorem coord25 (hF : ringChar F ≠ 2) (ho : Fintype.card F = 25) : Coord F t25 := by
  have : CharP F 5 := field_char (n := 2) (by decide) ho
  let f := ZMod.castHom (dvd_refl 5) F
  have htwo : quadraticChar F 2 = 1 := by
    have h := character (p := 5) hF 2 (2^12) (by rw [ho,map_pow,map_ofNat])
    exact h.trans (by decide +kernel)
  have hn : (2 : F) ≠ 0 := by intro h; rw [h,MulChar.map_zero] at htwo; contradiction
  obtain ⟨u,hu⟩ := (quadraticChar_one_iff_isSquare hn).mp htwo
  have h₂ : u^2 = 2 := by rw [pow_two,← hu]
  have h₅ : u^5 = -u := by
    have hh : (4 : F) = -1 := by
      have hz : (5 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 5
      linear_combination hz
    calc u^5 = (u^2)^2 * u := by ring
         _ = -u := by rw [h₂,show (2:F)^2 = 4 by ring,hh];ring
  have hp (x : ZMod 5) : (f x)^5 = f x := by
    rw [← map_pow]
    congr 1
    exact (by decide +kernel : ∀ x : ZMod 5, x^5 = x) x
  have norm (x y : ZMod 5) : (f x + f y * u)^12 = f ((x^2-2*y^2)^2) := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have h₆ : (f x + f y * u)^5 = f x - f y * u := by
      rw [add_pow_char,mul_pow,hp,hp,h₅]
      ring
    rw [map_pow,map_sub,map_pow,map_mul,map_ofNat,map_pow]
    calc (f x + f y * u)^12 = ((f x + f y * u)^5 * (f x + f y*u))^2 := by ring
         _ = _ := by rw [h₆]; congr 1; linear_combination -(f y)^2 * h₂
  let g := fun i : Fin 25 => f (i.val % 5 : ℕ) + f (i.val / 5 : ℕ) * u
  have h : ∀ i j, quadraticChar F (g i - g j) = t25 i j := by
    intro i j
    rw [t25_eq]
    apply character hF
    rw [ho]
    change (g i - g j)^12 = f _
    rw [← norm,map_sub,map_sub]
    unfold g
    ring
  have hg : Function.Injective g := by
    intro i j he
    have hv := h i j
    rw [he,sub_self,MulChar.map_zero] at hv
    exact (by decide +kernel : ∀ i j, 0 = t25 i j → i = j) i j hv
  let eq := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hg,by rw [Fintype.card_fin,ho]⟩)
  exact ⟨eq,show g 0 = 0 by simp [g],h⟩

end FP.Uniform.Incidence
