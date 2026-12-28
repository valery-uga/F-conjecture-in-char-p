import Blocks
import Pencil
import Immersion
import Mathlib.Algebra.CharP.Algebra

/-! Intrinsic ordered discriminants, special map and the smoothness
calculation in §3.3. -/
namespace FP.SpecialMap
open FP.Pencil FP.Four Polynomial Finset

section Ordered
variable {K : Type} [Field K]

structure Ordered (K : Type) where
  u : K
  l : K × K
  r : K × K

def Ordered.quad (f : Ordered K) : Quad K :=
  ⟨f.u*f.l.1*f.r.1, f.u*(f.l.1*f.r.2+f.l.2*f.r.1), f.u*f.l.2*f.r.2⟩

def Ordered.z (f : Ordered K) := f.u * det f.l f.r

theorem disc_square (f : Ordered K) : disc f.quad = f.z^2 := by
  exact square _ _ _ _ _

def change (u v t : K × K) := (atPoint u t, atPoint v t)

theorem change_det (u v p r : K × K) :
    det (change u v p) (change u v r) = det u v * det p r := by
  simp only [change,atPoint,det]
  ring

/-- Change the mark coordinates, scale the pencil by h and independently
rescale the two ordered factors. The last two scalars disappear. -/
theorem intrinsic (f : Ordered K) (u v : K × K) (h a b c : K) (hc : c*a*b = h*f.u) :
    Ordered.z ⟨c,FP.Blocks.scale a (change u v f.l),FP.Blocks.scale b (change u v f.r)⟩ =
      h * det u v * f.z := by
  simp only [Ordered.z,FP.Blocks.scale,det,change,atPoint] at *
  linear_combination (u.1*v.2-u.2*v.1)*(f.l.1*f.r.2-f.l.2*f.r.1)*hc

def roots (L : K) (d : ℕ) : Ordered K := ⟨L,(1,-L^d),(1,L^d)⟩

theorem special_z (L : K) (d : ℕ) : (roots L d).z = 2*L^(d+1) := by
  simp only [Ordered.z,roots,det,pow_succ]
  ring

theorem special_quad (L : K) (d : ℕ) :
    (roots L d).quad = ⟨L,0,-L^(2*d+1)⟩ := by
  simp only [roots,Ordered.quad,pow_succ,mul_comm 2 d,pow_mul]
  congr 1 <;> ring

end Ordered

variable {F K I : Type} [Field F] [Fintype F] [Field K]
local notation "q" => Fintype.card F

section Affine

def linear (a b x : K) := a+b*x

def coords (n : ℕ) (a b : I → K) (x : K) (i : I) := linear (a i) (b i) x ^ (n/2+1)

def Separate (n : ℕ) (a b : I → K) : Prop :=
  ∀ x : K, (x^n)^n = x → x^n ≠ x →
  (∃ i, linear (a i) (b i) x ^ ((n^2-1)/2) = 1) ∧
  (∃ i, linear (a i) (b i) x ^ ((n^2-1)/2) = -1)

def Independent (a b : I → K) : Prop :=
  ∀ i j, i ≠ j → a i*b j-b i*a j ≠ 0

theorem frob (ι : F →+* K) (a b : F) (x : K) :
    linear (ι a) (ι b) x ^ q = linear (ι a) (ι b) (x^q) := by
  obtain ⟨n,hp,h⟩ := FiniteField.card F (ringChar F)
  let : Fact (Nat.Prime (ringChar F)) := ⟨hp⟩
  let : CharP K (ringChar F) := charP_of_injective_ringHom ι.injective _
  unfold linear
  rw [h,add_pow_char_pow,← h,mul_pow,← map_pow,← map_pow,FiniteField.pow_card,FiniteField.pow_card]

theorem pencil (ι : F →+* K) (hF : ringChar F ≠ 2) (a b : F) (x : K) :
    (roots (linear (ι a) (ι b) x) (q/2)).quad =
      combine ⟨1,0,-1⟩ ⟨x,0,-x^q⟩ (ι a) (ι b) := by
  have h := FiniteField.odd_card_of_char_ne_two hF
  rw [special_quad,show 2*(q/2)+1 = q by omega,frob]
  simp only [combine,linear]
  congr 1 <;> ring

def baseQuad (x y : K) : Quad K := ⟨1,x+y,x*y⟩

theorem sq_coord (ι : F →+* K) (hF : ringChar F ≠ 2) (a b : I → F) (x : K) (i : I) :
    coords q (ι ∘ a) (ι ∘ b) x i ^ 2 =
      value (baseQuad x (x^q)) (ι (a i)) (ι (b i)) := by
  have h := FiniteField.odd_card_of_char_ne_two hF
  simp only [coords, Function.comp_apply,← pow_mul]
  rw [show (q/2+1)*2 = q+1 by omega,pow_succ,frob]
  simp only [linear,value,baseQuad]
  ring

theorem three [Fintype I] (hm : 3 ≤ Fintype.card I) :
    ∃ i j k : I, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  obtain ⟨i,j,k,_,_,_,h⟩ := two_lt_card_iff.mp (show 2 < (univ : Finset I).card from
    (show 2 < Fintype.card I from hm).trans_eq card_univ.symm)
  exact ⟨i,j,k,h⟩

theorem recover [Fintype I] (hm : 3 ≤ Fintype.card I) {a b : I → K} (hd : Independent a b)
    (Q : Quad K) (h : ∀ i, value Q (a i) (b i) = 0) : Q.a = 0 ∧ Q.b = 0 ∧ Q.c = 0 := by
  obtain ⟨i,j,k,u,v,w⟩ := three hm
  exact interpolation Q _ _ _ _ _ _ (hd i j u) (hd i k v) (hd j k w) (h i) (h j) (h k)

theorem exponent (hF : ringChar F ≠ 2) :
    (q/2+1)*q = (q/2+1) + ((q^2-1)/2) := by
  have h := FiniteField.odd_card_of_char_ne_two hF
  have he : q = 2*(q/2)+1 := by omega
  have h1 : q^2 = 2*((q/2+1)*(q-1)) + 1 := by
    have h2 : q-1 = 2*(q/2) := by omega
    rw [h2]
    calc
      _ = (2*(q/2)+1)^2 := by exact congrArg (·^2) he
      _ = _ := by ring
  have h2 : q^2-1 = 2*((q/2+1)*(q-1)) := by omega
  rw [h2, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  conv_lhs => arg 2; rw [show q = 1+(q-1) by omega]
  ring

theorem conjugate_ratio (ι : F →+* K) (hF : ringChar F ≠ 2) (a b : I → F) (x : K) (i : I) :
    coords q (ι ∘ a) (ι ∘ b) (x^q) i =
      coords q (ι ∘ a) (ι ∘ b) x i * linear (ι (a i)) (ι (b i)) x ^ ((q^2-1)/2) := by
  simp only [coords,Function.comp_apply]
  rw [← frob,← pow_mul,mul_comm q,exponent hF,pow_add]

theorem branch_distinct (ι : F →+* K) (hF : ringChar F ≠ 2) (a b : I → F)
    (hs : Separate q (ι ∘ a) (ι ∘ b)) {x : K} (hx : (x^q)^q = x) (hne : x^q ≠ x)
    (r : K) (h : ∀ i, coords q (ι ∘ a) (ι ∘ b) (x^q) i =
      r*coords q (ι ∘ a) (ι ∘ b) x i) : False := by
  have h2 : (2 : K) ≠ 0 := by
    intro he
    apply Ring.two_ne_zero hF
    exact ι.injective (by rw [map_ofNat,he,map_zero])
  have hq : 1 < q := Fintype.one_lt_card
  have hq' : (q^2-1)/2 ≠ 0 := by
    have hh : 2^2 ≤ q^2 := Nat.pow_le_pow_left hq 2
    omega
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hs x hx hne
  have hn (k : I) (hk : linear ((ι ∘ a) k) ((ι ∘ b) k) x ^ ((q^2-1)/2) ≠ 0) :
      coords q (ι ∘ a) (ι ∘ b) x k ≠ 0 := by
    apply pow_ne_zero
    intro he
    exact hk (by rw [he,zero_pow hq'])
  refine distinguish _ _ r h2 (hn i (hi ▸ one_ne_zero)) (hn j (hj ▸ neg_ne_zero.mpr one_ne_zero)) ?_ ?_
  · rw [← h i,conjugate_ratio ι hF a b x i,show linear (ι (a i)) (ι (b i)) x ^ ((q^2-1)/2) = 1 from hi,mul_one]
  · rw [← h j,conjugate_ratio ι hF a b x j,show linear (ι (a j)) (ι (b j)) x ^ ((q^2-1)/2) = -1 from hj,mul_neg_one]

theorem affine_injective [Fintype I] (ι : F →+* K) (hF : ringChar F ≠ 2)
    (hm : 3 ≤ Fintype.card I) (a b : I → F)
    (hd : Independent (ι ∘ a) (ι ∘ b)) (hs : Separate q (ι ∘ a) (ι ∘ b))
    (x y r : K) (h : ∀ i, coords q (ι ∘ a) (ι ∘ b) y i =
      r*coords q (ι ∘ a) (ι ∘ b) x i) : y = x := by
  let Q : Quad K := ⟨1-r^2,y+y^q-r^2*(x+x^q),y*y^q-r^2*(x*x^q)⟩
  have he (i : I) : value Q ((ι ∘ a) i) ((ι ∘ b) i) = 0 := by
    have hh := congrArg (·^2) (h i)
    change coords q (ι ∘ a) (ι ∘ b) y i ^ 2 = (r*coords q (ι ∘ a) (ι ∘ b) x i)^2 at hh
    rw [sq_coord ι hF,mul_pow,sq_coord ι hF] at hh
    simp only [value,baseQuad,Q,Function.comp_apply] at hh ⊢
    linear_combination hh
  obtain ⟨h1,h2,h3⟩ := recover hm hd Q he
  simp only [Q,sub_eq_zero] at h1 h2 h3
  rw [← h1,one_mul] at h2 h3
  rcases conjugates _ _ _ _ h2 h3 with hxy|hxy
  · exact hxy
  subst y
  by_contra hne
  exact branch_distinct ι hF a b hs (by linear_combination h2) hne r h


theorem infinite_point [Fintype I] (ι : F →+* K) (hF : ringChar F ≠ 2)
    (hm : 3 ≤ Fintype.card I) (a b : I → F)
    (hd : Independent (ι ∘ a) (ι ∘ b)) (x r : K)
    (h : ∀ i, coords q (ι ∘ a) (ι ∘ b) x i = r * ι (b i)^(q/2+1)) : False := by
  let Q : Quad K := ⟨1,x+x^q,x*x^q-r^2⟩
  have he (i : I) : value Q ((ι ∘ a) i) ((ι ∘ b) i) = 0 := by
    have hh : coords q (ι ∘ a) (ι ∘ b) x i ^ 2 = (r * ι (b i)^(q/2+1))^2 := congrArg (·^2) (h i)
    have hodd := FiniteField.odd_card_of_char_ne_two hF
    rw [sq_coord ι hF,mul_pow,← pow_mul,show (q/2+1)*2 = q+1 by omega,pow_succ (ι (b i)) q,
      ← map_pow,FiniteField.pow_card] at hh
    simp only [value,baseQuad,Q,Function.comp_apply] at hh ⊢
    linear_combination hh
  exact one_ne_zero (recover hm hd Q he).1

def velocity (n : ℕ) (a b : I → K) (x : K) (i : I) :=
  ((n/2+1 : ℕ) : K)*b i*linear (a i) (b i) x ^ (n/2)

theorem diff_square (ι : F →+* K) (hF : ringChar F ≠ 2) (a b : I → F) (x : K) (i : I) :
    2 * coords q (ι ∘ a) (ι ∘ b) x i * velocity q (ι ∘ a) (ι ∘ b) x i =
      ι (b i) * linear (ι (a i)) (ι (b i)) (x^q) := by
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  have hq0 : (q : K) = 0 := by rw [← map_natCast ι,FiniteField.cast_card_eq_zero,map_zero]
  have h1 : 2*((q/2+1 : ℕ) : K) = 1 := by
    have h := congrArg (Nat.cast : ℕ → K) (show 2*(q/2+1)=q+1 by omega)
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add q,Nat.cast_one,hq0,zero_add] at h
    exact h
  simp only [coords,velocity,Function.comp_apply]
  rw [← frob]
  let L := linear (ι (a i)) (ι (b i)) x
  calc
    _ = (2*((q/2+1 : ℕ) : K)) * ι (b i) * (L^(q/2+1)*L^(q/2)) := by unfold L; ring
    _ = _ := by rw [h1,one_mul,← pow_add,show q/2+1+q/2 = q by omega]

/-- Projective tangent injectivity. Interchanging a,b applies the same
argument in the chart at infinity. -/
theorem tangent [Fintype I] (ι : F →+* K) (hF : ringChar F ≠ 2)
    (hm : 3 ≤ Fintype.card I) (a b : I → F)
    (hd : Independent (ι ∘ a) (ι ∘ b)) (x r : K)
    (h : ∀ i, velocity q (ι ∘ a) (ι ∘ b) x i = r*coords q (ι ∘ a) (ι ∘ b) x i) : False := by
  let Q : Quad K := ⟨-(2*r),1-2*r*(x+x^q),x^q-2*r*(x*x^q)⟩
  have he (i : I) : value Q ((ι ∘ a) i) ((ι ∘ b) i) = 0 := by
    have hh := diff_square ι hF a b x i
    rw [h] at hh
    have hsq := sq_coord ι hF a b x i
    simp only [value,baseQuad,linear,Q,Function.comp_apply] at hh hsq ⊢
    linear_combination 2*r * hsq - hh
  obtain ⟨h1,h2,_⟩ := recover hm hd Q he
  simp only [Q,neg_eq_zero] at h1 h2
  rw [h1,zero_mul,sub_zero] at h2
  exact one_ne_zero h2

/-- Above half the directions, separation follows from the distinct
ratios L(x^q)/L(x). A polynomial T^k-e cannot vanish on all of them. -/
theorem automatic [Fintype I] (ι : F →+* K) (hF : ringChar F ≠ 2)
    (hm : q/2+1 < Fintype.card I) (a b : I → F)
    (hd : Independent (ι ∘ a) (ι ∘ b)) : Separate q (ι ∘ a) (ι ∘ b) := by
  classical
  intro x hx hn
  have hq : 1 < q := Fintype.one_lt_card
  have hm' : 3 ≤ Fintype.card I := by omega
  let L (i : I) (t : K) := linear (ι (a i)) (ι (b i)) t
  have det (i j : I) (hij : i ≠ j) :
      L i (x^q)*L j x ≠ L j (x^q)*L i x := by
    intro h
    apply mul_ne_zero (hd i j hij) (sub_ne_zero.mpr hn)
    simp only [L,linear,Function.comp_apply] at h ⊢
    linear_combination -h
  have nz (i : I) : L i x ≠ 0 := by
    intro h
    obtain ⟨p,r,_,hpr,_,_⟩ := three hm'
    obtain ⟨j,hj⟩ : ∃ j, i ≠ j := by
      by_cases hi : i = p
      · exact ⟨r,hi ▸ hpr⟩
      · exact ⟨p,hi⟩
    have h' : L i (x^q) = 0 := by
      change linear _ _ _ = _
      rw [← frob,show linear (ι (a i)) (ι (b i)) x = 0 from h,zero_pow (by omega)]
    exact det i j hj (by rw [h,h',zero_mul,mul_zero])
  let R := fun i => L i (x^q)/L i x
  have inj : Function.Injective R := by
    intro i j h
    by_contra hij
    exact det i j hij ((div_eq_div_iff (nz i) (nz j)).mp h)
  let e := fun i => L i x ^ ((q^2-1)/2)
  have ratio (i : I) : R i ^ (q/2+1) = e i := by
    rw [show R i = L i (x^q)/L i x from rfl,div_pow,div_eq_iff (pow_ne_zero _ (nz i)),mul_comm]
    exact conjugate_ratio ι hF a b x i
  have sign (i : I) : e i = 1 ∨ e i = -1 := by
    apply sq_eq_one_iff.mp
    apply mul_right_cancel₀ (nz i)
    have hodd := FiniteField.odd_card_of_char_ne_two hF
    have he : (q^2-1)/2*2+1 = q^2 := by
      have h2 : q^2%2 = 1 := by rw [pow_two,Nat.mul_mod,hodd]
      omega
    have hL : ∀ t, L i t ^ q = L i (t^q) := fun t => frob ι _ _ _
    unfold e
    rw [← pow_mul,← pow_succ,he, pow_two q, pow_mul,hL,hL,hx,one_mul]
  have nonconstant (c : K) (hc : c ≠ 0) (he : ∀ i, e i = c) : False := by
    have hh : (X^(q/2+1) : K[X]) = C c := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ inj
      · intro i
        rw [eval_pow,eval_X,eval_C,ratio,he]
      · simp only [natDegree_X_pow,natDegree_C]
        omega
    have h0 := congrArg (eval 0) hh
    simp [Ne.symm hc] at h0
  change (∃ i, e i = 1) ∧ ∃ i, e i = -1
  constructor
  · by_contra! h
    exact nonconstant (-1) (neg_ne_zero.mpr one_ne_zero) (fun i => (sign i).resolve_left (h i))
  · by_contra! h
    exact nonconstant 1 one_ne_zero (fun i => (sign i).resolve_right (h i))

end Affine

section Surface

theorem two_nonzero [Fintype I] {a b : I → K} (hd : Independent a b)
    (Q : Quad K) (z : I → K) (he : ∀ i, value Q (a i) (b i) = z i ^ 2)
    (hn : ∃ i, z i ≠ 0) (hm : 4 ≤ Fintype.card I) :
    ∃ i j, i ≠ j ∧ z i ≠ 0 ∧ z j ≠ 0 := by
  classical
  obtain ⟨i,hi⟩ := hn
  by_contra h
  have hz (j : I) (hj : j ≠ i) : z j = 0 := by
    by_contra hh
    exact h ⟨i,j,hj.symm,hi,hh⟩
  obtain ⟨j,k,l,hj,hk,hl,hjk,hjl,hkl⟩ := two_lt_card_iff.mp
    (show 2 < (univ.erase i).card by rw [card_erase_of_mem (mem_univ _),card_univ]; omega)
  have hv (p : I) (hp : p ∈ univ.erase i) : value Q (a p) (b p) = 0 := by
    rw [he,hz p (mem_erase.mp hp).1];ring
  obtain ⟨ha,hb,hc⟩ := interpolation Q _ _ _ _ _ _ (hd _ _ hjk) (hd _ _ hjl)
    (hd _ _ hkl) (hv j hj) (hv k hk) (hv l hl)
  have hh := he i
  rw [value,ha,hb,hc] at hh
  exact pow_ne_zero 2 hi (by simpa using hh.symm)

/-- Any dependence of Jacobian rows is supported on at most two zeros
of z. Testing against the square of a linear form isolates either one. -/
theorem gradients [Fintype I] {a b : I → K} (hd : Independent a b)
    (h2 : (2 : K) ≠ 0)
    (Q : Quad K) (z : I → K) (he : ∀ i, value Q (a i) (b i) = z i ^ 2)
    (hn : ∃ i, z i ≠ 0) (w : I → K)
    (rel : ∀ U : Quad K, ∑ i, w i * value U (a i) (b i) = 0)
    (hw : ∀ i, w i * (2 * z i) = 0) : ∀ i, w i = 0 := by
  classical
  intro i
  by_contra hi
  have zero (j : I) (hj : w j ≠ 0) : value Q (a j) (b j) = 0 := by
    have hz := (mul_eq_zero.mp ((mul_eq_zero.mp (hw j)).resolve_left hj)).resolve_left h2
    rw [he,hz];ring
  by_cases h : ∃ j, j ≠ i ∧ w j ≠ 0
  · obtain ⟨j,hji,hj⟩ := h
    have oth (k : I) (hki : k ≠ i) (hkj : k ≠ j) : w k = 0 := by
      by_contra hk
      obtain ⟨ha,hb,hc⟩ := interpolation Q _ _ _ _ _ _
        (hd i j hji.symm) (hd i k hki.symm) (hd j k hkj.symm)
        (zero i hi) (zero j hj) (zero k hk)
      obtain ⟨p,hp⟩ := hn
      have hh := he p
      rw [value,ha,hb,hc] at hh
      exact pow_ne_zero 2 hp (by simpa using hh.symm)
    let U : Quad K := ⟨(b j)^2,-2*(a j)*(b j),(a j)^2⟩
    have hv (p : I) : value U (a p) (b p) = (a p*b j-b p*a j)^2 := by
      simp only [value,U]; ring
    have hrel := rel U
    rw [sum_eq_single i,hv] at hrel
    · exact mul_ne_zero hi (pow_ne_zero 2 (hd _ _ hji.symm)) hrel
    · intro k _ hki
      by_cases hkj : k = j
      · rw [hkj,hv]; ring
      · rw [oth k hki hkj,zero_mul]
    · simp
  · push Not at h
    have test (U : Quad K) : value U (a i) (b i) = 0 := by
      have hh := rel U
      rw [sum_eq_single i] at hh
      · exact (mul_eq_zero.mp hh).resolve_left hi
      · intro k _ hki; rw [h k hki, zero_mul]
      · simp
    obtain ⟨j,hj⟩ := hn
    have hji : j ≠ i := by
      intro hij
      have hh := zero i hi
      rw [he,← hij] at hh
      exact pow_ne_zero 2 hj hh
    apply pow_ne_zero 2 (hd i j hji.symm)
    have hh := test ⟨(b j)^2,-2*(a j)*(b j),(a j)^2⟩
    simp only [value] at hh
    linear_combination hh

end Surface

section Interior

/-- The PGL and tangent space tests from §3.2, with the finite-field
hypotheses supplied by the paired-power construction. -/
theorem interior_points (ι : F →+* K) (hF : ringChar F ≠ 2)
    (t u a b c e : K) (det : a*e-b*c ≠ 0)
    (one : a+b=c+e) (minus : -a+b = -(-c+e))
    (pos : ∀ i : F, a*(t-ι i)^(q/2) + b = (u-ι i)^(q/2) * (c*(t-ι i)^(q/2)+e))
    (neg : ∀ i : F, a*(-(t-ι i)^(q/2)) + b = (-(u-ι i)^(q/2)) * (c*(-(t-ι i)^(q/2))+e)) :
    t = u := by
  have h2 : (2 : K) ≠ 0 := by
    intro he; exact Ring.two_ne_zero hF (ι.injective (by rw [map_ofNat,he,map_zero]))
  have hq : 1 < q := Fintype.one_lt_card
  have ho := FiniteField.odd_card_of_char_ne_two hF
  exact FP.Immersion.interior_injective h2 (d:=q/2) (by omega) (by omega)
    ι ι.injective t u a b c e det one minus pos neg

theorem interior_velocity (ι : F →+* K) (hF : ringChar F ≠ 2) (t : K)
    (ht : ∀ i, ι i ≠ t) (a b c : K)
    (one : a+b+c=0) (minus : a-b+c=0)
    (pos : a+b*t^(q/2)+c*(t^(q/2))^2=((q/2 : ℕ) : K)*t^(q/2-1))
    (neg : a+b*(-t^(q/2))+c*(-t^(q/2))^2= -(((q/2 : ℕ) : K)*t^(q/2-1))) : False := by
  have h2 : (2 : K) ≠ 0 := by
    intro he; exact Ring.two_ne_zero hF (ι.injective (by rw [map_ofNat,he,map_zero]))
  have hn : t ≠ 0 := by intro he; exact ht 0 (by rw [map_zero,he])
  have hd : ((q/2 : ℕ) : K) ≠ 0 := by
    intro he; exact FP.Blocks.nonzero_d hF (ι.injective (by rw [map_natCast,he,map_zero]))
  exact FP.Immersion.interior_tangent h2 a b c _ _ (mul_ne_zero hd (pow_ne_zero _ hn))
    one minus pos neg
end Interior
end FP.SpecialMap
