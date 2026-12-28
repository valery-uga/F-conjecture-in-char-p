import Nonlifting
import SpecialMap

/-!
§3.3. Specialization at the generic point of the special image. The
generic and residue maps may have larger target fields than the two
fields of constants. No reduction of an entire parametrization is
required: only the three coefficients of the pencil at that point.
-/
namespace FP.Specialization
open FP.Pencil FP.Nonlifting FP.SpecialMap Polynomial Finset
variable {A K L F E : Type} [CommRing A] [Field K] [Field L] [Field F] [Field E]

/-- R is the local ring used to compare the two fibers. A representation
of Q at this point is defined only up to a common generic scalar. -/
structure Comparison (A K L F E : Type) [CommRing A] [Field K] [Field L] [Field F] [Field E]
    (Q : Quad K[X]) where
  generic : A →+* L
  faithful : Function.Injective generic
  fraction : K[X] →+* L
  residue : A →+* E
  constants : F →+* E
  α : L
  β : E
  nonzero : β ≠ 0
  u : Quad A
  a : generic u.a = α * fraction Q.a
  b : generic u.b = α * fraction Q.b
  c : generic u.c = α * fraction Q.c
  x : E
  y : E
  distinct : x ≠ y
  transcendentalX : ∀ r, constants r ≠ x
  transcendentalY : ∀ r, constants r ≠ y
  reduceA : residue u.a = β
  reduceB : residue u.b = β*(x+y)
  reduceC : residue u.c = β*(x*y)
  /-- Specialization of a constant projective point via a primitive
  representative over a valuation ring. -/
  normalize : ∀ s t : K, s ≠ 0 ∨ t ≠ 0 →
    ∃ a b : A, ∃ r : L, ∃ p q : F,
      generic a = r * fraction (C s) ∧ generic b = r * fraction (C t) ∧
      residue a = constants p ∧ residue b = constants q ∧ (p ≠ 0 ∨ q ≠ 0)

variable {Q : Quad K[X]} (D : Comparison A K L F E Q)

theorem avoid_double (D : Comparison A K L F E Q) : disc Q ≠ 0 := by
  intro h
  have h1 : disc D.u = 0 := by
    apply D.faithful
    have hq := congrArg D.fraction h
    simp only [disc,map_sub,map_mul,map_pow,map_ofNat,map_zero,D.a,D.b,D.c] at hq ⊢
    linear_combination D.α^2 * hq
  have h2 := congrArg D.residue h1
  simp only [disc,map_sub,map_mul,map_pow,map_ofNat,map_zero,D.reduceA,D.reduceB,D.reduceC] at h2
  apply mul_ne_zero (pow_ne_zero 2 D.nonzero) (pow_ne_zero 2 (sub_ne_zero.mpr D.distinct))
  linear_combination h2

theorem avoid_constant (D : Comparison A K L F E Q) : NoConstantRoot Q := by
  intro s t hst h
  obtain ⟨a,b,r,p,q,ha,hb,hp,hq,hn⟩ := D.normalize s t hst
  have h1 : value D.u a b = 0 := by
    apply D.faithful
    have hh := congrArg D.fraction h
    simp only [value,map_add,map_mul,map_pow,map_zero,D.a,D.b,D.c,ha,hb] at hh ⊢
    linear_combination D.α*r^2 * hh
  have h2 := congrArg D.residue h1
  simp only [value,map_add,map_mul,map_pow,map_zero,hp,hq,D.reduceA,D.reduceB,D.reduceC] at h2
  have nz (z : E) (hz : ∀ r, D.constants r ≠ z) :
      D.constants p + D.constants q * z ≠ 0 := by
    intro h'
    obtain ⟨h₁,h₂⟩ := FP.Blocks.affine_independent D.constants hz h'
    exact hn.elim (fun h => h h₁) (fun h => h h₂)
  apply mul_ne_zero (mul_ne_zero D.nonzero (nz _ D.transcendentalX)) (nz _ D.transcendentalY)
  linear_combination h2

/-- A projective constant over the fraction field of a valuation ring
has a lift with a unit coordinate. -/
theorem primitive_representative (v : A →+* K)
    (valuation : ∀ s : K, s ≠ 0 → (∃ x, v x = s) ∨ ∃ x, v x = s⁻¹)
    (s t : K) (hne : s ≠ 0 ∨ t ≠ 0) :
    ∃ a b : A, ∃ r : K, v a = r*s ∧ v b = r*t ∧ (a = 1 ∨ b = 1) := by
  by_cases hs : s = 0
  · have ht := hne.resolve_left (not_not.mpr hs)
    exact ⟨0,1,t⁻¹,by rw [hs,mul_zero,map_zero],by rw [map_one,inv_mul_cancel₀ ht],Or.inr rfl⟩
  by_cases ht : t = 0
  · exact ⟨1,0,s⁻¹,by rw [map_one,inv_mul_cancel₀ hs],by rw [ht,mul_zero,map_zero],Or.inl rfl⟩
  rcases valuation (s/t) (div_ne_zero hs ht) with ⟨x,hx⟩|⟨x,hx⟩
  · exact ⟨x,1,t⁻¹,by rw [hx,div_eq_mul_inv,mul_comm],by rw [map_one,inv_mul_cancel₀ ht],Or.inr rfl⟩
  · exact ⟨1,x,s⁻¹,by rw [map_one,inv_mul_cancel₀ hs],
      by rw [hx,inv_div,div_eq_mul_inv,mul_comm],Or.inl rfl⟩

section Graph
variable {G : Type} [Fintype G]

/-- The main component uses the whole available hyperplane degree. -/
theorem graph_degree (g : G) (m H : G → ℤ) (e k d : ℤ)
    (hm : ∀ i, 0 < m i) (hH : ∀ i, 0 ≤ H i)
    (he : m g = e) (hk : H g = k)
    (total : ∑ i, m i * H i = d) (bound : d ≤ e*k) :
    d = e*k ∧ ∀ i, i ≠ g → H i = 0 := by
  classical
  have hnon (i : G) : 0 ≤ m i * H i := mul_nonneg (hm i).le (hH i)
  have hsum := add_sum_erase univ (fun i => m i * H i) (mem_univ g)
  rw [total,he,hk] at hsum
  have hn : 0 ≤ ∑ i ∈ univ.erase g, m i * H i := sum_nonneg (fun i _ => hnon i)
  refine ⟨by omega,?_⟩
  intro i hi
  have hle := single_le_sum (f := fun i => m i*H i) (fun j _ => hnon j)
    (mem_erase.mpr ⟨hi, mem_univ i⟩ : i ∈ univ.erase g)
  have heq : m i * H i = 0 := le_antisymm (by omega) (hnon i)
  exact (mul_eq_zero.mp heq).resolve_left (hm i).ne'

/-- Arithmetic genus under specialization and adjunction on the smooth
surface force the image to have multiplicity one and genus zero. -/
theorem image_genus (m k r C2 KC pa genus δ : ℤ)
    (hm : 8 ≤ m) (hk : 0 < k) (hr : 1 ≤ r)
    (canonical : KC = (m-6)*k) (adjunction : C2 + KC = -2)
    (flatgenus : 2*pa-2 = r^2*C2+r*KC)
    (normalization : pa = genus + δ) (hg : 0 ≤ genus) (hd : 0 ≤ δ) :
    r = 1 ∧ pa = 0 ∧ genus = 0 ∧ δ = 0 := by
  have h2 : C2 = -2-(m-6)*k := by omega
  have hp : 0 ≤ pa := by omega
  rw [h2,canonical] at flatgenus
  have hr' := FP.Immersion.genus_one_copy r m k hr hm hk (by
    linear_combination flatgenus + 2 * hp)
  rw [hr'] at flatgenus
  have h0 : pa = 0 := by linarith
  exact ⟨hr',h0,by omega,by omega⟩

end Graph

/-- Compatibility of the local ring with the maps from the base DVR
produces exactly the primitive reduction required by Comparison. -/
theorem normalize_from_dvr {R : Type} [CommRing R]
    (v : R →+* K) (w : R →+* F) (u : R →+* A)
    (valuation : ∀ s : K, s ≠ 0 → (∃ x, v x = s) ∨ ∃ x, v x = s⁻¹)
    (g : A →+* L) (ρ : A →+* E) (j : F →+* E) (h : K[X] →+* L)
    (hg : ∀ r, g (u r) = h (C (v r))) (hρ : ∀ r, ρ (u r) = j (w r))
    (s t : K) (hst : s ≠ 0 ∨ t ≠ 0) :
    ∃ a b : A, ∃ r : L, ∃ p q : F,
      g a = r * h (C s) ∧ g b = r * h (C t) ∧
      ρ a = j p ∧ ρ b = j q ∧ (p ≠ 0 ∨ q ≠ 0) := by
  obtain ⟨a,b,r,ha,hb,hn⟩ := primitive_representative v valuation s t hst
  refine ⟨u a,u b,h (C r),w a,w b,?_,?_,hρ _,hρ _,?_⟩
  · rw [hg,ha,map_mul,map_mul]
  · rw [hg,hb,map_mul,map_mul]
  · rcases hn with hn|hn
    · exact Or.inl (by rw [hn,map_one];exact one_ne_zero)
    · exact Or.inr (by rw [hn,map_one];exact one_ne_zero)

section Parametrization
variable {I : Type} [Fintype I]

/-- The bidegree bound follows by coefficientwise interpolation. -/
theorem bidegree (s t : I → K) (z : I → K[X]) (k : ℕ)
    (hm : 3 ≤ Fintype.card I)
    (hd : Independent s t)
    (hdeg : ∀ i, (z i).natDegree ≤ k)
    (he : ∀ i, value Q (C (s i)) (C (t i)) = z i ^ 2) :
    Q.a.natDegree ≤ 2*k ∧ Q.b.natDegree ≤ 2*k ∧ Q.c.natDegree ≤ 2*k := by
  have h (n : ℕ) (hn : 2*k < n) :
      Q.a.coeff n = 0 ∧ Q.b.coeff n = 0 ∧ Q.c.coeff n = 0 := by
    apply recover hm hd ⟨Q.a.coeff n,Q.b.coeff n,Q.c.coeff n⟩
    intro i
    have hv := congrArg (fun p : K[X] => p.coeff n) (he i)
    have hh : (z i ^ 2).natDegree < n := by
      rw [natDegree_pow]
      have := hdeg i
      omega
    simp only [value,coeff_add,← map_pow,coeff_mul_C,coeff_eq_zero_of_natDegree_lt hh] at hv
    exact hv
  exact ⟨natDegree_le_iff_coeff_eq_zero.mpr fun n hn => (h n hn).1,
    natDegree_le_iff_coeff_eq_zero.mpr fun n hn => (h n hn).2.1,
    natDegree_le_iff_coeff_eq_zero.mpr fun n hn => (h n hn).2.2⟩

/-- No such rational image can have the indicated reduction. -/
theorem obstruction [CharZero K] [IsAlgClosed K]
    (D : Comparison A K L F E Q) (s t : I → K) (z : I → K[X]) (k : ℕ)
    (hm : 8 ≤ Fintype.card I) (hk : 0 < k)
    (hd : Independent s t)
    (hdeg : ∀ i, (z i).natDegree = k)
    (hb : ∀ x : K, ∃ i, (z i).eval x ≠ 0)
    (he : ∀ i, value Q (C (s i)) (C (t i)) = z i ^ 2) : False := by
  obtain ⟨ha,hb',hc⟩ := bidegree s t z k (by omega) hd (fun i => (hdeg i).le) he
  exact no_rational_curve Q s t z k hm hk hd hdeg hb ha hb' hc he
    (avoid_constant D) (avoid_double D)

end Parametrization
end FP.Specialization
