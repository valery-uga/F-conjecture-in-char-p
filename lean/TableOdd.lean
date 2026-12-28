import TableOrbit

/-! The signed-block cost and the pullback calculation of §8.4.
No hypothesis of F-nefness or of an intersection sign is used. -/

namespace FP.Table
open Ties Uniform Uniform.Odd Blocks Intersection Finset

namespace Metric
variable {α : Type} [Fintype α] (e : Metric α) (t : Correction α)

theorem small (X : Mask α) (hx : countLabels X ≤ 2) : e.r X = countLabels X := by
  have hk := e.hk
  have hb := e.bound X
  have hn : countLabels X + countLabels (opposite X) = 4*e.k := (complements X).trans e.sizes.labels
  rcases e.attains X with h|h|⟨Z,_,h⟩
  · exact h
  · omega
  · unfold At at h
    omega

theorem center (X : Mask α) (hx : X ∈ e.C) : e.r X = e.k := by
  have hk := e.hk
  have hb := e.near X X hx
  have hd : dist X X = 0 := by simp [dist,countLabels]
  rw [hd] at hb
  have hs := e.sizes.sizes X hx
  have hr := e.sizes.sizes _ (e.sizes.closed _ hx)
  rcases e.attains X with h|h|⟨Z,_,h⟩
  · omega
  · omega
  · unfold At at h
    omega

variable [DecidableEq α]

theorem divisor_symm (S : Finset α) : e.divisor t S = e.divisor t (univ \ S) := by
  have he : univ \ S = Sᶜ := by ext; simp
  simp only [divisor,he,mask_compl,e.h_symm]

theorem integral (S : Finset α) : ∃ n : ℤ, e.divisor t S = (n : ℚ) := ⟨_,rfl⟩
end Metric

namespace Odd
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "q" => Fintype.card F
local notation "V" => Label F

def metric (hF : ringChar F ≠ 2) (hq : 7 ≤ q) : Metric V where
  C := allCenters F
  k := q/2+1
  hk := by omega
  sizes := sizes hF
  flip := signFlip F
  exc := exc_bound
  cases := by
    intro X hx Y hy
    obtain ⟨i,l,rfl⟩ := (mem_center _).mp hx
    obtain ⟨j,m,rfl⟩ := (mem_center _).mp hy
    by_cases hd : i.1 = j.1
    · rcases same_direction_cases hd l m with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · have := FiniteField.odd_card_of_char_ne_two hF
        exact Or.inr (Or.inr (Or.inl (by omega)))
    exact Or.inr (Or.inr (Or.inr (distinct_dist hF hd l m)))

theorem cost_nef (hF : ringChar F ≠ 2) (hq : 7 ≤ q) (v : V → State)
    (hv : Part v) : Fineq v (metric hF hq).base := (metric hF hq).uncorrected v hv

variable (hF : ringChar F ≠ 2) (hq : 7 ≤ Fintype.card F) (t : Metric.Correction (Label F))

structure Entries : Prop where
  small : ∀ S : Finset V, S.card ≤ 2 → t.g (mask S) = 0
  block : ∀ i : V, t.g (mask (signedBlock i)) = 1

theorem small (ht : Entries t) (S : Finset V) (hs : S.card ≤ 2) :
    (metric hF hq).divisor t S = (t.M : ℚ) * S.card := by
  rw [Metric.divisor,Metric.h,Metric.small _ _ (by rwa [mask_count]),mask_count,ht.small S hs,
      sub_zero,Int.cast_mul,Int.cast_natCast]

theorem block (ht : Entries t) (i : V) :
    (metric hF hq).divisor t (signedBlock i) = (((q/2 : ℕ) : ℚ)+1) * (t.M : ℚ) - 1 := by
  have hmem : mask (signedBlock i) ∈ (metric hF hq).C := (mem_center _).mpr ⟨i,false,rfl⟩
  rw [Metric.divisor,Metric.h,Metric.center _ _ hmem,ht.block i,Int.cast_sub,Int.cast_mul,
    Int.cast_natCast,Int.cast_one,mul_comm]
  simp only [metric,Nat.cast_add,Nat.cast_one]

theorem degree (ht : Entries t) :
    liftedDegree ((metric hF hq).divisor t) recorded ((q/2 : ℕ) : ℚ) = -2*((q : ℚ)+1) := by
  apply uniform_degree hF _ (t.M : ℚ)
  · intro i
    simp [small hF hq t ht _ (show ({i} : Finset V).card ≤ 2 by simp)]
  · intro z
    exact ⟨block hF hq t ht (z,true),block hF hq t ht (z,false)⟩
  · intro z
    rw [small hF hq t ht _ (by rw [pair_card]),pair_card]
    push_cast
    ring

variable {t}
def Result (D : Height V) :=
  (∀ S, D S = D (univ \ S)) ∧
  (∀ S, ∃ n : ℤ, D S = (n : ℚ)) ∧
  AllF D ∧ liftedDegree D recorded ((q/2 : ℕ) : ℚ) = -2*((q : ℚ)+1)

theorem tables {s : System V} {o : Packing V} (ht : Entries t)
    (hs : s.Symmetry (metric hF hq) t) (loops : System.Tests o s (metric hF hq) t) :
    Result ((metric hF hq).divisor t) :=
  ⟨Metric.divisor_symm _ _,Metric.integral _ _,System.all_f o hs loops,degree hF hq t ht⟩

theorem atDegree {X : Numerical.Space} (r : Realization X F) {D : Height V} (hr : Result D) :
    X.AtDegree (-2*((q : ℚ)+1)) := by
  refine ⟨r.hDiv D,r.paired,?_,(r.curve _ hr.1).trans hr.2.2.2⟩
  intro f hf
  obtain ⟨A,B,C,D',hp,he⟩ := r.flag _ hr.1 f hf
  rw [he]
  exact hr.2.2.1 A B C D' hp

end Odd
end FP.Table
