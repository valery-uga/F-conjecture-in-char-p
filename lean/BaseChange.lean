import Surface

/-! Field extension in §2 and the specialization observation in the
introduction. These arguments need no lifting of the special curve. -/
namespace FP.Surface
open Finset Numerical Intersection

variable {X Y : Space} {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

theorem invariant (a : System X V) (b : System Y V) (h : Height V) (hs : Sym h)
    (existsFlag : ∀ A B C D : Finset V, Uniform.Partition A B C D →
      ∃ f, X.IsF f ∧ a.split f = spine A B C D)
    (hne : X.FNef (a.divisor h)) : Y.FNef (b.divisor h) := by
  intro f hf
  obtain ⟨A,B,C,D,p,e⟩ := flags b h hs _ hf
  rw [e]
  exact (criterion a h hs existsFlag).mp hne A B C D p

/-- Multiplicities in the special fiber may exceed one. It suffices
that every split degree is preserved on the entire effective cycle. -/
theorem specialize (a : System X V) (b : System Y V) (h : Height V) (hs : Sym h)
    (existsFlag : ∀ A B C D : Finset V, Uniform.Partition A B C D →
      ∃ f, X.IsF f ∧ a.split f = spine A B C D)
    (f : X.Curve) (c : I → Y.Curve) (m : I → ℕ)
    (flat : ∀ S, a.split f S = ∑ i, (m i:ℚ) * b.split (c i) S)
    (hne : X.FNef (a.divisor h)) (hn : X.degree (a.divisor h) f < 0) :
    Y.FNef (b.divisor h) ∧ (∃ i, 0 < m i ∧ Y.degree (b.divisor h) (c i) < 0) ∧
      ¬ Y.FConjecture := by
  have nef := invariant a b h hs existsFlag hne
  have eq : X.degree (a.divisor h) f = ∑ i, (m i:ℚ) * Y.degree (b.divisor h) (c i) := by
    simp only [a.linear _ hs,b.linear _ hs,pair,flat,mul_sum]
    rw [sum_comm]
    simp only [mul_sum,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro S _
    ring
  have found : ∃ i, 0 < m i ∧ Y.degree (b.divisor h) (c i) < 0 := by
    by_contra! none
    rw [eq] at hn
    apply (not_lt.mpr _ hn)
    apply sum_nonneg
    intro i _
    by_cases hm : m i = 0
    · simp [hm]
    exact mul_nonneg (Nat.cast_nonneg _) (none i (Nat.pos_of_ne_zero hm))
  obtain ⟨i,hm,hi⟩ := found
  exact ⟨nef,⟨i,hm,hi⟩,(Y.negative nef hi).2.2⟩

theorem extend (a : System X V) (b : System Y V) (h : Height V) (hs : Sym h)
    (existsFlag : ∀ A B C D : Finset V, Uniform.Partition A B C D →
      ∃ f, X.IsF f ∧ a.split f = spine A B C D)
    {f : X.Curve} {g : Y.Curve} (eq : a.split f = b.split g)
    (hne : X.FNef (a.divisor h)) :
    Y.FNef (b.divisor h) ∧ Y.degree (b.divisor h) g = X.degree (a.divisor h) f :=
  ⟨invariant a b h hs existsFlag hne,by rw [a.linear _ hs,b.linear _ hs,eq]⟩

end FP.Surface
