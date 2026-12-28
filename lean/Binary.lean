import Mathlib.Tactic.Push
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! §§A.1–A.4. Rational masses and correction comparisons.
The arguments using cells concern their normalized sizes.
Bounds on intersections of distinct directions are input data. -/
namespace FP.Binary
open Finset

def L (x : ℚ) := max 0 (0.0405 - x)
theorem nonneg (x : ℚ) : 0 ≤ L x := le_max_left _ _
theorem ramp (x : ℚ) : 0.0405 - x ≤ L x := le_max_right _ _
theorem zero {x : ℚ} (hx : 0.0405 ≤ x) : L x = 0 := max_eq_left (by linarith)
theorem active {x : ℚ} (hx : 0 < L x) : L x = 0.0405 - x := by
  exact max_eq_right (by by_contra! h; rw [zero (by linarith)] at hx; exact lt_irrefl _ hx)
theorem antitone {x y : ℚ} (h : x ≤ y) : L y ≤ L x :=
  max_le_max le_rfl (by linarith)
theorem lipschitz {x y t : ℚ} (ht : 0 ≤ t) (h : y ≤ x+t) : L x ≤ L y+t :=
  max_le (by linarith [nonneg y]) (by linarith [ramp y])

theorem ordinary_retained (y z : ℚ) (a : y ≤ 4-y+0.196)
    (b : y ≤ 1+y+2-2*z+0.196) : y ≤ 2.098 ∧ z ≤ 1.598 := by
  constructor <;> linarith
theorem center_retained (x y : ℚ) (a : 1+x+y ≤ 2-x+y+0.196)
    (b : 1+x+y ≤ 4-(2-x+y)+0.196) : x ≤ 0.598 ∧ y ≤ 0.598 := by
  constructor <;> linarith

theorem active_neighbors (z t : ℚ) (hz : z ≤ 1.598)
    (cover : 2 ≤ z+t) (missing : t ≤ 0.266+3*0.0405) : False := by linarith

theorem active_unique (x y z w : ℚ) (hx : x < 0.0405) (hy : y < 0.0405)
    (hz : z ≤ 0.266) (hw : w ≤ 0.598) (cover : 2*0.486 ≤ x+y+z+w) :
    False := by linarith

theorem ordinary_sum {k : ℕ} {u : ℚ} (hu : 0 ≤ u) (each : u ≤ k*0.0405)
    (cs : (0.949*k+u)^2 ≤ 2.1*k*(1.0105+2*(0.514-0.266)+0.266*(k-1)))
    (triple : 5 ≤ k → k ≤ 6 → u + (3*0.9895-0.266-0.514-2.098) ≤ k*0.0405) :
    u ≤ 4*0.0405 := by
  have nn : (0:ℚ) ≤ k := Nat.cast_nonneg _
  by_cases h : 8 ≤ k
  · have h' : (8:ℚ) ≤ k := by exact_mod_cast h
    nlinarith [mul_nonneg nn hu]
  by_cases h7 : k = 7
  · subst k
    norm_num at cs
    nlinarith
  by_cases h5 : 5 ≤ k
  · have h6 : k ≤ 6 := by omega
    have h6' : (k:ℚ) ≤ 6 := by exact_mod_cast h6
    linarith [triple h5 h6]
  have h4 : (k:ℚ) ≤ 4 := by exact_mod_cast (show k ≤ 4 by omega)
  linarith

/-- The comparison for retained flag entries. -/
theorem compare {α : Type} [Fintype α] (c g h : α → ℚ) (r : α → Prop)
    (upper : ∀ x, h x ≤ c x) (keep : ∀ x, r x → h x ≤ c x - g x)
    (discard : ∀ x, ¬r x → h x < c x - 0.196) (pairs penalty : ℚ)
    (gap : penalty < pairs - (∑ x, c x) + 0.196)
    (retained : (∀ x, r x) → penalty ≤ (∑ x, g x) + pairs - ∑ x, c x) :
    (∑ x, h x) ≤ pairs - penalty := by
  classical
  by_cases all : ∀ x, r x
  · have hs := sum_le_sum (s := univ) (fun x _ => keep x (all x))
    rw [sum_sub_distrib] at hs
    linarith [retained all]
  obtain ⟨a, ha⟩ := not_forall.mp all
  have hs := sum_le_sum (s := univ.erase a) (fun x _ => upper x)
  have l := sum_erase_add _ h (mem_univ a)
  have t := sum_erase_add _ c (mem_univ a)
  linarith [discard a ha]

theorem triangle_aux (a b c d : ℚ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (off : 0.0405 ≤ a+d) :
    L (a+d) + L (b+d) + L (c+d) ≤
      L (b+c+d) + L (a+c+d) + L (a+b+d) + L d := by
  rw [zero off]
  have key : L (b+d) + L (c+d) ≤ L (b+c+d) + L d := by
    rcases le_or_gt (L (b+d)) 0 with H | H
    · linarith [antitone (show d ≤ c+d by linarith), nonneg (b+c+d)]
    rcases le_or_gt (L (c+d)) 0 with G | G
    · linarith [antitone (show d ≤ b+d by linarith), nonneg (b+c+d)]
    linarith [active H, active G, ramp (b+c+d), ramp d]
  linarith [nonneg (a+c+d), nonneg (a+b+d)]

theorem triangle (a b c d : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (big : 0.9895 ≤ a+b+c+d) :
    L (a+d) + L (b+d) + L (c+d) ≤
      L (b+c+d) + L (a+c+d) + L (a+b+d) + L d := by
  by_cases h : 0.0405 ≤ a+d
  · exact triangle_aux a b c d hb hc h
  by_cases g : 0.0405 ≤ b+d
  · have t := triangle_aux b a c d ha hc g
    rw [add_comm b a] at t
    linarith
  have t := triangle_aux c a b d ha hb (by linarith)
  rw [add_comm c b, add_comm c a] at t
  linarith

theorem matched (e f overlap charged : ℚ)
    (ea : 0 < L e) (fa : 0 < L f) (large : 0.105 ≤ overlap)
    (incidence : overlap ≤ charged+e+f) : L e + L f ≤ charged := by
  linarith [active ea, active fa]

theorem different_sides (a e f overlap : ℚ)
    (small : a ≤ 0.0972) (ea : 0 < L e) (fa : 0 < L f)
    (incidence : overlap ≤ a+e+f) (sep : overlap = 0 ∨ 0.234 ≤ overlap) :
    overlap = 0 := by
  rcases sep with h|h
  · exact h
  · linarith [active ea, active fa]

/-- For a crossing set, x = μ(E ∩ Z ∩ A), y = μ(E ∩ B ∩ Z),
z = μ(E ∖ (Z ∪ A)), and u,v are the masses missed by B'C and B'D. -/
theorem one_center (x y z u v : ℚ) (hy : 0 ≤ y) (ux : x ≤ u) (vx : x ≤ v)
    (m : 0.486 ≤ u+v) (c : 0.486 ≤ u+z) (d : 0.486 ≤ v+z) :
    max (L (x+y)) (L z) + L u + L v ≤ max (L x) (L z) + L (u+y) + L (v+y) := by
  have key (a : ℚ) (ha : x ≤ a) : L (x+y) + L a ≤ L x + L (a+y) := by
    rcases le_or_gt (L (x+y)) 0 with h|h
    · linarith [antitone ha, nonneg (a+y)]
    · linarith [active h, ramp x, lipschitz (x := a) (y := a+y) hy le_rfl]
  by_cases hu : u < 0.0405
  · rw [zero (x:=v) (by linarith), zero (x:=z) (by linarith),
        max_eq_left (nonneg (x+y)), max_eq_left (nonneg x)]
    linarith [key u ux, nonneg (v+y)]
  by_cases hv : v < 0.0405
  · rw [zero (x:=u) (by linarith), zero (x:=z) (by linarith),
        max_eq_left (nonneg (x+y)), max_eq_left (nonneg x)]
    linarith [key v vx, nonneg (u+y)]
  rw [zero (x:=u) (by linarith), zero (x:=v) (by linarith)]
  linarith [max_le_max (antitone (show x ≤ x+y by linarith)) (le_refl (L z)),
    nonneg (u+y), nonneg (v+y)]

theorem convex (x y z : ℚ) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    L (x+y) + L (x+z) ≤ L x + L (x+y+z) := by
  rcases le_or_gt (L (x+y)) 0 with h | h
  · linarith [antitone (show x ≤ x+z by linarith), nonneg (x+y+z)]
  rcases le_or_gt (L (x+z)) 0 with k | k
  · linarith [antitone (show x ≤ x+y by linarith), nonneg (x+y+z)]
  linarith [active h, active k, ramp x, ramp (x+y+z)]

/-- The two clauses at A, ABC use respectively (a,d+e+f) and (a+b+c,d).
Here e,f are the primed b,c of §A.4. -/
theorem same_center (a b c d e f : ℚ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) (hf : 0 ≤ f) :
    max (L (a+b)) (L (d+f)) + max (L (a+c)) (L (d+e)) ≤
    max (L a) (L (d+e+f)) + max (L (a+b+c)) (L d) := by
  have a1 := le_max_left (L a) (L (d+e+f))
  have a2 := le_max_right (L a) (L (d+e+f))
  have b1 := le_max_left (L (a+b+c)) (L d)
  have b2 := le_max_right (L (a+b+c)) (L d)
  rcases max_choice (L (a+b)) (L (d+f)) with h|h <;>
    rcases max_choice (L (a+c)) (L (d+e)) with k|k <;> rw [h, k]
  · exact (convex a b c hb hc).trans (add_le_add a1 b1)
  · exact add_le_add ((antitone (by linarith : a ≤ a+b)).trans a1)
      ((antitone (by linarith : d ≤ d+e)).trans b2)
  · linarith [antitone (by linarith : d ≤ d+f), antitone (by linarith : a ≤ a+c)]
  · linarith [convex d e f he hf]

theorem same_positive (a b c d e f x : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (left : 0.486 ≤ a+b+c+x) (right : 0.486 ≤ d+e+f+x)
    (miss : a+d ≤ x) (pos : 0 < L x) :
    max (L (a+b)) (L (d+f)) + max (L (a+c)) (L (d+e)) + L x ≤
    L a + L d + L (x+b+e) + L (x+c+f) := by
  have ax := active pos
  have u := nonneg (x+b+e)
  have v := nonneg (x+c+f)
  have g := ramp a
  have h := ramp d
  have weak (p q : ℚ) (hp : 0 ≤ p) (hq : 0 ≤ q) (off : L p ≤ 0 ∨ L q ≤ 0) :
      L p + L q + L x ≤ L a + L d + L (x+b+e) + L (x+c+f) := by
    have hh := antitone hp
    have hk := antitone hq
    have h0 : L 0 = 0.0405 := by norm_num [L]
    rcases off with off|off <;> linarith
  rcases max_choice (L (a+b)) (L (d+f)) with j|j <;>
    rcases max_choice (L (a+c)) (L (d+e)) with k|k <;> rw [j, k]
  · apply weak _ _ (by linarith) (by linarith)
    by_cases lt : 0.0405 ≤ a+b
    · exact Or.inl (zero lt).le
    · exact Or.inr (zero (by linarith)).le
  · by_cases off : L (a+b) ≤ 0 ∨ L (d+e) ≤ 0
    · exact weak _ _ (by linarith) (by linarith) off
    push Not at off
    linarith [active off.1, active off.2, ramp (x+b+e)]
  · by_cases off : L (d+f) ≤ 0 ∨ L (a+c) ≤ 0
    · exact weak _ _ (by linarith) (by linarith) off
    push Not at off
    linarith [active off.1, active off.2, ramp (x+c+f)]
  · apply weak _ _ (by linarith) (by linarith)
    by_cases lt : 0.0405 ≤ d+f
    · exact Or.inl (zero lt).le
    · exact Or.inr (zero (by linarith)).le

/-- Two different directions. The three allowances come respectively from
the disjoint cells, from the two clauses at Z, and from the two clauses at W. -/
theorem different_centers (ε excess ordinary vZ vW flags : ℚ)
    (hne : 0 ≤ ε) (cost : 2*ε-2*0.0105 ≤ excess)
    (cap : 2*0.0057+0.4*(ordinary+vZ+vW) ≤ 0.141) (pos : 0 ≤ flags)
    (small : ε < 0.084 → ∃ r s p q a b c d er es ep eq : ℚ,
        er+es+ep+eq ≤ ε ∧
        0.0405-er ≤ r ∧ 0.0405-es ≤ s ∧
        ordinary ≤ p+q+ep+eq ∧ vZ ≤ a+b+ε ∧ vW ≤ c+d+ε ∧
        0.4*(r+s+p+q+a+b+c+d) ≤ flags) :
    2*0.0057+0.4*(ordinary+vZ+vW) ≤ flags+excess := by
  by_cases h : ε < 0.084
  · obtain ⟨r,s,p,q,a,b,c,d,er,es,ep,eq,t,u,v,x,y,z,w⟩ := small h
    linarith
  · linarith

/-- Denominator calculation for one ramp and for 10^4 n times an entry.
A correction is an arbitrary finite sum of such terms with the optional θ. -/
def Cleared (n : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, 10000*n*x = z

theorem clear_size (n k : ℕ) (hn : n ≠ 0) : Cleared n (4*k/n) := by
  refine ⟨40000*(k : ℤ), ?_⟩
  push_cast
  rw [← mul_div_assoc, div_eq_iff (by exact_mod_cast hn : (n:ℚ) ≠ 0)]
  ring

theorem clear_ramp (n k : ℕ) (hn : n ≠ 0) : Cleared n (0.4*L (4*k/n)) := by
  by_cases h : 0.0405 ≤ (4:ℚ)*k/n
  · refine ⟨0, ?_⟩
    simp [zero h]
  refine ⟨162*(n:ℤ)-16000*(k:ℤ), ?_⟩
  rw [L, max_eq_right (by linarith)]
  push_cast
  have div : 10000*(n:ℚ)*(4*k/n) = 40000*k := by
    rw [← mul_div_assoc, div_eq_iff (by exact_mod_cast hn : (n:ℚ) ≠ 0)]
    ring
  linarith

theorem clear_sum {α : Type} (n : ℕ) (x : ℚ) (k : α → ℚ) (I : Finset α)
    (hx : Cleared n x) (hk : ∀ i, Cleared n (k i)) : Cleared n (x - ∑ i ∈ I, k i) := by
  obtain ⟨a, ha⟩ := hx
  choose b hb using hk
  refine ⟨a - ∑ i ∈ I, b i, ?_⟩
  rw [mul_sub, ha, mul_sum]
  simp [hb]

end FP.Binary

