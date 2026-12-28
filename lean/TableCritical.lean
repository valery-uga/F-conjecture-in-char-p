import TableResidualDescent

/-! In a minimal violation every label in a union of two parts has
strictly smaller marginal height there than on the singleton. -/
namespace FP.Table.Residual
open Uniform Ties Finset
variable {α : Type} [Fintype α] [DecidableEq α]
variable {e : Metric α} {t : Metric.Correction α} {X Y : Mask α}

def Critical (h : Mask α → ℤ) (M : ℤ) (U : Mask α) :=
  ∀ i, U i → h U < h (minus U (mask {i})) + M

omit [DecidableEq α] in
theorem cap (e : Metric α) (t : Metric.Correction α) (U : Mask α) :
    e.h t U ≤ t.M * (countLabels U : ℤ) :=
  (sub_le_self _ (t.lo U)).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast e.bound U) t.positive.le)

theorem one_drop (sq : ∀ U, Loop.Global.Squares (e.h t) U)
    (emp : e.h t (fun _ => false) = 0) {i : α} (hi : X i) :
    e.h t X ≤ e.h t (minus X (mask {i})) + t.M := by
  have u : join (minus X (mask {i})) (mask {i}) = X := by
    funext j
    by_cases h : j = i
    · subst j; simp [join,minus,mask,hi]
    simp [join,minus,mask,h]
  have m : meet (minus X (mask {i})) (mask {i}) = (fun _ => false) := by
    funext j; by_cases h : j = i <;> simp [meet,minus,mask,h]
  have hh := Loop.Global.two_parts _ sq (minus X (mask {i})) (mask {i})
  have cc := cap e t (mask {i})
  rw [u,m,emp] at hh
  simp [mask_count] at cc
  omega

theorem strict_drop (sq : ∀ U, Loop.Global.Squares (e.h t) U)
    (emp : e.h t (fun _ => false) = 0)
    (ap : Apart X Y) (ht : Tight (e.h t) X Y) {i : α} (hi : X i) :
    e.h t (join X Y) < e.h t (minus (join X Y) (mask {i})) + t.M := by
  have hs : sub (minus X (mask {i})) X := fun j hj => ((Bool.and_eq_true _ _).mp hj).1
  have hn : minus X (mask {i}) ≠ X := by
    intro hh
    have := congrFun hh i
    simp [minus,mask,hi] at this
  have hy : Y i = false := by simpa using ap i hi
  have ee : minus (join X Y) (mask {i}) = join (minus X (mask {i})) Y := by
    funext j
    by_cases h : j = i
    · subst j; simp [minus,join,mask,hy]
    simp [minus,join,mask,h]
  rw [ee]
  have := ht _ hs hn
  have := one_drop sq emp hi
  omega

theorem critical (sq : ∀ U, Loop.Global.Squares (e.h t) U)
    (emp : e.h t (fun _ => false) = 0)
    (ap : Apart X Y) (ht : Tight (e.h t) X Y) (ht' : Tight (e.h t) Y X) :
    Critical (e.h t) t.M (join X Y) := by
  intro i hi
  rcases (Bool.or_eq_true _ _).mp hi with hx|hy
  · exact strict_drop sq emp ap ht hx
  · rw [show join X Y = join Y X by funext j; simp [join,Bool.or_comm]]
    exact strict_drop sq emp (apart_symm ap) ht' hy

theorem nonzero (ord : e.Ordinary X) (live : Live X) (cr : Critical (e.h t) t.M X) :
    t.g X ≠ 0 := by
  obtain ⟨i,hi⟩ := live
  have cnt : countLabels (minus X (mask {i})) + countLabels (mask {i}) = countLabels X := by
    simp only [countLabels,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h : j = i
    · subst j; simp [mask,minus,hi]
    simp [mask,minus,h]
  rw [mask_count,card_singleton] at cnt
  have lt := cr i hi
  have cc := cap e t (minus X (mask {i}))
  intro hz
  conv_lhs at lt => rw [Metric.h,ord,hz,←cnt,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  omega

end FP.Table.Residual
