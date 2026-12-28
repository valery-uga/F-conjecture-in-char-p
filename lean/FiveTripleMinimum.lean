import Centers

/-! A stronger weighted criterion. Minimize the sum of the three side
heights first, then the sum of two centre indices. Moving any side to a
minimizing centre preserves a violation by the pair inequalities and cannot
increase the sum. Hence all three pairs of centres must violate the flag
bound at one and the same threshold, even when their XOR is nonzero. -/
namespace FP.Centers.Cost
open scoped Classical

variable {α β : Type*} [Fintype α] (c : Cost α β)

noncomputable def sideSum (x y : Set α) : ℤ :=
  c.h x + c.h y + c.h (diff x y)

def TightBad (t : ℤ) (x y : Set α) : Prop :=
  c.sideSum x y = t ∧ Bad c.h x y

private theorem total_nonneg (x y : Set α) : 0 ≤ c.sideSum x y := by
  have nn (s : Set α) : 0 ≤ c.h s := by
    obtain ⟨i, hi⟩ := c.attain s
    rw [hi]
    refine add_nonneg (c.radii i) (Finset.sum_nonneg ?_)
    intro a _
    split
    · exact c.nonneg a
    · exact le_rfl
  exact add_nonneg (add_nonneg (nn _) (nn _)) (nn _)

private theorem minimize {x y : Set α} (v : Bad c.h x y) :
    ∃ t : ℤ, (∀ a b, Bad c.h a b → t ≤ c.sideSum a b) ∧
      ∃ a b, c.TightBad t a b := by
  let P (m : ℕ) := ∃ a b, c.TightBad m a b
  have start : ∃ m, P m :=
    ⟨(c.sideSum x y).toNat, x, y, (Int.toNat_of_nonneg (c.total_nonneg x y)).symm, v⟩
  refine ⟨Nat.find start, ?_, Nat.find_spec start⟩
  intro a b bad
  have nn := c.total_nonneg a b
  have := Nat.find_min' start
    (show P (c.sideSum a b).toNat from ⟨a,b,(Int.toNat_of_nonneg nn).symm,bad⟩)
  omega

theorem swap_tight {x y : Set α} {t : ℤ} (v : c.TightBad t x y) :
    c.TightBad t y x := by
  refine ⟨?_,c.swap v.2⟩
  rw [← v.1,sideSum,sideSum,diff_comm y x,add_comm (c.h y)]

private theorem third_tight {x y : Set α} {t : ℤ} (v : c.TightBad t x y) :
    c.TightBad t x (diff x y) := by
  have e : diff x (diff x y) = y := by ext; simp [diff]; tauto
  refine ⟨?_,c.third v.2⟩
  rw [← v.1,sideSum,sideSum,e]
  omega

private theorem same_sum {t : ℤ}
    (low : ∀ a b, Bad c.h a b → t ≤ c.sideSum a b)
    {x y z : Set α} (v : c.TightBad t x y) (vz : Bad c.h z y)
    (drop : c.h z + d c.w x z ≤ c.h x) : c.TightBad t z y := by
  refine ⟨le_antisymm ?_ (low _ _ vz),vz⟩
  have e : diff (diff z y) (diff x y) = diff x z := by
    ext a; simp [diff]; tauto
  have hl := c.lip (diff z y) (diff x y)
  unfold d at hl drop
  rw [e] at hl
  rw [← v.1,sideSum,sideSum]
  omega

private theorem choose_tight (p : c.PairTest) {t : ℤ}
    (low : ∀ a b, Bad c.h a b → t ≤ c.sideSum a b)
    {x y : Set α} (v : c.TightBad t x y) :
    ∃ i, c.h (c.S i) = c.r i ∧ c.TightBad t (c.S i) y ∧
      c.h x = c.r i + d c.w x (c.S i) := by
  obtain ⟨i, ei, vi, di⟩ := c.choose p v.2
  exact ⟨i,ei,c.same_sum low v vi (by rw [ei,di]),di⟩

/-- When the third side has been replaced by a centre, the other two
centres may play exactly the same role. -/
private theorem replace_third (p : c.PairTest) {t : ℤ}
    (low : ∀ a b, Bad c.h a b → t ≤ c.sideSum a b)
    {x y : Set α} (v : c.TightBad t x y) :
    ∃ k, c.h (c.S k) = c.r k ∧ c.TightBad t x (c.S k) ∧
      c.TightBad t y (c.S k) ∧ c.h (diff x y) = c.r k + d c.w (diff x y) (c.S k) := by
  obtain ⟨k,ek,vk,dk⟩ := c.choose_tight p low (c.swap_tight (c.third_tight v))
  refine ⟨k,ek,c.swap_tight vk,?_,dk⟩
  have u := c.swap_tight (c.third_tight (c.swap_tight v))
  rw [diff_comm y x] at u
  have vm := c.move p u.2 (z := c.S k) (by rw [ek,dk])
  exact c.swap_tight (c.same_sum low u vm (by rw [ek,dk]))

theorem mutual_violations (p : c.PairTest) (idx : β → ℕ) {x y : Set α} (v : Bad c.h x y) :
    ∃ i j k, Proper (c.S i) ∧ Proper (c.S j) ∧ Proper (c.S k) ∧
      idx i ≤ idx j ∧ idx j ≤ idx k ∧
      let t := c.r i + c.r j + c.r k + d c.w (diff (c.S i) (c.S j)) (c.S k)
      c.TightBad t (c.S i) (c.S j) ∧ c.TightBad t (c.S i) (c.S k) ∧
        c.TightBad t (c.S j) (c.S k) := by
  obtain ⟨t,low,a,b,ab⟩ := c.minimize v
  obtain ⟨i,ei,vi,_⟩ := c.choose_tight p low ab
  obtain ⟨j,ej,vj,_⟩ := c.choose_tight p low (c.swap_tight vi)
  let P (m : ℕ) := ∃ u w, c.h (c.S u) = c.r u ∧ c.h (c.S w) = c.r w ∧
    c.TightBad t (c.S u) (c.S w) ∧ idx u ≤ idx w ∧ idx u + idx w = m
  have start : ∃ m, P m := by
    rcases le_total (idx i) (idx j) with ij | ji
    · exact ⟨_, i, j, ei, ej, c.swap_tight vj, ij, rfl⟩
    · exact ⟨_, j, i, ej, ei, vj, ji, rfl⟩
  obtain ⟨u,w,eu,ew,vw,uw,eq⟩ := Nat.find_spec start
  obtain ⟨k,ek,vuk,vwk,dk⟩ := c.replace_third p low vw
  have m : Nat.find start ≤ idx u + idx k := by
    apply Nat.find_min' start
    rcases le_total (idx u) (idx k) with uk | ku
    · exact ⟨u,k,eu,ek,vuk,uk,rfl⟩
    · exact ⟨k,u,ek,eu,c.swap_tight vuk,ku,Nat.add_comm _ _⟩
  refine ⟨u,w,k,c.proper vw.2,c.proper (c.swap vw.2),c.proper (c.swap vuk.2),uw,by omega,?_⟩
  have he := vw.1
  rw [sideSum,eu,ew,dk,← add_assoc] at he
  dsimp only
  rw [he]
  exact ⟨vw,vuk,vwk⟩

end FP.Centers.Cost
