import compiled.FiveSweepTables
import compiled.FiveBucket

/-! Correctness of the integer scan, with the result of the evaluation
left as an explicit argument. No numerical evaluation is trusted here. -/
namespace FP.Five.Sweep
open FP.Five.Test.Triple Centers
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

private theorem each {α : Type} {xs : Array α} {p : α → Bool} {x : α}
    (h : xs.all p) (t : x ∈ xs) : p x := by
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp t
  exact Array.all_eq_true.mp h i hi

private theorem nonneg (x : ℕ) : 0 ≤ rawWeight x := by
  unfold rawWeight
  apply Finset.sum_nonneg
  intro v _
  have := positive v
  split <;> omega

private theorem price_steps (x : ℕ) :
    low x ≤ rawWeight x ∧ low x + mid x ≤ rawWeight x := by
  have m : 0 ≤ mid x := by
    rw [mid,w1,at_array _ _ _ (Nat.mod_lt _ (by decide))]
    exact nonneg _
  have t : 0 ≤ top x := by
    rw [top,w2,at_array _ _ _ (Nat.mod_lt _ (by decide))]
    exact nonneg _
  rw [← price_eq,price]
  omega

private theorem known_row {x y : ℕ} {t : ℤ} (f : found x y t) :
    ∃ l : Book.Row, Book.fst l = x ∧ Book.snd l = y ∧ Book.limit l ≤ t := by
  obtain ⟨r,hr,e⟩ := List.any_eq_true.mp f
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
  exact ⟨i,e.1.1,e.1.2,e.2⟩

private theorem candidate_sound (x y : ℕ) (j k : I) (r : G) (a b : ℤ) (s : Bool)
    (jk : j ≤ k) (hk : 43 ≤ k.val) :
    let z := flip s (word k r)
    let u := rawWeight (x ^^^ y ^^^ z)
    let t := a+b+radius k+u
    let budget := 56211 - (a+b+lo (band k))
    t < 56212 → radius k+u < Raw.nearPrice x y → b+u < Raw.nearPrice x z →
    a+u < Raw.nearPrice y z →
    candidate x y j.val a b (near (x ^^^ y)) s (flip s (x ^^^ y)) budget
      (packCell k.val (word k r)) →
    ∃ l : Book.Row, Book.fst l = x ∧ Book.snd l = y ∧ Book.limit l ≤ t := by
  intro z u t budget lt xy xz yz h
  let f := flip s (x ^^^ y) ^^^ word k r
  have eq : rawWeight f = u := by unfold f; rw [flip_xor]
  have pt := price_steps f
  have l : u ≤ budget := by have := lo_bound k; unfold budget; unfold t at lt; omega
  have v : j.val ≤ k.val := jk
  have np (w v : ℕ) : near (w ^^^ v) = Raw.nearPrice w v := by
    rw [near,price_eq,Raw.nearPrice]
  have sum : low f + mid f + top f = u := (price_eq f).trans eq
  dsimp only [candidate] at h
  rw [(unpack_cell k r).1,(unpack_cell k r).2] at h
  have l₁ : ¬ budget < low f := not_lt.mpr (pt.1.trans (eq.le.trans l))
  have l₂ : ¬ budget < low f + mid f := not_lt.mpr (pt.2.trans (eq.le.trans l))
  rw [if_neg l₁,if_neg l₂] at h
  unfold f at sum
  rw [sum,if_neg (not_lt.mpr l),if_neg (by simp [not_lt.mpr v,not_lt.mpr hk]),rad_eq,
    np,np,np,if_neg (not_or.mpr ⟨not_le.mpr lt,not_le.mpr xy⟩),
    if_neg (not_or.mpr ⟨not_le.mpr xz,not_le.mpr yz⟩)] at h
  exact known_row h

private theorem scanned (x y : ℕ) (j k : I) (r : G) (a : ℤ) (s : Bool)
    (ha : 14029 ≤ a) (jk : j ≤ k)
    (lt : a+radius j+radius k+rawWeight (x ^^^ y ^^^ flip s (word k r)) < 56212)
    (q : scan x y j.val a (radius j) (near (x ^^^ y)) s (band k)) :
    candidate x y j.val a (radius j) (near (x ^^^ y)) s (flip s (x ^^^ y))
      (56211 - (a+radius j+lo (band k))) (packCell k.val (word k r)) := by
  let u := 56211-(a+radius j+lo (band k))
  have hp : (band j).val ≤ (band k).val := band_order jk
  have hg : 0 ≤ u := by
    have := lo_bound k
    have := nonneg (x ^^^ y ^^^ flip s (word k r))
    unfold u
    omega
  have hu : u.toNat/1081 < 14 := by
    have p : 14029 ≤ lo (band k) := (show (14029:ℤ) = lo 0 from rfl).le.trans
      (lo_order _ _ (Fin.zero_le _))
    have := lower j
    unfold u
    omega
  have e := hit j k jk r s (x ^^^ y) (a+radius j) lt
  obtain ⟨m,hm,dm,km⟩ := e.2.2.1
  have p : m ∈ keys.getD (u.toNat/1081) #[] :=
    keys_mem _ _ hu hm (by unfold u; omega)
  dsimp only [scan] at q
  rw [group_eq,if_neg (not_lt.mpr hp),if_neg (not_lt.mpr hg)] at q
  have w := each q p
  rw [km] at w
  exact each w (mem k r)

private theorem small (i j : I) (ij : i ≤ j) (t : radius i + 2*radius j < 56212) :
    i.val < 590 ∧ j.val < 3378 := by
  have h : radius 590 = 19314 ∧ radius 3378 = 21428 := by decide +kernel
  have := radius_order i j ij
  have := lower i
  constructor
  · by_contra! p
    have := radius_order 590 i p
    omega
  · by_contra! p
    have := radius_order 3378 j p
    omega

theorem sound (ok : test 590) : Raw.CoverageFrom 43 := by
  intro i j k ij jk hk big q r _ _ s x y z a b e u t lt c xy xz yz
  have g : i.val ≤ j.val := ij
  have range := small i j ij big
  have row := List.all_eq_true.mp ok i.val (List.mem_range.mpr range.1)
  have cell := List.all_eq_true.mp row j.val (List.mem_range.mpr range.2)
  dsimp only [pair] at cell
  rw [if_neg (not_lt.mpr g),rad_eq,rad_eq,if_neg (not_le.mpr big)] at cell
  have w := List.all_eq_true.mp cell q (List.mem_finRange q)
  rw [base_eq,image_eq] at w
  have q₀ : radius j < near (x ^^^ y) := by
    rw [near,price_eq]
    have := radius_order j k jk
    have nn : 0 ≤ u := nonneg _
    change radius k + u < min _ _ at xy
    omega
  dsimp only [query] at w
  rw [if_neg (by exact fun h => h.elim c.1 (fun f => f.elim c.2.1 (fun d => d.elim c.2.2.1 c.2.2.2))),
    if_neg (not_le.mpr q₀)] at w
  have f := List.all_eq_true.mp w (band k) (List.mem_finRange _)
  rw [Bool.and_eq_true] at f
  apply candidate_sound x y j k r a b s jk hk lt xy xz yz
  apply scanned x y j k r a s (lower i) jk lt
  cases s
  · exact f.1
  · exact f.2

end FP.Five.Sweep
