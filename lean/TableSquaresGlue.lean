import TableSquaresPages

/-! Reassembling the page computations and complement action.
The top two label coordinates encode exactly the page number. -/
namespace FP.Table.Sq

def jump (a q r : ℕ) : Bool :=
  if q.testBit a then decide (r + 2^a = q)
  else decide (q + 2^a = r)

theorem inside {i k q : ℕ} (hi : i < 2^k) (hq : q < 4) :
    2^k*q+i < 2^(k+2) := by
  have ht := Nat.mul_le_mul_left (2^k) (show q+1 ≤ 2^2 by omega)
  rw [mul_add,mul_one,←pow_add] at ht
  exact (Nat.add_lt_add_left hi _).trans_le ht

theorem invert_upper_page (k a q r x : ℕ) (ha : a < 2) (hq : q < 4)
    (hj : jump a q r) : page k q (invert (k+2) x (k+a)) = page k r x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 2^k
  · have hu := inside hi hq
    rw [page_bit _ _ hi,page_bit _ _ hi]
    simp only [invert,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,
      lane_bit (Nat.add_lt_add_left ha k) hu,full_bit hu,Nat.testBit_two_pow_mul_add q hi,
      if_neg (not_lt.mpr (Nat.le_add_right k a)),Nat.add_sub_cancel_left,
      Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
    cases hb : q.testBit a <;> simp [jump,hb] at hj ⊢
    · have he : 2^k*q + 2^(k+a) = 2^k*r := by rw [pow_add,←mul_add,hj]
      rw [add_left_comm,←add_assoc,he]
    · have he : 2^k*r + 2^(k+a) = 2^k*q := by rw [pow_add,←mul_add,hj]
      rw [←he,add_right_comm,decide_eq_true (Nat.le_add_left _ _),Bool.true_and,
        Nat.add_sub_cancel]
  · rw [page_hi _ _ (le_of_not_gt hi),page_hi _ _ (le_of_not_gt hi)]

def jumpHigh (q : ℕ) := if q < 2 then q+2 else q-2

theorem bar_page (k x q : ℕ) (hq : q < 4) :
    page k q (bar (k+2) x) = bar k (page k (3-q) x) := by
  have h : ∀ q : Fin 4, jumpHigh q < 4 ∧ jump 1 q (jumpHigh q) ∧
      jump 0 (jumpHigh q) (3-q.val) := by decide +kernel
  obtain ⟨hl,h₂,h₁⟩ := h ⟨q,hq⟩
  change jumpHigh q < 4 at hl
  change jump 1 q (jumpHigh q) = true at h₂
  change jump 0 (jumpHigh q) (3-q) = true at h₁
  have split : List.range (k+2) = List.range k ++ [k,k+1] := by
    rw [List.range_succ,List.range_succ,List.append_assoc];rfl
  rw [bar,split,List.foldl_append]
  simp only [List.foldl_cons,List.foldl_nil]
  have hp := invert_upper_page k 0 (jumpHigh q) (3-q) ((List.range k).foldl (invert (k+2)) x)
    (by decide) hl h₁
  rw [invert_upper_page k 1 q (jumpHigh q) _ (by decide) hq h₂]
  have ht := Nat.mul_le_mul_left (2^k) (show 3-q+1 ≤ 2^2 from by omega)
  rw [←pow_add] at ht
  exact hp.trans (flips_page x (by omega : k ≤ k+2) (q := 3-q) ht
    (List.range k) (fun _ hi => List.mem_range.mp hi))

theorem bar_upper_hi (k x i : ℕ) (hi : 2^(k+1) ≤ i) :
    (bar (k+1) x).testBit i = false := by
  rw [bar,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact invert_hi _ (by omega) hi

theorem map_bar (ps : List ℕ) (hl : ps.length = 8)
    (hb : ps.all fun x => (x >>> (2^28)) == 0)
    (ht : ∀ i q, i < 8 → q < 4 →
      bar 26 (page 26 (3-q) (ps[i]?.getD 0)) = page 26 q (ps[i]?.getD 0)) :
    ps.map (bar 28) = ps := by
  apply map_four_pages ps hl hb _ (fun x i hi _ => bar_upper_hi 27 x i hi)
  intro i q hi hq
  exact (bar_page 26 _ q hq).trans (ht i q hi hq)

def swapPage (q : ℕ) := if q=1 then 2 else if q=2 then 1 else q

theorem trans_upper_page (k q x : ℕ) (hq : q < 4) :
    page k q (trans (k+2) x (k,k+1)) = page k (swapPage q) x := by
  have h : ∀ q : Fin 4,
      if q.val.testBit 0 then
        (if q.val.testBit 1 then swapPage q = q else swapPage q = q.val + 1)
      else (if q.val.testBit 1 then swapPage q + 1 = q else swapPage q = q) := by decide +kernel
  have hs := h ⟨q,hq⟩
  dsimp only at hs
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 2^k
  · have hu := inside hi hq
    have he : 2^(k+1)-2^k = 2^k := by rw [pow_succ];omega
    rw [page_bit _ _ hi,page_bit _ _ hi]
    simp only [trans,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,
      lane_bit (show k < k+2 by omega) hu,lane_bit (show k+1 < k+2 by omega) hu,
      full_bit hu,Nat.testBit_two_pow_mul_add q hi,
      if_neg (lt_irrefl k),if_neg (show ¬ k+1 < k by omega),
      Nat.add_sub_cancel_left,Nat.sub_self,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,he]
    cases hb : q.testBit 0 <;> cases hc : q.testBit 1 <;> simp [hb,hc] at hs ⊢
    · rw [hs]
    · have hh : 2^k*q = 2^k*swapPage q + 2^k := by rw [←mul_add_one,hs]
      rw [hh,add_right_comm,decide_eq_true (Nat.le_add_left _ _),
        Bool.true_and,Nat.add_sub_cancel]
    · rw [hs,mul_add,mul_one,add_left_comm,←add_assoc]
    · rw [hs]
  · rw [page_hi _ _ (le_of_not_gt hi),page_hi _ _ (le_of_not_gt hi)]

theorem map_upper_swap (ps : List ℕ) (hl : ps.length = 8)
    (hb : ps.all fun x => (x >>> (2^28)) == 0)
    (low : List (ℕ × ℕ)) (hv : valid 28 ([(26,27)] ++ low)) (hlow : valid 26 low)
    (ht : ∀ i q, i < 8 → q < 4 →
      wire 26 (page 26 (swapPage q) (ps[i]?.getD 0)) low =
        page 26 q (ps[i]?.getD 0)) :
    ps.map (fun x => wire 28 x ([(26,27)] ++ low)) = ps := by
  apply map_wire ps hl hb [(26,27)] low hv hlow
  intro i q hi hq
  exact (congrArg (fun t => wire 26 t low)
    (trans_upper_page 26 q (ps[i]?.getD 0) hq)).trans (ht i q hi hq)

/-- For the two longest networks, cut each page in half again. Only the
initial swap touches the coordinate indexing the half-page. -/
theorem halves {x y : ℕ} (hx : ∀ i, 2^26 ≤ i → x.testBit i = false)
    (hy : ∀ i, 2^26 ≤ i → y.testBit i = false)
    (ht : ∀ r < 2, page 25 r x = page 25 r y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : 2^26 ≤ i
  · rw [hx _ hi,hy _ hi]
  let q := i / 2^25
  let r := i % 2^25
  have hq : q < 2 := by unfold q;omega
  have hr : r < 2^25 := Nat.mod_lt i (by decide)
  have he : 2^25*q+r = i := by rw [add_comm];exact Nat.mod_add_div i (2^25)
  rw [←he,←page_bit q x hr,←page_bit q y hr,ht q hq]

theorem half_wire (ps : List ℕ) (f : ℕ → ℕ) (mid small : List (ℕ × ℕ))
    (hv : valid 26 (mid ++ small)) (hl : valid 25 small)
    (ht : ∀ i q r, i < 8 → q < 4 → r < 2 →
      fastWire 25 (page 25 r (wire 26 (page 26 (f q) (ps[i]?.getD 0)) mid)) small =
        page 25 r (page 26 q (ps[i]?.getD 0))) :
    ∀ i q, i < 8 → q < 4 →
      wire 26 (page 26 (f q) (ps[i]?.getD 0)) (mid ++ small) =
        page 26 q (ps[i]?.getD 0) := by
  intro i q hi hq
  apply halves (fun _ hu => wire_hi _ hu (page_hi _ _ hu) _ hv) (fun _ hu => page_hi _ _ hu)
  intro r hr
  have he (x : ℕ) : wire 26 x (mid ++ small) = wire 26 (wire 26 x mid) small :=
    List.foldl_append
  rw [he,wire_page _ (by decide : 25 ≤ 26) (by omega) small hl]
  have hh := ht i q r hi hq hr
  rwa [fastWire_eq _ _ hl (fun _ hu => page_hi _ _ hu)] at hh

end FP.Table.Sq
