import TableSquaresMove
import TableSquaresPageData

/-! Divide a truth table into pages of 2^k entries. Each swap or complement
of coordinates strictly below k acts independently in each page. -/
namespace FP.Table.Sq


theorem page_bit {k i : ℕ} (q x : ℕ) (hi : i < 2^k) :
    (page k q x).testBit i = x.testBit (2^k*q+i) := by
  rw [page,Nat.testBit_and,full_bit hi,Nat.testBit_shiftRight,Bool.and_true]

theorem page_read {k i : ℕ} (q : ℕ) (ps : List ℕ) (hi : i < 2^k) :
    Count.readBits i (ps.map (page k q)) = Count.readBits (2^k*q+i) ps :=
  read_map _ _ _ _ (fun x => page_bit q x hi)

theorem full_hi {k i : ℕ} (hi : 2^k ≤ i) : (full k).testBit i = false := by
  simp [full,Nat.shiftLeft_eq,not_lt.mpr hi]

theorem lane_hi {k a i : ℕ} (ha : a < k) (hi : 2^k ≤ i) :
    (lane k a).testBit i = false := by
  rw [lane,repeat_bit,show a+1+(k-(a+1)) = k from by omega,decide_eq_false (not_lt.mpr hi),
    Bool.false_and]

theorem page_hi {k i : ℕ} (q x : ℕ) (hi : 2^k ≤ i) : (page k q x).testBit i = false := by
  rw [page,Nat.testBit_and,full_hi hi,Bool.and_false]

theorem trans_hi {k a b i : ℕ} (x : ℕ) (ha : a < b) (hb : b < k) (hi : 2^k ≤ i) :
    (trans k x (a,b)).testBit i = false := by
  simp [trans,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,
    lane_hi hb hi,lane_hi (ha.trans hb) hi, full_hi hi]

theorem invert_hi {k a i : ℕ} (x : ℕ) (ha : a < k) (hi : 2^k ≤ i) :
    (invert k x a).testBit i = false := by
  simp [invert,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,
    lane_hi ha hi,full_hi hi]

theorem lo_pow {a i : ℕ} (h : i.testBit a) : 2^a ≤ i := by
  by_contra! h'
  simp [Nat.testBit_lt_two_pow h'] at h

theorem hi_pow {k a i : ℕ} (ha : a < k) (hi : i < 2^k) (h : i.testBit a = false) :
    i + 2^a < 2^k := by
  have ht : (2^k - (i+1)).testBit a := by simp [Nat.testBit_two_pow_sub_succ hi,ha,h]
  have := lo_pow ht
  omega

theorem trans_page {k w q a b : ℕ} (x : ℕ) (hk : k ≤ w) (hq : 2^k*(q+1) ≤ 2^w)
    (ha : a < b) (hb : b < k) :
    page k q (trans w x (a,b)) = trans k (page k q x) (a,b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 2^k
  · have hu : 2^k*q+i < 2^w := by rw [mul_add,mul_one] at hq;omega
    rw [page_bit _ _ hi]
    simp only [trans,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,
      lane_bit (ha.trans hb) hi,lane_bit hb hi,full_bit hi,
      lane_bit ((ha.trans hb).trans_le hk) hu,lane_bit (hb.trans_le hk) hu,full_bit hu,
      Nat.testBit_two_pow_mul_add q hi,if_pos (ha.trans hb),if_pos hb,
      Nat.testBit_shiftLeft,Nat.testBit_shiftRight,page_bit q x hi]
    cases h₁ : i.testBit a <;> cases h₂ : i.testBit b <;> simp
    · have hl := lo_pow h₂
      have he : 2^b-2^a ≤ i := (Nat.sub_le _ _).trans hl
      simp only [decide_eq_true ((hl.trans (Nat.le_add_left i (2^k*q))).trans
        (Nat.le_add_right _ (2^a))),decide_eq_true (hl.trans (Nat.le_add_right _ (2^a))),
        Bool.true_and,page_bit q x ((Nat.sub_le _ _).trans_lt hi),Nat.add_sub_assoc he]
    · have hu' := hi_pow hb hi h₂
      have he := Nat.add_le_add_right (Nat.sub_le (2^b) (2^a)) i
      rw [page_bit _ _ (he.trans_lt (by rwa [add_comm])),add_left_comm]
  rw [page_hi _ _ (le_of_not_gt hi),trans_hi _ ha hb (le_of_not_gt hi)]

theorem invert_page {k w q a : ℕ} (x : ℕ) (hk : k ≤ w) (hq : 2^k*(q+1) ≤ 2^w)
    (ha : a < k) :
    page k q (invert w x a) = invert k (page k q x) a := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 2^k
  · have hu : 2^k*q+i < 2^w := by rw [mul_add,mul_one] at hq;omega
    rw [page_bit _ _ hi]
    simp only [invert,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,
      lane_bit ha hi,full_bit hi,lane_bit (ha.trans_le hk) hu,full_bit hu,
      Nat.testBit_two_pow_mul_add q hi,if_pos ha,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
    cases h₁ : i.testBit a <;> simp
    · have he := hi_pow ha hi h₁
      rw [add_comm i] at he
      rw [page_bit _ _ he,add_left_comm]
    · have hl := lo_pow h₁
      simp only [decide_eq_true (hl.trans (Nat.le_add_left i (2^k*q))),decide_eq_true hl,
        Bool.true_and,page_bit q x ((Nat.sub_le _ _).trans_lt hi),Nat.add_sub_assoc hl]
  rw [page_hi _ _ (le_of_not_gt hi),invert_hi _ ha (le_of_not_gt hi)]


theorem wire_page {k w q : ℕ} (x : ℕ) (hk : k ≤ w) (hq : 2^k*(q+1) ≤ 2^w)
    (ops : List (ℕ × ℕ)) (ho : valid k ops) :
    page k q (wire w x ops) = wire k (page k q x) ops := by
  induction ops generalizing x with
  | nil => rfl
  | cons t ts ih =>
    have hv : (t.1 < t.2 ∧ t.2 < k) ∧ valid k ts := by
      simpa only [valid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] using ho
    change page k q (wire w (trans w x t) ts) = wire k (trans k (page k q x) t) ts
    rw [ih _ hv.2,trans_page x hk hq hv.1.1 hv.1.2]

theorem wire_hi {w i : ℕ} (x : ℕ) (hi : 2^w ≤ i) (hx : x.testBit i = false)
    (ops : List (ℕ × ℕ)) (ho : valid w ops) :
    (wire w x ops).testBit i = false := by
  induction ops generalizing x with
  | nil => exact hx
  | cons t ts ih =>
    have hv : (t.1 < t.2 ∧ t.2 < w) ∧ valid w ts := by
      simpa only [valid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] using ho
    exact ih _ (trans_hi x hv.1.1 hv.1.2 hi) hv.2

theorem flips_page {k w q : ℕ} (x : ℕ) (hk : k ≤ w) (hq : 2^k*(q+1) ≤ 2^w)
    (ops : List ℕ) (ho : ∀ i ∈ ops, i < k) :
    page k q (ops.foldl (invert w) x) = ops.foldl (invert k) (page k q x) := by
  induction ops generalizing x with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldl_cons,ih _ (fun i hi => ho i (List.mem_cons_of_mem _ hi)),List.foldl_cons,
      invert_page x hk hq (ho t (by simp))]

theorem four_pages {x y : ℕ} (hx : ∀ i, 2^28 ≤ i → x.testBit i = false)
    (hy : ∀ i, 2^28 ≤ i → y.testBit i = false)
    (ht : ∀ q < 4, page 26 q x = page 26 q y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : 2^28 ≤ i
  · rw [hx _ hi,hy _ hi]
  let q := i / 2^26
  let r := i % 2^26
  have hq : q < 4 := by unfold q;omega
  have hr : r < 2^26 := Nat.mod_lt i (by decide)
  have he : 2^26*q+r = i := by rw [add_comm];exact Nat.mod_add_div i (2^26)
  rw [←he,←page_bit q x hr,←page_bit q y hr,ht q hq]

theorem map_four_pages (ps : List ℕ) (hl : ps.length = 8)
    (hb : ps.all fun x => (x >>> (2^28)) == 0)
    (f : ℕ → ℕ) (hf : ∀ x i, 2^28 ≤ i → x.testBit i = false → (f x).testBit i = false)
    (ht : ∀ i q, i < 8 → q < 4 →
      page 26 q (f (ps[i]?.getD 0)) = page 26 q (ps[i]?.getD 0)) :
    ps.map f = ps := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  rw [List.getElem_map]
  have hz := List.all_eq_true.mp hb ps[i] (List.getElem_mem h₂)
  have hy (j : ℕ) (hj : 2^28 ≤ j) : ps[i].testBit j = false := by
    have h : (ps[i] >>> (2^28)).testBit (j-2^28) = false := by
      rw [eq_of_beq hz,Nat.zero_testBit]
    rwa [Nat.testBit_shiftRight,Nat.add_sub_of_le hj] at h
  apply four_pages (fun j hj => hf ps[i] j hj (hy j hj)) hy
  intro q hq
  simpa only [List.getElem?_eq_getElem h₂,Option.getD_some] using ht i q (by omega) hq

theorem map_wire (ps : List ℕ) (hl : ps.length = 8)
    (hb : ps.all fun x => (x >>> (2^28)) == 0)
    (front low : List (ℕ × ℕ)) (hv : valid 28 (front ++ low)) (hlow : valid 26 low)
    (ht : ∀ i q, i < 8 → q < 4 →
      wire 26 (page 26 q (wire 28 (ps[i]?.getD 0) front)) low =
        page 26 q (ps[i]?.getD 0)) :
    ps.map (fun x => wire 28 x (front ++ low)) = ps := by
  apply map_four_pages ps hl hb _ (fun x _ hi hx => wire_hi x hi hx _ hv)
  intro i q hi hq
  have he (x : ℕ) : wire 28 x (front ++ low) = wire 28 (wire 28 x front) low :=
    List.foldl_append
  rw [he,wire_page _ (by decide : 26 ≤ 28) (by omega) low hlow]
  exact ht i q hi hq

theorem fastTrans_eq {w a b : ℕ} (x : ℕ) (ha : a < b) (hb : b < w)
    (hx : ∀ i, 2^w ≤ i → x.testBit i = false) :
    fastTrans w x (a,b) = trans w x (a,b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 2^w
  · simp only [fastTrans,trans,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,full_bit hi]
    cases (lane w a).testBit i <;> cases (lane w b).testBit i <;> cases x.testBit i <;> simp
  · have he := le_of_not_gt hi
    simp [fastTrans,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,trans_hi _ ha hb he,
      lane_hi (ha.trans hb) he,lane_hi hb he,hx i he]

theorem fastWire_eq {w : ℕ} (x : ℕ) (ops : List (ℕ × ℕ)) (ho : valid w ops)
    (hx : ∀ i, 2^w ≤ i → x.testBit i = false) :
    fastWire w x ops = wire w x ops := by
  induction ops generalizing x with
  | nil => rfl
  | cons t ts ih =>
    have hv : (t.1 < t.2 ∧ t.2 < w) ∧ valid w ts := by
      simpa only [valid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] using ho
    change fastWire w (fastTrans w x t) ts = wire w (trans w x t) ts
    rw [fastTrans_eq x hv.1.1 hv.1.2 hx]
    exact ih _ hv.2 (fun _ hi => trans_hi x hv.1.1 hv.1.2 hi)

end FP.Table.Sq
