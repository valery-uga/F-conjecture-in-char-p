import FiveTripleMatrix
import FiveTripleEarly

namespace FP.Five.Test.Triple.Matrix
open FP.Five.Order FP.Five.Verify Centers

private theorem high_slab (x n i : ℕ) (hi : n ≤ i) : digit (slab x 0 n) i = 0 := by
  rw [slab,Order.band]
  have f : stripe n (2^56-1) = stripe n 1 * (2^56-1) := by
    unfold stripe
    rw [Nat.one_mul,Nat.mul_comm]
  have b (j : ℕ) (_ : j<i+1) : digit (stripe n 1) j ≤ 1 := by
    by_cases t : j<n
    · rw [at_stripe t (by decide)]
    · rw [stripe_high (not_lt.mp t)]; decide
  rw [f,scale b (by decide) (Nat.lt_succ_self i),stripe_high hi,zero_mul,Nat.and_zero]

theorem stack_at (n : ℕ) (f : G → ℕ) (q : G) (j : ℕ) (hj : j<n) :
    digit (stack n f 24) (q.val*n+j) = digit (f q) j := by
  have t (m : ℕ) (hm : m ≤ 24) (l : 24 ≤ q.val + m) :
      digit (stack n f m) ((q.val+m-24)*n+j) = digit (f q) j := by
    induction m with
    | zero => have := q.isLt; omega
    | succ m ih =>
      rw [stack,dor,dleft]
      by_cases b : 24 ≤ q.val+m
      · have g : q.val + (m+1) - 24 = q.val+m-24+1 := by omega
        rw [g,Nat.succ_mul,high_slab _ _ _ (by omega),Nat.zero_or,if_pos (by omega),
          show (q.val+m-24)*n+n+j-n = (q.val+m-24)*n+j by omega]
        exact ih (by omega) b
      · have g : q.val + (m+1)-24 = 0 := by omega
        have d : Fin.ofNat 24 (23-m) = q := by
          apply Fin.ext
          change (23-m)%24 = _
          omega
        rw [g,zero_mul,zero_add,d,if_neg (not_le.mpr hj),Nat.or_zero,slab_at _ _ _ hj,Nat.add_zero]
  simpa using t 24 le_rfl (by omega)

theorem get_data (i : I) (hi : i.val < 43) (q : G) :
    set (get i.val q) = set (word i q) ∧
    ((get i.val q >>> 40 : ℕ) : ℤ) = radius i := by
  exact Batch.correct i (Nat.zero_le _) (by omega) q false (template0 q false)

private theorem first_get (i : I) (hi : i.val < 43) :
    set (get i.val 0) = set (rep i) := by
  rw [(get_data i hi 0).1,word_set,orbit]
  ext v
  change act 0 v ∈ set (rep i) ↔ _
  rw [one_action]

private theorem pack_lt (f : ℕ → Bool) (m : ℕ) : pack f m < 2^m := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    rw [pack]
    apply Nat.or_lt_two_pow
    · rw [pow_succ]; omega
    · rw [pow_succ]; split <;> omega

theorem first_word (i : I) (hi : i.val < 43) :
    get i.val 0 % 2^40 = rep i := by
  have f := set_eq (first_get i hi)
  exact f.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)))

theorem other_word (j : I) (hj : j.val < 43) (q : G) :
    get j.val q % 2^40 = word j q :=
  (set_eq (get_data j hj q).1).trans (Nat.mod_eq_of_lt (pack_lt _ _))

theorem excluded {u n : ℕ} (i j k : I)
    (hi : i.val < 43) (hj : j.val < 43) (lk : u ≤ k.val) (hk : k.val < u+n)
    (q r : G) (b : Bool) (t : Batch.template (table u n) u n r b)
    (g : grid u n i.val j.val) :
    let x := rep i
    let y := word j q
    let z := flip b (word k r)
    let w := rawWeight (x ^^^ y ^^^ z)
    Raw.Cross x y → radius k+w < Raw.nearPrice x y → radius j+w < Raw.nearPrice x z →
    radius i+w < Raw.nearPrice y z → False := by
  intro x y z w cross xy xz yz
  let v := k.val-u+Batch.shift n r b
  have hv : v < 48*n := by
    have m : r.val*2+b.toNat+1 ≤ 48 := by have := r.isLt; cases b <;> simp <;> omega
    have e := Nat.mul_le_mul_left n m
    rw [Nat.mul_succ,Nat.mul_comm n 48] at e
    unfold v Batch.shift
    omega
  let l := q.val*(48*n)+v
  have hl : l < 24*(48*n) := by
    have e := Nat.mul_le_mul_right (48*n) q.isLt
    rw [Nat.succ_mul] at e
    unfold l
    omega
  have ax : digit (stripe (24*(48*n)) (get i.val 0)) l = get i.val 0 :=
    at_stripe hl (digit_lt _ _)
  have ay : digit (stack (48*n) (arm (48*n) i.val j.val) 24) l = get j.val q := by
    unfold l
    rw [stack_at _ _ _ _ hv,arm,first_word i hi,other_word j hj q]
    rw [if_neg,at_stripe hv (show get j.val q < 2^56 from digit_lt _ _)]
    exact fun h => h.elim cross.1 (fun f => f.elim cross.2.1 (fun d => d.elim cross.2.2.1 cross.2.2.2))
  have az : digit (stack (48*n) (fun _ => table u n) 24) l = digit (table u n) v :=
    stack_at _ _ q _ hv
  have hx := first_get i hi
  have hy := get_data j hj q
  have hz : set (digit (table u n) v) = set z ∧ (offset (table u n) v : ℤ) = radius k :=
    Batch.correct k lk hk r b t
  have rx := (get_data i hi 0).2
  apply Packed.no_close g hl
  simp only [Packed.Close,bxor,← raw_eq,xor_set,offset,ax,ay,az,hx,hy.1,hz.1,rx,hy.2]
  have rz : ((digit (table u n) v >>> 40 : ℕ) : ℤ) = radius k := hz.2
  rw [rz]
  unfold w at xy xz yz
  simp only [Raw.nearPrice,← raw_eq,xor_set] at xy xz yz
  unfold x y at xy xz yz
  omega

end FP.Five.Test.Triple.Matrix
