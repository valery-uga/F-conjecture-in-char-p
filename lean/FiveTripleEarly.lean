import FiveTripleRaw
import FiveTripleRows
import FiveTripleBits

/-! The signed third-centre search for k < 24 is closed in Lean, using
only the first-pair nonempty flags and the six strict distance tests. -/
namespace FP.Five.Test.Triple.Packed
open FP.Five.Order FP.Five.Verify Centers

private theorem pack_lt (f : ℕ → Bool) (m : ℕ) : pack f m < 2^m := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    rw [pack]
    apply Nat.or_lt_two_pow
    · rw [pow_succ]; omega
    · rw [pow_succ]; split <;> omega

private theorem early_eq (i : Early) (q : G) : earlyMask i q = word (embed i) q := by
  have h : set (earlyMask i q) = set (word (embed i) q) := by
    rw [word_set]
    exact early i q false
  have s := set_eq h
  have x : earlyMask i q < 2^40 := Nat.mod_lt _ (by decide)
  have y : word (embed i) q < 2^40 := pack_lt _ _
  rwa [Nat.mod_eq_of_lt x,Nat.mod_eq_of_lt y] at s

private theorem stripe_data (x : ℕ) (r : ℤ) (hx : x < 2^40) (hr : 14029 ≤ r ∧ r ≤ 28098)
    {l n : ℕ} (hl : l < n) :
    set (digit (stripe n (x+r.toNat*2^40)) l) = set x ∧
    (offset (stripe n (x+r.toNat*2^40)) l : ℤ) = r := by
  unfold offset
  rw [at_stripe hl (by omega)]
  constructor
  · ext v
    change (x+r.toNat*2^40).testBit v.val = true ↔ x.testBit v.val = true
    have g := Nat.testBit_mod_two_pow (x+r.toNat*2^40) 40 v.val
    rw [decide_eq_true v.isLt,Bool.true_and,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hx] at g
    rw [g]
  · rw [Nat.shiftRight_eq_div_pow]
    omega

private theorem no_crossing {n X Y Z l x y z : ℕ} {a b e : ℤ}
    (t : marked n X Y Z) (hl : l < n)
    (hx : set (digit X l) = set x) (hy : set (digit Y l) = set y)
    (hz : set (digit Z l) = set z)
    (ha : (offset X l : ℤ) = a) (hb : (offset Y l : ℤ) = b) (he : (offset Z l : ℤ) = e)
    (xy : a+b+Raw.nearPrice x y > a+b+e+rawWeight (x ^^^ y ^^^ z))
    (xz : a+e+Raw.nearPrice x z > a+b+e+rawWeight (x ^^^ y ^^^ z))
    (yz : b+e+Raw.nearPrice y z > a+b+e+rawWeight (x ^^^ y ^^^ z)) : False := by
  apply no_close t hl
  simp only [Close,bxor,← raw_eq,xor_set,hx,hy,hz,ha,hb,he]
  simp only [Raw.nearPrice,← raw_eq,xor_set] at xy xz yz
  omega

theorem impossible (i j k : I) (ij : i ≤ j) (jk : j ≤ k) (hk : k.val < 24)
    (q r : G) (b : Bool) :
    let x := rep i
    let y := word j q
    let z := flip b (word k r)
    let a := radius i
    let d := radius j
    let e := radius k
    let u := rawWeight (x ^^^ y ^^^ z)
    Raw.Cross x y → e+u < Raw.nearPrice x y → d+u < Raw.nearPrice x z →
    a+u < Raw.nearPrice y z → False := by
  intro x y z a d e w cross xy xz yz
  have u : i.val ≤ j.val := ij
  have v : j.val ≤ k.val := jk
  let ii : Early := ⟨i.val,by omega⟩
  let jj : Early := ⟨j.val,by omega⟩
  have c := rows ii jj u q
  have eq : earlyMask jj q = word j q := early_eq jj q
  have tm : marked 1152 (stripe 1152 (col ii)) (stripe 1152 (lane jj q)) template := by
    unfold check at c
    dsimp only at c
    rw [eq,if_neg] at c
    · exact c
    · exact fun h => h.elim cross.1 (fun g => g.elim cross.2.1 (fun l => l.elim cross.2.2.1 cross.2.2.2))
  have hl : index k r b < 1152 := by
    unfold index
    have := r.isLt
    cases b <;> simp <;> omega
  have bx : x < 2^40 := Nat.mod_lt _ (by decide)
  have by' : y < 2^40 := pack_lt _ _
  obtain ⟨px,rx⟩ := stripe_data x a bx (radius_range i) hl
  obtain ⟨py,ry⟩ := stripe_data y d by' (radius_range j) hl
  obtain ⟨pz,rz⟩ := template_correct k hk r b
  rw [lane,eq] at tm
  apply no_crossing tm hl px py pz rx ry rz
  · change a+d+Raw.nearPrice x y > a+d+e+w
    omega
  · change a+e+Raw.nearPrice x z > a+d+e+w
    omega
  · change d+e+Raw.nearPrice y z > a+d+e+w
    omega

theorem coverage (s : Raw.CoverageFrom 24) : Raw.Coverage := by
  intro i j k ij jk _ h q r fq fr b x y z a d e w t u cross xy xz yz
  by_cases small : k.val < 24
  · exact (impossible i j k ij jk small q r b cross xy xz yz).elim
  · exact s i j k ij jk (not_lt.mp small) h q r fq fr b u cross xy xz yz

end FP.Five.Test.Triple.Packed
