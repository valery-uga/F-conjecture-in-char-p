import FiveTestReduced
import FiveTripleMinimum

/-! A smaller sufficient characteristic-five triple scan. At a minimum
counterexample all three choices of the first two sides pass the two
opposite pair bounds. A witness for any one pair suffices. A cheaper
centre for the third side also suffices. -/
namespace FP.Five.Test.Triple
open Centers
variable {x y z : Set V} {a b c t : ℤ}

private theorem orient_sum (a b : Bool) :
    cost.sideSum (orient a x) (orient b y) = cost.sideSum x y := by
  have f : diff xᶜ y = (diff x y)ᶜ := by ext; simp [diff]; tauto
  have g : diff x yᶜ = (diff x y)ᶜ := by ext; simp [diff]; tauto
  have k : diff xᶜ yᶜ = diff x y := by ext; simp [diff]; tauto
  have eq (s : Set V) : cost.h sᶜ = cost.h s := symm s
  cases a <;> cases b <;> simp [Cost.sideSum,orient,f,g,k,eq]

private theorem orient_bad (a b : Bool) :
    cost.TightBad t (orient a x) (orient b y) ↔ cost.TightBad t x y := by
  have eq (u v : Set V) : cost.TightBad t u v ↔
      cost.sideSum u v = t ∧ cost.sideSum u v < flags h u v := Iff.rfl
  rw [eq,eq,orient_sum,orient_flags]

private theorem pull_bad (g : G) :
    cost.TightBad t (pull g x) (pull g y) ↔ cost.TightBad t x y := by
  have eq (u v : Set V) : cost.TightBad t u v ↔
      h u + h v + h (diff u v) = t ∧ h u + h v + h (diff u v) < flags h u v := Iff.rfl
  have e : diff (pull g x) (pull g y) = pull g (diff x y) := rfl
  rw [eq,eq,e,invariant,invariant,invariant,pull_flags]

def Joint (x y z : Set V) (t : ℤ) : Prop :=
  cost.TightBad t x y ∧ cost.TightBad t x z ∧ cost.TightBad t y z

private theorem normalize (i j k : I) (p q r : G) (a b c : Bool)
    (v : Joint (orient a (orbit i p)) (orient b (orbit j q)) (orient c (orbit k r))
      (radius i + radius j + radius k +
        dist (diff (orient a (orbit i p)) (orient b (orbit j q))) (orient c (orbit k r)))) :
    ∃ q' r' : G, ∃ d : Bool,
      Joint (set (rep i)) (orbit j q') (orient d (orbit k r'))
        (radius i + radius j + radius k +
          dist (diff (set (rep i)) (orbit j q')) (orient d (orbit k r'))) := by
  let d := a ^^ b ^^ c
  refine ⟨mul q (inv p),mul r (inv p),d,?_⟩
  have e : pull (inv p) (orbit i p) = set (rep i) := pull_inv p _
  have f : pull (inv p) (diff (orbit i p) (orbit j q)) =
      diff (pull (inv p) (orbit i p)) (pull (inv p) (orbit j q)) := rfl
  have g : dist (diff (orient a (orbit i p)) (orient b (orbit j q))) (orient c (orbit k r)) =
      dist (diff (set (rep i)) (orbit j (mul q (inv p)))) (orient d (orbit k (mul r (inv p)))) := by
    rw [orient_dist,← pull_d (inv p),f,e,pull_orient,translate,translate]
  rw [g] at v
  generalize radius i + radius j + radius k +
      dist (diff (set (rep i)) (orbit j (mul q (inv p)))) (orient d (orbit k (mul r (inv p)))) = u at v ⊢
  unfold Joint at v ⊢
  rw [orient_bad,orient_bad,orient_bad] at v
  rw [← e,← translate,← translate,← pull_orient,pull_bad,pull_bad,pull_bad]
  exact ⟨v.1,(orient_bad false d).mpr v.2.1,(orient_bad false d).mpr v.2.2⟩

private theorem exchange (x y z : Set V) :
    dist (diff x z) y = dist (diff x y) z := by
  have e : diff (diff x z) y = diff (diff x y) z := by
    ext v; simp [diff]; tauto
  rw [dist,d,d,e]

def Gate (x y : Set V) (a b c : ℤ) : Prop :=
  HardTriple x y a b c ∧ c ≤ cheap x y a b (diff x y)

private theorem gate (p : cost.PairTest) (hx : h x ≤ a) (hy : h y ≤ b)
    (hd : h (diff x y) ≤ c) (v : cost.TightBad (a+b+c) x y) :
    Gate x y a b c := by
  have eq : h x + h y + h (diff x y) = a+b+c := v.1
  have l : h (x ∩ y) + h (x ∪ y) ≤ h x + h y := cost.submodular p _ _
  have r : h (x ∩ yᶜ) + h (x ∪ yᶜ) ≤ h x + h yᶜ := cost.submodular p _ _
  rw [symm] at r
  have g : a+b+c < flags h x y := eq ▸ (show h x + h y + h (diff x y) < flags h x y from v.2)
  exact ⟨hard_triple hx hy hd (by omega) (by omega) g,
    le_trans (by omega : c ≤ h (diff x y)) (to_cheap hx hy _)⟩

def Saves (x y : ℕ) (a b c : ℤ) : Prop :=
  (∃ i, rawPrice (x ^^^ y) i < c) ∨
    ∃ i j k l, rawPrice (x &&& y) i + rawPrice (x &&& reverse y) j +
      rawPrice (y &&& reverse x) k + rawPrice (x ||| y) l ≤ a+b+c

private theorem no_save {x y : ℕ} (hx : h (set x) ≤ a) (hy : h (set y) ≤ b)
    (v : cost.TightBad (a+b+c) (set x) (set y)) : ¬ Saves x y a b c := by
  have eq : h (set x) + h (set y) + h (diff (set x) (set y)) = a+b+c := v.1
  rintro (⟨i,lt⟩|⟨i,j,k,l,ub⟩)
  · rw [raw_price,xor_set] at lt
    have := (upper _ i).trans_lt lt
    omega
  · simp only [raw_price,and_set,or_set,reverse_set] at ub
    have bd : flags h (set x) (set y) ≤ a+b+c :=
      (add_le_add (add_le_add (add_le_add (upper _ i) (upper _ j)) (upper _ k)) (upper _ l)).trans ub
    have g : h (set x) + h (set y) + h (diff (set x) (set y)) < flags h (set x) (set y) := v.2
    omega

/-- The remaining finite triple condition. The three cuts are independent
of any choices of witnesses for the pair tests. -/
def Scan : Prop :=
  ∀ (i j k : I), i ≤ j → j ≤ k → radius i + 2*radius j < 56212 →
    ∀ (q r : G), First j q → First k r → ∀ (b : Bool),
    let x := rep i
    let y := word j q
    let z := flip b (word k r)
    let u := rawWeight (x ^^^ y ^^^ z)
    let a := radius i
    let d := radius j
    let e := radius k
    Hit j (flip b (x ^^^ y)) k r (56211-(a+d)) →
    Gate (set x) (set y) a d (e+u) →
    Gate (set x) (set z) a e (d+u) →
    Gate (set y) (set z) d e (a+u) →
    Saves x y a d (e+u) ∨ Saves x z a e (d+u) ∨ Saves y z d e (a+u)

private theorem no_joint (p : cost.PairTest) (s : Scan)
    (i j k : I) (ij : i ≤ j) (jk : j ≤ k) (q r : G) (fq : First j q) (fr : First k r)
    (b : Bool) :
    let x := rep i
    let y := word j q
    let z := flip b (word k r)
    let u := rawWeight (x ^^^ y ^^^ z)
    ¬ Joint (set x) (set y) (set z) (radius i + radius j + radius k + u) := by
  intro x y z u v
  have e : u = dist (diff (set x) (set y)) (set z) := by
    unfold u
    rw [raw_dist,xor_set]
  have hx : h (set x) ≤ radius i := rep_le i
  have hy : h (set y) ≤ radius j := word_le j q false
  have hz : h (set z) ≤ radius k := word_le k r b
  have hxy : h (diff (set x) (set y)) ≤ radius k + u := by
    rw [e]
    exact (lip _ (set z)).trans (add_le_add hz le_rfl)
  have hxz : h (diff (set x) (set z)) ≤ radius j + u := by
    rw [e,← exchange]
    exact (lip _ (set y)).trans (add_le_add hy le_rfl)
  have hyz : h (diff (set y) (set z)) ≤ radius i + u := by
    rw [e,diff_comm (set x),← exchange]
    exact (lip _ (set x)).trans (add_le_add hx le_rfl)
  obtain ⟨vxy,vxz,vyz⟩ := v
  have t : radius i + radius j + radius k + u < 56212 :=
    vxy.1 ▸ (lt_of_lt_of_le (show cost.sideSum (set x) (set y) < flags h (set x) (set y) from vxy.2)
      (triple_budget _ _))
  have rl : radius i + 2 * radius j < 56212 := by
    have := radius_order j k jk
    have := dist_nonneg (diff (set x) (set y)) (set z)
    omega
  have cut := hit j k jk r b (x ^^^ y) (radius i + radius j) t
  rw [add_assoc (radius i + radius j)] at vxy
  rw [show radius i + radius j + radius k + u = radius i + radius k + (radius j + u) by omega] at vxz
  rw [show radius i + radius j + radius k + u = radius j + radius k + (radius i + u) by omega] at vyz
  rcases s i j k ij jk rl q r fq fr b cut
    (gate p hx hy hxy vxy) (gate p hx hz hxz vxz) (gate p hy hz hyz vyz) with xy|xz|yz
  · exact no_save hx hy vxy xy
  · exact no_save hx hz vxz xz
  · exact no_save hy hz vyz yz

private theorem normalized (p : cost.PairTest) (s : Scan) (i j k : I)
    (ij : i ≤ j) (jk : j ≤ k) (g q r : G) (a b c : Bool)
    (v : Joint (orient a (orbit i g)) (orient b (orbit j q)) (orient c (orbit k r))
      (radius i + radius j + radius k +
        dist (diff (orient a (orbit i g)) (orient b (orbit j q))) (orient c (orbit k r)))) : False := by
  obtain ⟨q',r',d,w⟩ := normalize i j k g q r a b c v
  obtain ⟨q₀,fq,eq⟩ := first_exists j q'
  obtain ⟨r₀,fr,er⟩ := first_exists k r'
  have n := no_joint p s i j k ij jk q₀ r₀ fq fr d
  dsimp only at n
  rw [eq,er,raw_dist,xor_set,flip_set,word_set,word_set] at n
  exact n w

theorem sides (p : cost.PairTest) (s : Scan) : cost.Sides := by
  intro x y
  by_contra! v
  obtain ⟨i,j,k,hi,hj,hk,ij,jk,w⟩ :=
    cost.mutual_violations p idx (show Bad h x y from v)
  have trivial (b : Bool) : ¬Proper (cost.S (none,b)) := by
    change ¬Proper (orient b ∅)
    cases b <;> simp [orient,Proper]
  rcases i with ⟨_|⟨i,g⟩,a⟩
  · exact trivial _ hi
  rcases j with ⟨_|⟨j,q⟩,b⟩
  · exact trivial _ hj
  rcases k with ⟨_|⟨k,r⟩,c⟩
  · exact trivial _ hk
  exact normalized p s i j k ij jk g q r a b c w

end FP.Five.Test.Triple
