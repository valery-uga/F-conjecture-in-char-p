import FiveTripleBook

/-! Translate the coverage input into the integer inequalities used in
five_triple_check.cpp. Neither flag prices nor block masks enter the scan. -/
namespace FP.Five.Test.Triple.Raw
open Centers

def nearPrice (x y : ℕ) :=
  min (rawWeight (x ^^^ y)) (56212 - rawWeight (x ^^^ y))

def Cross (x y : ℕ) :=
  x &&& y ≠ 0 ∧ x &&& reverse y ≠ 0 ∧ y &&& reverse x ≠ 0 ∧ reverse (x ||| y) ≠ 0

theorem cross_of_gate {x y : ℕ} {a b c : ℤ} (g : Gate (set x) (set y) a b c) : Cross x y := by
  rcases g.1 with ⟨hp,hq,hr,hs,_⟩
  have nz (v : ℕ) (ne : set v ≠ ∅) : v ≠ 0 := by
    rintro rfl
    apply ne
    ext; simp [set]
  exact ⟨nz _ (by rwa [and_set]),nz _ (by rwa [minus_set]),nz _ (by rwa [minus_set]),
    nz _ (by rwa [reverse_set,or_set])⟩

theorem near_of_gate {x y : ℕ} {a b c : ℤ} (g : Gate (set x) (set y) a b c) :
    c < nearPrice x y := by
  rw [nearPrice,raw_dist]
  exact lt_min g.1.2.2.2.2.1 g.1.2.2.2.2.2.1

/-- In a row at or beyond the starting index m, only nonempty first-pair
flags, the budget, and the three strict two-sided distances are tested.
Repeated queries for the same pair can be grouped by the minimum total. -/
def CoverageFrom (m : ℕ) : Prop :=
  ∀ (i j k : I), i ≤ j → j ≤ k → m ≤ k.val → radius i + 2*radius j < 56212 →
    ∀ (q r : G), First j q → First k r → ∀ (b : Bool),
    let x := rep i
    let y := word j q
    let z := flip b (word k r)
    let a := radius i
    let d := radius j
    let e := radius k
    let u := rawWeight (x ^^^ y ^^^ z)
    let t := a+d+e+u
    t < 56212 → Cross x y →
    e+u < nearPrice x y → d+u < nearPrice x z → a+u < nearPrice y z →
    ∃ l : Book.Row, Book.fst l = x ∧ Book.snd l = y ∧ Book.limit l ≤ t

abbrev Coverage := CoverageFrom 0

theorem covers (s : Coverage) : Book.Covers := by
  intro i j k ij jk h q r fq fr b x y z u a d e cut xy xz yz
  have w := cut.2.2.2.2
  change 1081 * units (flip b (x ^^^ y) ^^^ word k r) + e ≤ 56211 - (a+d) at w
  rw [flip_xor,← weight_eq] at w
  change u + e ≤ 56211 - (a+d) at w
  have t : a+d+e+u < 56212 := by omega
  obtain ⟨l,lx,ly,lt⟩ := s i j k ij jk (Nat.zero_le _) h q r fq fr b t
    (cross_of_gate xy) (near_of_gate xy) (near_of_gate xz) (near_of_gate yz)
  refine ⟨l,lx,ly,?_⟩
  change Book.limit l ≤ a+d+e+u at lt
  omega

end FP.Five.Test.Triple.Raw
