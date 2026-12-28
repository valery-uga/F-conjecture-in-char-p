import FiveScan
import Mathlib.Tactic.FinCases

/-! Matching the loops in five_witness.cpp to the finite witness criterion.
The minimum radius of each band and the 12-coordinate compressed key are
computed here from the input. Duplicate images inside a row can be omitted. -/
namespace FP.Five
open Finset

abbrev D := Fin 12

def slot (a : D) : V :=
  if a.val < 7 then ⟨a.val % 40,Nat.mod_lt _ (by decide)⟩ else
  if a.val = 7 then 19 else if a.val = 8 then 28 else
  if a.val = 9 then 31 else if a.val = 10 then 32 else 39

theorem slots :
    (∀ a, single (slot a)) ∧ (∀ a b, slot a = slot b → a = b) ∧
    (∀ v, single v → ∃ a, slot a = v) := by decide +kernel

def key (x : ℕ) :=
  ((2^7-1) &&& x) ||| (((2^1-1) &&& (x >>> 19)) <<< 7) ||| (((2^1-1) &&& (x >>> 28)) <<< 8) |||
  (((2^2-1) &&& (x >>> 31)) <<< 9) ||| (((2^1-1) &&& (x >>> 39)) <<< 11)

theorem key_bit (x : ℕ) (a : D) : (key x).testBit a.val = x.testBit (slot a).val := by
  fin_cases a <;> simp only [key,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one] <;> simp [slot]

theorem key_lt (x : ℕ) : key x < 2^12 := by
  unfold key
  repeat' first | apply Nat.or_lt_two_pow | rw [Nat.shiftLeft_eq]
  all_goals
    have le (x y : ℕ) : x &&& y ≤ x := Nat.and_le_left
    have := le (2^7-1) x
    have := le (2^1-1) (x >>> 19)
    have := le (2^1-1) (x >>> 28)
    have := le (2^2-1) (x >>> 31)
    have := le (2^1-1) (x >>> 39)
    omega

def bits12 (x : ℕ) : ℤ := ∑ a : D, if x.testBit a.val then 1 else 0

theorem key_correct (x y : ℕ) : bits12 (key x ^^^ key y) = deltaKey x y := by
  unfold bits12 deltaKey pop
  let u := univ.filter (fun v : V => single v = true)
  have hu : ∀ v : V, v ∈ (u : Finset V) ↔ single v := by simp [u]
  refine Eq.trans ?_ (sum_subset (subset_univ u) ?_)
  · apply sum_bij (fun a _ => slot a)
    · exact fun a _ => (hu _).mpr (slots.1 a)
    · exact fun a _ b _ => slots.2.1 a b
    · intro v hv
      obtain ⟨a,ha⟩ := slots.2.2 v ((hu v).mp hv)
      exact ⟨a,mem_univ _,ha⟩
    · intro a _
      have h : singlesWord.testBit (slot a).val = true := slots.1 a
      simp [Nat.testBit_xor,key_bit,h]
  · intro v _ hv
    have h : ¬ singlesWord.testBit v.val = true := mt (hu v).mpr hv
    simp [Nat.testBit_xor,h]

def First (i : I) (g : G) : Prop := ∀ q, word i q = word i g → g ≤ q

theorem first_exists (i : I) (g : G) : ∃ q, First i q ∧ word i q = word i g := by
  let t := univ.filter (fun q => word i q = word i g)
  have a : g ∈ t := mem_filter.mpr ⟨mem_univ _,rfl⟩
  obtain ⟨q,hq,hl⟩ := exists_min_image t id ⟨_,a⟩
  have h := (mem_filter.mp hq).2
  exact ⟨q,fun r e => hl r (mem_filter.mpr ⟨mem_univ _,e.trans h⟩),h⟩


abbrev Band := Fin 14
def band (i : I) : Band := ⟨((radius i - 1) / 1081 - 12).toNat,
  by have := radius_range i; omega⟩

theorem band_eq (i : I) : (band i).val + (12:ℤ) = (radius i - 1) / 1081 := by
  simp only [band]; have := radius_range i; omega

theorem band_order {i j : I} (h : i ≤ j) : band i ≤ band j := by
  have := radius_order i j h
  have := band_eq i
  have := band_eq j
  change (band i).val ≤ (band j).val
  omega

def start (b : Band) : I :=
  [0,24,43,69,213,590,1500,3378,5336,8143,18729,62540,191196,395589].getD b.val 0

def lo (b : Band) : ℤ :=
  [14029,15086,16167,17200,18281,19314,20371,21428,22533,23590,24659,25656,
    26713,27746].getD b.val 0

def prev (i : I) : I := ⟨i.val - 1,by have := i.isLt; omega⟩

theorem band_data : ∀ b, band (start b) = b ∧ radius (start b) = lo b ∧
    (start b = 0 ∨ band (prev (start b)) < b) := by decide +kernel

theorem lo_order : ∀ b c, b ≤ c → lo b ≤ lo c := by decide +kernel

theorem lo_bound (i : I) : lo (band i) ≤ radius i := by
  obtain ⟨_,a,h⟩ := band_data (band i)
  rw [← a]
  apply radius_order
  by_contra! t
  rcases h with h|h
  · rw [h] at t; exact (Fin.not_lt_zero i) t
  have l : i ≤ prev (start (band i)) := by
    change i.val ≤ (start (band i)).val - 1
    change i.val < (start (band i)).val at t
    omega
  exact (not_lt.mpr (band_order l)) h



theorem flip_xor (b : Bool) (x y : ℕ) : flip b x ^^^ y = x ^^^ flip b y := by
  cases b
  · rfl
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [flip,if_true,reverse,Nat.testBit_xor]
  cases x.testBit k <;> cases y.testBit k <;> cases full.testBit k <;> rfl

/-- The loop starts at the band of f. It stops before the first band
whose minimum radius exceeds limit. For a fixed query x the XOR-key loop
visits the bucket of word i q and the packed row passes both tests. -/
def Hit (f : I) (x : ℕ) (i : I) (q : G) (limit : ℤ) : Prop :=
  let y := word i q
  let d := (limit - lo (band i)) / 1081
  band f ≤ band i ∧ (∀ c, c ≤ band i → lo c ≤ limit) ∧
  (∃ m, m < 4096 ∧ bits12 m ≤ d/2 ∧ key x ^^^ m = key y) ∧
  units (x ^^^ y) ≤ d ∧ 1081*units (x ^^^ y) + radius i ≤ limit

theorem hit (f i : I) (fi : f ≤ i) (q : G) (b : Bool) (x : ℕ) (r : ℤ)
    (h : r + radius i + rawWeight (x ^^^ flip b (word i q)) < 56212) :
    Hit f (flip b x) i q (56211-r) := by
  rw [← flip_xor,weight_eq] at h
  have := key_lower (flip b x) (word i q)
  have := lo_bound i
  refine ⟨band_order fi,?_,?_,by omega,by omega⟩
  · intro c h
    have := lo_order _ _ h
    omega
  · refine ⟨key (flip b x) ^^^ key (word i q),
      Nat.xor_lt_two_pow (key_lt _) (key_lt _),?_,?_⟩
    · rw [key_correct]; omega
    · rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

/-- Exactly the two kinds of price certificates requested from the
external checker. The witness indices may come from any search. -/
structure Buckets : Prop where
  pairs : ∀ (i j : I), i ≤ j → ∀ (q : G), First j q → ∀ (b : Bool),
    let x := rep i
    let y := flip b (word j q)
    Hit i (flip b x) j q (56211-radius i) →
    ∃ k l, rawPrice (x &&& y) k + rawPrice (x ||| y) l ≤ radius i + radius j
  triples : ∀ (i j k : I), i ≤ j → j ≤ k → radius i + 2*radius j < 56212 →
    ∀ (q r : G), First j q → First k r → ∀ (b : Bool),
    let x := rep i
    let y := word j q
    let z := flip b (word k r)
    let t := radius i + radius j + radius k + rawWeight (x ^^^ y ^^^ z)
    Hit j (flip b (x ^^^ y)) k r (56211-(radius i + radius j)) →
    ∃ a d e f, rawPrice (x &&& y) a + rawPrice (x &&& reverse y) d +
      rawPrice (y &&& reverse x) e + rawPrice (x ||| y) f ≤ t

theorem buckets_sound (s : Buckets) : Scan := by
  constructor
  · intro i j ij _ _ q b x y _ h
    obtain ⟨q',hq,e⟩ := first_exists j q
    have t := s.pairs i j ij q' hq b
    simp only [Hit,e] at t
    have a := hit i j ij q b x (radius i) h
    unfold Hit at a
    exact t a
  · intro i j k ij jk p _ q r b x y z t _ h
    obtain ⟨q',hq,e⟩ := first_exists j q
    obtain ⟨r',hr,f⟩ := first_exists k r
    have w := s.triples i j k ij jk p q' r' hq hr b
    simp only [Hit,e,f] at w
    have a := hit j k jk r b (x ^^^ y) (radius i + radius j) h
    unfold Hit at a
    exact w a

theorem five_checked (s : Buckets) :
    cost.Sides ∧
    (∑ b : L, h (block b)) +
    12 * (∑ z : Fin 26, if 2*z.val ∉ deleted ∧ 2*z.val+1 ∉ deleted then h (zeroPair z) else 0) -
    (∑ v : V, h {v} * if single v then 13 else 25) = -96 :=
  five (buckets_sound s)


end FP.Five
