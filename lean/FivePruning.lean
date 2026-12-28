import FiveReduction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Int

/-! Machine-word version of the remaining finite checks, with a proof of
the doubled-coordinate filter. Words are mathematical natural numbers.
Only their low 40 bits are read. -/
namespace FP.Five
open Centers Finset
def pack (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => pack f n ||| (if f n then 2^n else 0)

theorem pack_bit (f : ℕ → Bool) (n k : ℕ) :
    (pack f n).testBit k = (decide (k<n) && f k) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.testBit_or,ih]
    rcases lt_trichotomy k n with a|a|a
    · have b : k < n+1 := by omega
      cases h : f n <;> simp [a,b,ne_of_gt a]
    · subst k
      cases f n <;> simp
    · have b : ¬ k < n+1 := by omega
      cases h : f n <;> simp [b,not_lt.mpr a.le,ne_of_lt a]

def word (i : I) (g : G) :=
  pack (fun k => (rep i).testBit (act g ⟨k%40,Nat.mod_lt _ (by decide)⟩).val) 40

theorem word_set (i : I) (g : G) : set (word i g) = orbit i g := by
  ext v
  change (word i g).testBit v.val = true ↔ _
  rw [word,pack_bit,decide_eq_true v.isLt,Bool.true_and]
  simp only [Nat.mod_eq_of_lt v.isLt]
  rfl

theorem flip_set (b : Bool) (x : ℕ) : set (flip b x) = orient b (set x) := by
  cases b <;> simp [orient,flip,reverse_set]

theorem xor_set (x y : ℕ) : set (x ^^^ y) = diff (set x) (set y) := by
  ext v
  simp only [set,Set.mem_ofPred_eq,Nat.testBit_xor,diff,Set.mem_union,Set.mem_sdiff]
  cases x.testBit v.val <;> cases y.testBit v.val <;> decide

theorem and_set (x y : ℕ) : set (x &&& y) = set x ∩ set y := by
  ext v; simp [set]

theorem or_set (x y : ℕ) : set (x ||| y) = set x ∪ set y := by
  ext v; simp [set]

theorem minus_set (x y : ℕ) : set (x &&& reverse y) = set x \ set y := by
  rw [and_set,reverse_set]
  rfl

def pop (x : ℕ) : ℤ := ∑ v : V, if x.testBit v.val then 1 else 0
def units (x : ℕ) : ℤ := pop x + pop (x &&& singlesWord)
def deltaKey (x y : ℕ) : ℤ := pop ((x &&& singlesWord) ^^^ (y &&& singlesWord))

theorem weight_eq (x : ℕ) : rawWeight x = 1081 * units x := by
  unfold rawWeight units pop
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [weightAt,single,Nat.testBit_and]
  cases hx : x.testBit v.val <;> by_cases hs : singlesWord.testBit v.val = true <;> simp [hs]

theorem key_lower (x y : ℕ) : 0 ≤ deltaKey x y ∧ 2 * deltaKey x y ≤ units (x ^^^ y) := by
  unfold deltaKey units pop
  constructor
  · apply sum_nonneg; intro i _; split <;> decide
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro v _
  simp only [Nat.testBit_and,Nat.testBit_xor]
  cases x.testBit v.val <;> cases y.testBit v.val <;> cases singlesWord.testBit v.val <;> decide

/-- At the least radius of a band (lo), the key bound remains valid for
every qualifying member at its own radius r. -/
theorem budget {lo r : ℤ} (x y : ℕ) (low : lo ≤ r)
    (admitCost : r + rawWeight (x ^^^ y) < 56212) :
    lo < 56212 ∧ units (x ^^^ y) ≤ (56211-lo)/1081 ∧
    deltaKey x y ≤ ((56211-lo)/1081)/2 := by
  rw [weight_eq] at admitCost
  have := key_lower x y
  omega

theorem tight_key (x y : ℕ) (h : 2 * deltaKey x y = units (x ^^^ y)) :
    ∀ v : V, single v = false → x.testBit v.val = y.testBit v.val := by
  unfold deltaKey units pop at h
  rw [mul_sum,← sum_add_distrib] at h
  have t : ∀ v ∈ (univ : Finset V),
      (2:ℤ) * (if ((x &&& singlesWord) ^^^ (y &&& singlesWord)).testBit v.val then 1 else 0) ≤
      (if (x ^^^ y).testBit v.val then 1 else 0) +
        (if ((x ^^^ y) &&& singlesWord).testBit v.val then 1 else 0) := by
    intro v _
    simp only [Nat.testBit_and,Nat.testBit_xor]
    cases x.testBit v.val <;> cases y.testBit v.val <;> cases singlesWord.testBit v.val <;> decide
  intro v hv
  have aux (f g : V → ℤ) (l : ∀ i ∈ univ, f i ≤ g i) (e : ∑ i, f i = ∑ i, g i) : f v = g v := by
    have := sum_le_sum (s := univ.erase v) (fun i _ => l i (mem_univ i))
    have := sum_erase_add univ f (mem_univ v)
    have := sum_erase_add univ g (mem_univ v)
    have := l v (mem_univ v)
    omega
  have a := aux _ _ t h
  unfold single at hv
  simp only [Nat.testBit_and,Nat.testBit_xor,hv] at a
  cases hx : x.testBit v.val <;> cases hy : y.testBit v.val <;> simp [hx,hy] at a ⊢

def mask (k : Index) := flip k.2 (match k.1 with
  | none => 0
  | some (i,g) => word i g)

theorem mask_set (k : Index) : set (mask k) = sub k := by
  rcases k with ⟨_|⟨i,g⟩,e⟩
  · have f : set 0 = ∅ := by ext v; simp [set]
    simp only [mask,sub,flip_set,f]
  · simp only [mask,sub,flip_set,word_set]

def rawPrice (x : ℕ) (k : Index) := rad k + rawWeight (x ^^^ mask k)

theorem raw_dist (x y : ℕ) : rawWeight (x ^^^ y) = dist (set x) (set y) := by
  rw [← raw_eq,xor_set]
  rfl

theorem raw_price (x : ℕ) (k : Index) : rawPrice x k = price (set x) k := by
  rw [rawPrice,raw_dist,mask_set]
  rfl

/-- Explicit witnesses as used by five_witness.cpp. The same member may
be used more than once. -/
structure RawTests : Prop where
  pairs : ∀ (i j : I), i ≤ j → ∀ (q : G) (b : Bool),
    let x := rep i
    let y := flip b (word j q)
    radius i + radius j + rawWeight (x ^^^ y) < 56212 →
    ∃ k l, rawPrice (x &&& y) k + rawPrice (x ||| y) l ≤ radius i + radius j
  triples : ∀ (i j k : I), i ≤ j → j ≤ k → ∀ (q r : G) (b : Bool),
    let x := rep i
    let y := word j q
    let z := flip b (word k r)
    let t := radius i + radius j + radius k + rawWeight (x ^^^ y ^^^ z)
    t < 56212 →
    ∃ a d e f, rawPrice (x &&& y) a + rawPrice (x &&& reverse y) d +
      rawPrice (y &&& reverse x) e + rawPrice (x ||| y) f ≤ t

theorem from_words (p : RawTests) : Tests := by
  constructor
  · intro i j ij g e
    have h := p.pairs i j ij g e
    simp only [raw_dist,flip_set,word_set,raw_price,and_set,or_set] at h
    exact h
  · intro i j k ij jk g u e
    have h := p.triples i j k ij jk g u e
    simp only [raw_dist,xor_set,flip_set,word_set,raw_price,and_set,or_set,reverse_set] at h
    exact h

theorem checked_criterion (p : RawTests) : cost.Sides :=
  cost.weighted (conclusion (from_words p)).1 idx (conclusion (from_words p)).2

end FP.Five
