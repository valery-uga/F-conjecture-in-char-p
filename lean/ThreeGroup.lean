import ThreeBits
import RankField

/-!
Semilinear permutations of the 27 finite labels, extended to fix the
exterior label. Digit order agrees with the group used for the file.
-/
noncomputable section
namespace FP.Three

open Descent Rank.Cubic
open scoped symmDiff

def encode (x : F) : V :=
  ⟨x.x.val + 3*x.y.val + 9*x.z.val, by
    have a : x.x.val < 3 := x.x.val_lt
    have b : x.y.val < 3 := x.y.val_lt
    have c : x.z.val < 3 := x.z.val_lt
    omega⟩

def decode (i : V) : F := ⟨↑(i.val % 3), ↑(i.val / 3 % 3), ↑(i.val / 9)⟩

theorem decode_encode : ∀ x, decode (encode x) = x := by decide +kernel
theorem encode_decode : ∀ i, i ≠ (27 : V) → encode (decode i) = i := by decide +kernel
theorem encode_ne : ∀ x, encode x ≠ 27 := by decide +kernel

def labels : F ↪ V := ⟨encode, Function.LeftInverse.injective decode_encode⟩

abbrev G := Fˣ × F × Fin 3

theorem group_count : Fintype.card G = 2106 := by
  change Fintype.card (Fˣ × F × Fin 3) = 2106
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_units, card, Fintype.card_fin]

def linear (g : G) (x : F) := (g.1 : F) * x ^ (3 ^ g.2.2.val) + g.2.1
def one : G := (1,0,0)

private theorem cube_sum (x y : F) : (x+y)^3 = x^3 + y^3 := by
  linear_combination (x^2*y+x*y^2) * char3

private theorem frobenius (x y : F) (n : ℕ) : (x+y)^(3^n) = x^(3^n)+y^(3^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_mul, ih, cube_sum, pow_mul, pow_mul]

private theorem cube_inj : Function.Injective (fun x : F => x^3) := by
  intro x y h
  have d : (x-y)^3 = x^3 - y^3 := by linear_combination (-x^2*y+x*y^2) * char3
  change x^3 = y^3 at h
  rw [h, sub_self] at d
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero d)

private theorem pow_inj (n : ℕ) : Function.Injective (fun x : F => x^(3^n)) := by
  induction n with
  | zero => intro x y h; simpa using h
  | succ n ih =>
    intro x y h
    apply ih
    apply cube_inj
    simpa only [pow_succ 3 n, pow_mul] using h

theorem linear_inj (g : G) : Function.Injective (linear g) := by
  intro x y h
  exact pow_inj _ (mul_left_cancel₀ g.1.ne_zero (add_right_cancel h))

theorem linear_one (x : F) : linear one x = x := by simp [linear, one]

private theorem frob_mod (x : F) (i j : Fin 3) :
    x^(3^((i.val+j.val)%3)) = x^(3^(i.val+j.val)) := by
  have q := FiniteField.pow_card x
  rw [card] at q
  by_cases h : i.val+j.val < 3
  · rw [Nat.mod_eq_of_lt h]
  have eq : i.val+j.val = 3 + (i.val+j.val)%3 := by omega
  conv => rhs; rw [eq, pow_add, pow_mul, show 3^3 = (27 : ℕ) by decide, q]

theorem linear_mul (g h : G) : ∃ k : G, ∀ x, linear k x = linear g (linear h x) := by
  refine ⟨(g.1 * h.1^(3^g.2.2.val), linear g h.2.1, (h.2.2 + g.2.2)), ?_⟩
  intro x
  simp only [linear, Units.val_mul, Units.val_pow_eq_pow_val, Fin.val_add]
  rw [frob_mod, frobenius, mul_pow, pow_add, pow_mul]
  ring

def actLabel (g : G) (i : V) : V :=
  if i = 27 then 27 else encode (linear g (decode i))

@[simp] theorem star_fixed (g : G) : actLabel g 27 = 27 := by simp [actLabel]
@[simp] theorem act_encode (g : G) (x : F) :
    actLabel g (encode x) = encode (linear g x) := by
  rw [actLabel, if_neg (encode_ne x), decode_encode]

theorem cases_label (i : V) : i = 27 ∨ ∃ x, i = encode x := by
  by_cases h : i = 27
  · exact .inl h
  exact .inr ⟨_, (encode_decode i h).symm⟩

theorem act_inj (g : G) : Function.Injective (actLabel g) := by
  intro i j h
  rcases cases_label i with rfl | ⟨a,rfl⟩ <;> rcases cases_label j with rfl | ⟨b,rfl⟩
  · rfl
  · rw [star_fixed,act_encode] at h
    exact (encode_ne _ h.symm).elim
  · rw [star_fixed,act_encode] at h
    exact (encode_ne _ h).elim
  · rw [act_encode, act_encode] at h
    exact congrArg encode (linear_inj g (labels.injective h))

def perm (g : G) : Equiv.Perm V :=
  Equiv.ofBijective (actLabel g) ⟨act_inj g, Finite.surjective_of_injective (act_inj g)⟩

@[simp] theorem perm_star (g : G) : perm g 27 = 27 := star_fixed g
@[simp] theorem perm_star_inv (g : G) : (perm g).symm 27 = 27 :=
  (perm g).symm_apply_eq.mpr (perm_star g).symm

@[simp] theorem perm_encode (g : G) (x : F) :
    perm g (encode x) = encode (linear g x) := act_encode g x

def act (g : G) (X : S) := X.map (perm g).toEmbedding

theorem mem_act {g : G} {i : V} {X : S} : i ∈ act g X ↔ (perm g).symm i ∈ X :=
  Finset.mem_map_equiv

@[simp] theorem act_star (g : G) (X : S) : (27 : V) ∈ act g X ↔ (27 : V) ∈ X := by
  rw [mem_act, perm_star_inv]

@[simp] theorem act_card (g : G) (X : S) : (act g X).card = X.card := Finset.card_map _

theorem act_one (X : S) : act one X = X := by
  have e : perm one = Equiv.refl V := by
    apply Equiv.ext
    intro i
    rcases cases_label i with rfl | ⟨x,rfl⟩
    · exact perm_star _
    · rw [perm_encode, linear_one]; rfl
  ext i
  rw [mem_act, e]
  rfl

theorem act_mul (g h : G) : ∃ k : G, ∀ X, act k X = act g (act h X) := by
  obtain ⟨k, hk⟩ := linear_mul g h
  have e : perm k = (perm h).trans (perm g) := by
    apply Equiv.ext
    intro i
    rw [Equiv.trans_apply]
    rcases cases_label i with rfl | ⟨a,rfl⟩
    · simp
    · rw [perm_encode, perm_encode, perm_encode, hk]
  refine ⟨k, ?_⟩
  intro X
  ext i
  rw [mem_act, mem_act, mem_act, e]
  rfl

theorem act_compl (g : G) (X : S) : act g Xᶜ = (act g X)ᶜ := by
  ext i
  simp [mem_act]

theorem act_toggle (g : G) (X : S) (i : V) :
    act g (toggle X i) = toggle (act g X) (perm g i) := by
  ext j
  simp [toggle, Finset.mem_symmDiff, mem_act, Equiv.symm_apply_eq]

theorem act_weight (g : G) (i : V) : w (perm g i) = w i := by
  have e : perm g i = 27 ↔ i = 27 := by rw [← Equiv.eq_symm_apply, perm_star_inv]
  simp [w,e]

def translate (a : F) : G := (1,a,0)

theorem translate_linear (a x : F) : linear (translate a) x = x+a := by
  simp [linear, translate]

theorem untranslate (a : F) (X : S) : act (translate (-a)) (act (translate a) X) = X := by
  have e : (perm (translate a)).trans (perm (translate (-a))) = Equiv.refl V := by
    apply Equiv.ext
    intro i
    rw [Equiv.trans_apply]
    rcases cases_label i with rfl | ⟨x,rfl⟩
    · simp
    · simp [translate_linear]
  ext i
  rw [mem_act, mem_act]
  change ((perm (translate a)).trans (perm (translate (-a)))).symm i ∈ X ↔ i ∈ X
  rw [e]
  rfl

end FP.Three
