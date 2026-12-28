import TableOrbit

/-! The label permutations from §8.4 and their action on actual centers.
A true bit is a positive section, and none is infinity. -/
namespace FP.Table.Moves
open Ties Uniform Uniform.Odd Blocks Finset

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "χ" => quadraticChar F
local notation "V" => Label F

def twist (c b : Bool) := c == b

theorem undo_twist (c b : Bool) : twist c (twist c b) = b := by cases c <;> cases b <;> rfl
theorem twist_not (c b : Bool) : twist c (!b) = !twist c b := by cases c <;> cases b <;> rfl
theorem eps_twist (c b : Bool) : eps (twist c b) = eps c * eps b := by
  cases c <;> cases b <;> decide

def lift (d : Perm (Option F)) (c : Option F → Bool) : Perm V where
  toFun x := (d x.1,twist (c x.1) x.2)
  invFun x := (d.symm x.1,twist (c (d.symm x.1)) x.2)
  left_inv := by intro x; simp [undo_twist]
  right_inv := by intro x; simp [undo_twist]

noncomputable def sign (a : F) := decide (χ a = 1)
theorem eps_sign_eq {a : F} (ha : a ≠ 0) : eps (sign a) = χ a := by
  rcases quadraticChar_dichotomy ha with h|h <;> simp [eps,sign,h]

/-- A projective label transformation acts by a sign depending only
on the center and another sign depending only on the label. -/
def Sends (σ : Perm V) (d : Perm (Option F)) (u : Option F → Bool) :=
  ∀ z b l, move σ (sideAt (z,b) l) = sideAt (d z,twist (u z) b) l

theorem sends_of_val (σ : Perm V) (d : Perm (Option F)) (u : Option F → Bool)
    (hh : ∀ z x, Blocks.val (d z) (σ x) = eps (u z) * Blocks.val z x) :
    Sends σ d u := by
  have hs (z : Option F) (b : Bool) :
      move σ (sideAt (z,b) false) = sideAt (d z,twist (u z) b) false := by
    funext x
    obtain ⟨y,rfl⟩ := σ.surjective x
    simp [move,sideAt,mask,center,signedBlock,Blocks.mem,eps_twist,hh,(eps_sign (u z)).ne]
  intro z b l
  cases l
  · exact hs _ _
  · rw [show true = !false from rfl,←side_complement,move_opposite,hs,side_complement]

theorem sends_of_ev (d : Perm (Option F)) (f g : Option F → F)
    (hf : ∀ z, f z ≠ 0) (hg : ∀ i, g i ≠ 0)
    (he : ∀ z i, ev (d z) (d i) = f z * g i * ev z i) :
    Sends (lift d (sign ∘ g)) d (sign ∘ f) := by
  apply sends_of_val
  rintro z ⟨i,b⟩
  change eps (twist (sign (g i)) b) * χ (ev (d z) (d i)) =
    eps (sign (f z)) * (eps b * χ (ev z i))
  rw [eps_twist,eps_sign_eq (hg i),eps_sign_eq (hf z),he,map_mul,map_mul]
  rcases quadraticChar_dichotomy (hg i) with h|h <;> rw [h] <;> ring

def affineDir (a b : F) (ha : a ≠ 0) : Perm (Option F) where
  toFun z := z.map (fun x => a*x+b)
  invFun z := z.map (fun x => (x-b)/a)
  left_inv := by intro z; cases z <;> simp [ha]
  right_inv := by intro z; cases z <;> simp [mul_div_cancel₀ _ ha]

def af (a : F) : Option F → F
  | none => 1
  | some _ => a
def ag (a : F) : Option F → F
  | none => a⁻¹
  | some _ => 1

noncomputable def affine (a b : F) (ha : a ≠ 0) : Perm V :=
  lift (affineDir a b ha) (sign ∘ ag a)
theorem affine_sends (a b : F) (ha : a ≠ 0) :
    Sends (affine a b ha) (affineDir a b ha) (sign ∘ af a) := by
  apply sends_of_ev _ _ _ (by intro z; cases z <;> simp [af,ha])
    (by intro z; cases z <;> simp [ag,ha])
  intro z i
  cases z <;> cases i <;>
    simp [affineDir,af,ag,ev,pt,coeff,Four.atPoint,ha]
  ring

def invDirFn : Option F → Option F
  | none => some 0
  | some x => if x = 0 then none else some x⁻¹
omit [Fintype F] in
theorem invDir_invol : Function.Involutive (invDirFn (F := F)) := by
  rintro (_|x)
  · simp [invDirFn]
  · by_cases h : x = 0 <;> simp [invDirFn,h]
def invDir : Perm (Option F) := ⟨invDirFn,invDirFn,invDir_invol,invDir_invol⟩

def invF : Option F → F
  | none => -1
  | some z => if z = 0 then -1 else -z⁻¹
def invG : Option F → F
  | none => -1
  | some i => if i = 0 then -1 else i⁻¹

noncomputable def inversion (F : Type) [Field F] [DecidableEq F] [Fintype F] : Perm (Label F) :=
  lift invDir (sign ∘ invG)

theorem inv_sends : Sends (inversion F) invDir (sign ∘ invF) := by
  apply sends_of_ev _ _ _ (by rintro (_|x); simp [invF]; by_cases h : x = 0 <;> simp [invF,h])
    (by rintro (_|x); simp [invG]; by_cases h : x = 0 <;> simp [invG,h])
  change ∀ z i : Option F, ev (invDirFn z) (invDirFn i) = invF z * invG i * ev z i
  rintro (_|z) (_|i)
  · simp [invF,invG,invDirFn,ev,pt,coeff,Four.atPoint]
  · by_cases hi : i = 0 <;>
      simp [invF,invG,invDirFn,ev,pt,coeff,Four.atPoint,hi]
  · by_cases hz : z = 0 <;>
      simp [invF,invG,invDirFn,ev,pt,coeff,Four.atPoint,hz]
  · by_cases hz : z = 0 <;> by_cases hi : i = 0 <;>
      simp [invF,invG,invDirFn,ev,pt,coeff,Four.atPoint,hz,hi]
    field_simp
    ring

theorem flip_sends : Sends (signFlip F) (Equiv.refl _) (fun _ => false) := by
  apply sends_of_val
  rintro z ⟨i,b⟩
  cases b <;> simp [signFlip,Blocks.val,eps]

end FP.Table.Moves
