import TableOdd
import TableMoves

/-! Center normalization in §8.4 by translations, inversion and sign flip.
The list of affine maps may be used whole as generators. -/
namespace FP.Table.Moves
open Ties Uniform Uniform.Odd Blocks Finset
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "q" => Fintype.card F
local notation "V" => Label F

theorem Sends.centers {σ : Perm V} {d : Perm (Option F)} {u : Option F → Bool}
    (hs : Sends σ d u) (Z : Mask V) : move σ Z ∈ allCenters F ↔ Z ∈ allCenters F := by
  constructor
  · intro hz
    obtain ⟨⟨z,b⟩,l,he⟩ := (mem_center _).mp hz
    obtain ⟨x,rfl⟩ := d.surjective z
    refine (mem_center _).mpr ⟨(x,twist (u x) b),l,?_⟩
    have h := hs x (twist (u x) b) l
    rw [undo_twist] at h
    have hy := congrArg (move σ.symm) (he.trans h.symm)
    rwa [undo,undo] at hy
  · intro hz
    obtain ⟨⟨z,b⟩,l,rfl⟩ := (mem_center _).mp hz
    exact (mem_center _).mpr ⟨(d z,twist (u z) b),l,hs _ _ _⟩

def IsAffine (σ : Perm V) := ∃ a b : F, ∃ ha : a ≠ 0, σ = affine a b ha
def Gen (σ : Perm V) := IsAffine σ ∨ σ = inversion F ∨ σ = signFlip F

def Transport (z w : Option F) := ∃ σ d u, Word Gen σ ∧ Sends σ d u ∧
  d none = z ∧ d (some 0) = w

theorem start : Transport (F := F) none (some 0) := by
  refine ⟨Equiv.refl _,Equiv.refl _,fun _ => true,.empty,?_,rfl,rfl⟩
  intro z b l
  cases b <;> rfl

theorem Transport.post {z w : Option F} (h : Transport z w) {σ : Perm V}
    {d : Perm (Option F)} {u : Option F → Bool} (hg : Gen σ) (hs : Sends σ d u) :
    Transport (d z) (d w) := by
  obtain ⟨τ,p,v,hw,ht,rfl,rfl⟩ := h
  refine ⟨τ.trans σ,p.trans d,fun x => twist (u (p x)) (v x),hw.next hg,?_,rfl,rfl⟩
  intro x b l
  have he (c e : Bool) : twist c (twist e b) = twist (twist c e) b := by
    cases c <;> cases e <;> cases b <;> rfl
  rw [move_trans,ht,hs,he]
  rfl

theorem Transport.plus {z w : Option F} (h : Transport z w) (t : F) :
    Transport (z.map (· + t)) (w.map (· + t)) := by
  have hh := h.post (Or.inl ⟨1,t,one_ne_zero,rfl⟩) (affine_sends 1 t one_ne_zero)
  simpa only [affineDir,Equiv.coe_fn_mk,one_mul] using hh

theorem Transport.inv {z w : Option F} (h : Transport z w) :
    Transport (invDirFn z) (invDirFn w) :=
  h.post (Or.inr (Or.inl rfl)) inv_sends

theorem transitive {z w : Option F} (h : z ≠ w) : Transport z w := by
  cases z with
  | none =>
    cases w with
    | none => contradiction
    | some y => simpa using start.plus y
  | some x =>
    cases w with
    | none => simpa [invDirFn] using start.inv.plus x
    | some y =>
      have hne : y-x ≠ 0 := sub_ne_zero.mpr (fun he => h (by rw [he]))
      simpa [invDirFn,hne] using ((start.plus (y-x)⁻¹).inv.plus x)

theorem orient {z w : Option F} (h : z ≠ w) (b : Bool) :
    ∃ σ d u, Word Gen σ ∧ Sends σ d u ∧ d none = z ∧ d (some 0) = w ∧ u none = b := by
  obtain ⟨σ,d,u,hw,hs,hz,hy⟩ := transitive h
  by_cases he : u none = b
  · exact ⟨σ,d,u,hw,hs,hz,hy,he⟩
  refine ⟨σ.trans (signFlip F),d,fun x => !(u x),hw.next (Or.inr (Or.inr rfl)),?_,hz,hy,?_⟩
  · intro x c l
    rw [move_trans,hs,flip_sends]
    change sideAt (d x,twist false (twist (u x) c)) l = sideAt (d x,twist (!u x) c) l
    cases u x <;> cases c <;> rfl
  · cases hf : u none <;> cases b <;> simp_all

def system (F : Type) [Field F] [Fintype F] [DecidableEq F] : System (Label F) where
  G := Gen
  H := IsAffine
  N i := sideAt (none,!i) i
  P j l := sideAt (some 0,j) l

def oriented (z : Option F) (b l : Bool) := sideAt (z,twist b (!l)) l

theorem oriented_mem (z : Option F) (b l : Bool) {x : V}
    (hx : Blocks.val z x = eps b) : oriented z b l x := by
  cases b <;> cases l <;> simp [oriented,sideAt,mask,center,signedBlock,Blocks.mem,twist,hx,eps]
theorem oriented_out (z : Option F) (b l : Bool) {x : V}
    (hx : Blocks.val z x = eps b) : ¬oriented z (!b) l x := by
  cases b <;> cases l <;> simp [oriented,sideAt,mask,center,signedBlock,Blocks.mem,twist,hx,eps]

theorem center_forms (Z : Mask V) (hz : Z ∈ allCenters F) :
    ∃ z b l, Z = oriented z b l := by
  obtain ⟨⟨z,c⟩,l,rfl⟩ := (mem_center _).mp hz
  refine ⟨z,twist c (!l),l,?_⟩
  cases l <;> cases c <;> rfl

theorem oriented_card (z : Option F) (b l : Bool) :
    countLabels (oriented z b l) = if l then q+2 else q := side_card _ _

theorem oriented_nested (hF : ringChar F ≠ 2) (hq : 7 ≤ q) {z w : Option F}
    {b c i j : Bool} (hs : sub (oriented z b i) (oriented w c j)) :
    z = w ∧ b = c ∧ (i = false ∨ j = true) := by
  have hd := sub_distance hs
  rw [oriented_card,oriented_card] at hd
  have he : z = w := by
    by_contra hne
    have hh : dist (oriented z b i) (oriented w c j) = 2*(q/2+1) :=
      distinct_dist hF (i := (z,twist b (!i))) (j := (w,twist c (!j))) hne i j
    split_ifs at hd <;> omega
  subst w
  refine ⟨rfl,?_,?_⟩
  · by_contra hne
    have hnot : c = !b := by cases c <;> cases b <;> first | rfl | contradiction
    subst c
    have hp : (Blocks.block z (eps b)).Nonempty := by
      rw [←card_pos,block_card _ (eps_sign _)]
      omega
    obtain ⟨x,hx⟩ := hp
    have h := (Blocks.mem _ _ _).mp hx
    exact oriented_out z b j h (hs x (oriented_mem z b i h))
  · cases i <;> cases j <;> simp_all; omega

theorem different_directions (hq : 7 ≤ q) {z w : Option F} {b c i j : Bool}
    (hd : dist (oriented z b i) (oriented w c j) = 2*(q/2+1)) : z ≠ w := by
  intro he
  subst w
  have h₁ := oriented_card z b i
  have h₂ := oriented_card z c j
  have hc : sub (oriented z b i) (oriented z c j) ∨ sub (oriented z c j) (oriented z b i) ∨
      2*q ≤ dist (oriented z b i) (oriented z c j) :=
    same_direction_cases (i := (z,twist b (!i))) (j := (z,twist c (!j))) rfl i j
  rcases hc with h|h|h
  · have hs := sub_distance h
    split_ifs at h₁ h₂ <;> omega
  · have hs := sub_distance h
    have he (X Y : Mask V) : dist Y X = dist X Y := by
      unfold dist
      congr 1
      funext x
      cases X x <;> cases Y x <;> rfl
    rw [he (oriented z b i)] at hs
    split_ifs at h₁ h₂ <;> omega
  · omega

theorem preserves {σ : Perm V} (hg : Gen σ) (Z : Mask V) :
    move σ Z ∈ allCenters F ↔ Z ∈ allCenters F := by
  rcases hg with ⟨a,b,ha,rfl⟩|rfl|rfl
  · exact (affine_sends a b ha).centers _
  · exact inv_sends.centers _
  · exact flip_sends.centers _

theorem fixed {σ : Perm V} (hg : IsAffine σ) (i : Bool) :
    move σ ((system F).N i) = (system F).N i := by
  obtain ⟨a,b,ha,rfl⟩ := hg
  change move _ (sideAt (none,!i) i) = sideAt (none,!i) i
  rw [affine_sends]
  change sideAt (none,twist (sign (1 : F)) (!i)) i = _
  simp [twist,sign]

theorem symmetry (hF : ringChar F ≠ 2) (hq : 7 ≤ q) {t : Metric.Correction V}
    (hg : ∀ σ, Gen σ → ∀ X, t.g (move σ X) = t.g X) :
    (system F).Symmetry (Odd.metric hF hq) t := by
  constructor
  · intro σ hσ
    exact Metric.motion_of_centers _ _ σ (preserves hσ) (hg _ hσ)
  · intro σ hσ
    exact ⟨Word.next Word.empty (show Gen σ from Or.inl hσ),fixed hσ⟩
  · intro Z hz W hw hs
    obtain ⟨z,b,i,rfl⟩ := center_forms _ hz
    obtain ⟨w,c,j,rfl⟩ := center_forms _ hw
    obtain ⟨rfl,rfl,hij⟩ := oriented_nested hF hq hs
    have hex : ∃ y : Option F, z ≠ y := by
      cases z
      · exact ⟨some 0,by simp⟩
      · exact ⟨none,by simp⟩
    obtain ⟨y,hy⟩ := hex
    obtain ⟨σ,d,u,hσ,hmove,hz',_,hb⟩ := orient hy b
    unfold Sends at hmove
    refine ⟨σ,i,j,hσ,hij,?_,?_⟩ <;>
      simp only [system,oriented,hmove,hz',hb]
  · intro Z hz W hw hd
    obtain ⟨z,b,i,rfl⟩ := center_forms _ hz
    obtain ⟨w,c,j,rfl⟩ := center_forms _ hw
    have hne := different_directions hq hd
    obtain ⟨σ,d,u,hσ,hmove,hz',hw',hb⟩ := orient hne b
    unfold Sends at hmove
    refine ⟨σ,i,twist (u (some 0)) (twist c (!j)),j,hσ,?_,?_⟩
    · simp only [system,oriented,hmove,hz',hb]
    · simp only [system,oriented,hmove,hw',undo_twist]

theorem tables (hF : ringChar F ≠ 2) (hq : 7 ≤ q) {t : Metric.Correction V} {o : Packing V}
    (ht : Odd.Entries t) (hg : ∀ σ, Gen σ → ∀ X, t.g (move σ X) = t.g X)
    (loops : System.Tests o (system F) (Odd.metric hF hq) t) :
    Odd.Result ((Odd.metric hF hq).divisor t) :=
  Odd.tables hF hq ht (symmetry hF hq hg) loops

end FP.Table.Moves
