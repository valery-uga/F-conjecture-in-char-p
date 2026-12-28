import TableEndpoint
/-! Size restrictions on the difference between two nested masks. -/
namespace FP.Table.Residual
open Uniform Uniform.Odd Ties Blocks FP.Table.Count Moves Lookup Final FP.Table.Prime Digits Finset
variable {α : Type} [Fintype α]
theorem differences (X Z : Mask α) :
    dist X Z + countLabels X = countLabels Z + 2 * countLabels (minus X Z) ∧
    dist X Z + countLabels Z = countLabels X + 2 * countLabels (minus Z X) := by
  constructor <;> simp only [dist,countLabels,mul_sum,←sum_add_distrib] <;>
    apply sum_congr rfl <;> intro x _ <;> cases hx : X x <;> cases hz : Z x <;> simp [hx,hz,minus]

theorem room {e : Metric α} {X Z : Mask α} (h : e.At X Z) :
    2 * countLabels (minus Z X) + e.k ≤ countLabels Z ∧
    2 * countLabels (minus X Z) + countLabels Z + e.k ≤ Fintype.card α := by
  have h₁ := e.bound X
  have h₂ := e.other_bound X
  have h₃ : countLabels X + countLabels (opposite X) = _ := complements X
  have h₄ := differences X Z
  unfold Metric.At at h
  omega

theorem caps {e : Metric α} {A X Z W : Mask α} (ha : e.At A Z) (hx : e.At X W)
    (hz : sub Z W) :
    countLabels (minus X A) ≤ (countLabels Z - e.k) / 2 +
      (Fintype.card α - countLabels W - e.k) / 2 + (countLabels W - countLabels Z) := by
  have step : countLabels (minus X A) + countLabels Z ≤
      countLabels (minus Z A) + countLabels (minus X W) + countLabels W := by
    simp only [countLabels,←sum_add_distrib]
    apply sum_le_sum
    intro x _
    exact (show ∀ a x z w : Bool, (z → w) → (x && !a).toNat + z.toNat ≤
      (z && !a).toNat + (x && !w).toNat + w.toNat by decide) _ _ _ _ (hz x)
  have h₁ := room ha
  have h₂ := room hx
  omega

theorem mono {X Z : Mask α} (h : sub X Z) : countLabels X ≤ countLabels Z := by
  apply sum_le_sum
  intro i _
  exact (show ∀ a b : Bool, (a → b) → a.toNat ≤ b.toNat by decide) _ _ (h i)

theorem strict_mono {X Z : Mask α} (h : sub X Z) (hc : countLabels Z ≤ countLabels X) :
    X = Z := by
  have hd : dist X Z + countLabels X = countLabels Z := by
    simp only [dist,countLabels,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    exact (show ∀ a b : Bool, (a → b) → (a != b).toNat + a.toNat = b.toNat by decide) _ _ (h i)
  have he : dist X Z = 0 := by omega
  funext i
  have le : (X i != Z i).toNat ≤ dist X Z := single_le_sum
      (fun j _ => Nat.zero_le ((X j != Z j).toNat)) (mem_univ i)
  rw [he] at le
  cases h₁ : X i <;> cases h₂ : Z i <;> simp [h₁,h₂] at le ⊢

omit [Fintype α] in
theorem restricted {A X Z W : Mask α} :
    sub (meet (minus X A) Z) (minus Z A) ∧ sub (minus (minus X A) W) (minus X W) := by
  constructor <;> intro x <;> simp only [meet,minus,Bool.and_eq_true] <;> tauto

theorem small_ordinary (e : Metric α) (R : Mask α) (h : countLabels R ≤ e.k+1) :
    e.r R = countLabels R := by
  have hk := e.hk
  have hb := e.bound R
  have he : countLabels R + countLabels (opposite R) = 4 * e.k := (complements R).trans e.sizes.labels
  rcases e.attains R with h₁|h₁|⟨Z,hz,h₁⟩
  · exact h₁
  · omega
  · have ht := (differences R Z).1
    have hs := e.sizes.sizes Z hz
    unfold Metric.At at h₁
    omega

theorem positive {e : Metric α} {t : Metric.Correction α} {R B : Mask α}
    (h : countLabels R ≤ e.k+1) (hb : sub B R)
    (ht : e.h t R < e.h t B + e.h t (minus R B)) : t.g R ≠ 0 := by
  have he : countLabels R = countLabels B + countLabels (minus R B) := by
    simp only [countLabels,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    exact (show ∀ b r : Bool, (b → r) → r.toNat = b.toNat+(r && !b).toNat by decide) _ _ (hb i)
  unfold Metric.h at ht
  rw [small_ordinary _ _ h,small_ordinary _ B (by omega),small_ordinary _ (minus R B) (by omega),
    he,Nat.cast_add,mul_add] at ht
  have := t.lo B
  have := t.lo (minus R B)
  omega

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "V" => Label F

theorem subN {i j : Bool} (h : i = false ∨ j = true) :
    sub ((system F).N i) ((system F).N j) := by
  cases i <;> cases j
  · exact fun _ => id
  · intro x
    simp [system,sideAt,mask,center,signedBlock,Blocks.mem,eps]
    omega
  · simp at h
  · exact fun _ => id

theorem forms {σ : Perm V} (hw : Word Gen σ) :
    ∃ y : V, ∀ l, move σ ((system F).N l) = oriented y.1 y.2 l := by
  induction hw with
  | empty => exact ⟨(none,true),fun l => by cases l <;> rfl⟩
  | @next σ τ _ hg ih =>
    obtain ⟨y,hy⟩ := ih
    have h : ∃ d u, Sends τ d u := by
      rcases hg with ⟨a,b,ha,rfl⟩|rfl|rfl
      · exact ⟨_,_,affine_sends a b ha⟩
      · exact ⟨_,_,inv_sends⟩
      · exact ⟨_,_,flip_sends⟩
    obtain ⟨d,u,hu⟩ := h
    refine ⟨(d y.1,twist (u y.1) y.2),?_⟩
    intro l
    rw [move_trans,hy,oriented,hu]
    change sideAt (d y.1,twist (u y.1) (twist y.2 (!l))) l =
      sideAt (d y.1,twist (twist (u y.1) y.2) (!l)) l
    cases u y.1 <;> cases y.2 <;> cases l <;> rfl


variable {p : ℕ} [Fact p.Prime]
local notation "K" => ZMod p
local notation "L" => Label K

def good (y : L) (i : Bool) := Endpoint.side (y.1,twist y.2 (!i)) i

theorem bounds {hd : ringChar K ≠ 2} {hq : 7 ≤ Fintype.card K} {i j : Bool}
    (hij : i = false ∨ j = true)
    {A X : Mask L} (ha : (Odd.metric hd hq).At A ((system K).N i))
    (hx : (Odd.metric hd hq).At X ((system K).N j)) :
    countLabels (minus X A) ≤ (if i = j then (p - (p/2+1))/2 + (p+2-(p/2+1))/2 else 2*((p-(p/2+1))/2)+2) := by
  have h := caps ha hx (subN hij)
  simp only [system,side_card,label_card,ZMod.card] at h
  change countLabels (minus X A) ≤ ((if i then p+2 else p) - (Fintype.card K/2 + 1))/2 +
    (2*(p+1)-(if j then p+2 else p)-(Fintype.card K/2+1))/2 +
    ((if j then p+2 else p)-(if i then p+2 else p)) at h
  rw [ZMod.card] at h
  cases i <;> cases j <;> simp at h hij ⊢ <;> omega

theorem after_move {hd : ringChar K ≠ 2} {hq : 7 ≤ Fintype.card K}
    (ht : (-1 : K) ≠ 1) {t : Metric.Correction L}
    (sym : (system K).Symmetry (Odd.metric hd hq) t)
    {i j : Bool} {A X : Mask L} (ha : (Odd.metric hd hq).At A ((system K).N i))
    (hx : (Odd.metric hd hq).At X ((system K).N j))
    {σ : Perm L} (hw : Word Gen σ) :
    ∃ y : L, countLabels (minus (good y i) (move σ A)) ≤ ((if i then p+2 else p)-(p/2+1))/2 ∧
      countLabels (minus (move σ X) (good y j)) ≤ ((if j then p else p+2)-(p/2+1))/2 := by
  obtain ⟨y,hy⟩ := forms hw
  obtain ⟨h₁,_⟩ := room ((sym.motion hw).at_center ha)
  obtain ⟨_,h₂⟩ := room ((sym.motion hw).at_center hx)
  rw [hy,oriented_card,label_card,ZMod.card] at h₂
  rw [hy,oriented_card,ZMod.card] at h₁
  have hk : (Odd.metric hd hq).k = p/2+1 := by simp [Odd.metric,ZMod.card]
  rw [hk,oriented,Endpoint.side_eq hd ht] at h₁ h₂
  refine ⟨y,?_⟩
  unfold good
  cases i <;> cases j <;> simp at h₁ h₂ ⊢ <;> omega

end FP.Table.Residual
