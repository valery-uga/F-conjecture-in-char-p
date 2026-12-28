import FiveBuckets
import IncidenceField

/-! The finite-field meaning of the computed masks for 40 labels.
We restrict all contacts, including zero pairs that shrink to a single
label. Such terms cancel from the contact formula. -/
namespace FP.Five
open Finset Uniform.Incidence
set_option maxHeartbeats 8000000

abbrev Dir := Fin 26
def atInfinity (z : Dir) : Option (Fin 25) := if h : z.val < 25 then some ⟨z.val,h⟩ else none
def direction (z : ℕ) := Fin.ofNat 26 (z / 2)
def sign (z : ℕ) := z%2 == 0
def bar (v : V) := (direction (label v), sign (label v))
def number (b : L) := (direction b.val, sign b.val)

def character25 (i j : Option (Fin 25)) : ℤ :=
  match i,j with
  | some a,some b => t25 a b
  | none,none => 0
  | _,_ => 1

theorem finite_character : ∀ b v, incident b v ↔
    Blocks.eps (bar v).2 * character25 (atInfinity (number b).1) (atInfinity (bar v).1) =
      Blocks.eps (number b).2 := by decide +kernel

theorem relabel :
    (∀ i j, atInfinity i = atInfinity j → i = j) ∧
    (∀ i j, bar i = bar j → i = j) ∧ (∀ i j, number i = number j → i = j) ∧
    (∀ v z, (bar v).1 = z ↔ label v / 2 = z.val) := by decide +kernel

def complete : Finset Dir := univ.filter fun z =>
  2*z.val ∉ deleted ∧ 2*z.val+1 ∉ deleted

theorem retained : complete.card = 14 ∧
    (∀ z, z ∈ complete ↔ ∀ b : Bool, ∃ v, bar v = (z,b)) ∧
    (∀ v, (bar v).1 ∈ complete ↔ single v = false) := by decide +kernel

theorem table : ∀ m n : ℕ, (m,n) ∈ [(20,14053),(25,14029),(25,14053),(30,14053)] →
    (∑ b : L, if wt (block b) = 1081*m ∧ h (block b) = n then (1:ℕ) else 0) =
      (if m = 25 then (if n = 14029 then 4 else 24) else 12) := by
  intro m n e
  simp only [block_value]
  simp only [block,raw_eq]
  simp at e
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel

noncomputable section
def dirs : Dir ≃ Option (Fin 25) := Equiv.ofBijective atInfinity
  ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ => relabel.1 _ _,by simp⟩)

def count : L ≃ Dir × Bool := Equiv.ofBijective number
  ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ => relabel.2.2.1 _ _,by simp⟩)

variable {F : Type} (e : Fin 25 ≃ F)

def point : Dir ≃ Option F := dirs.trans (Equiv.optionCongr e)
def mark (v : V) : Blocks.Label F := (point e (bar v).1,(bar v).2)
def contact : L ≃ Blocks.Label F := count.trans (Equiv.prodCongr (point e) (Equiv.refl Bool))
def fullPairs := complete.map (point e).toEmbedding

theorem mark_inj : Function.Injective (mark e) := by
  intro v w h
  have e₁ := congrArg Prod.fst h
  have e₂ := congrArg Prod.snd h
  exact relabel.2.1 _ _ (Prod.ext ((point e).injective e₁) e₂)

theorem projected : (fullPairs e).card = 14 ∧
    ∀ z, z ∈ fullPairs e ↔ ∀ b : Bool, ∃ v, mark e v = (z,b) := by
  refine ⟨(card_map _).trans retained.1,?_⟩
  intro z
  obtain ⟨i,rfl⟩ := (point e).surjective z
  rw [fullPairs,← Equiv.coe_toEmbedding,mem_map',retained.2.1]
  simp [mark,(point e).injective.eq_iff,Prod.ext_iff]

variable [Field F] [Fintype F] [DecidableEq F]

def Coordinates := ∀ i j, quadraticChar F (e i - e j) = t25 i j

theorem coordinates (hF : ringChar F ≠ 2) (ho : Fintype.card F = 25) :
    ∃ e : Fin 25 ≃ F, Coordinates e := by
  obtain ⟨f,_,h⟩ := coord25 hF ho
  exact ⟨f,h⟩

theorem evaluation (he : Coordinates e) (u v : Dir) :
    quadraticChar F (Blocks.ev (point e u) (point e v)) =
      character25 (atInfinity u) (atInfinity v) := by
  change quadraticChar F (Blocks.ev (Option.map e (atInfinity u)) (Option.map e (atInfinity v))) = _
  cases atInfinity u <;> cases atInfinity v <;>
    simp [character25,Blocks.ev,Four.atPoint,Blocks.pt,Blocks.coeff,neg_add_eq_sub]
  exact he _ _

def restricted (Y : Finset (Blocks.Label F)) := univ.filter (fun v => mark e v ∈ Y)

theorem restriction (he : Coordinates e) (b : L) :
    ↑(restricted e (Blocks.signedBlock (contact e b))) = block b := by
  ext v
  rw [mem_coe,restricted,mem_filter,and_iff_right (mem_univ _),
    Blocks.signedBlock,Blocks.mem,actual_block,finite_character]
  change Blocks.eps (bar v).2 * quadraticChar F
    (Blocks.ev (point e (number b).1) (point e (bar v).1)) = Blocks.eps (number b).2 ↔ _
  rw [evaluation e he]

omit [Field F] in
theorem restricted_zero (z : Dir) : ↑(restricted e (Blocks.pair (point e z))) = zeroPair z := by
  ext v
  rw [mem_coe,restricted,mem_filter,and_iff_right (mem_univ _),
    Blocks.pair,mem_filter,and_iff_right (mem_univ _)]
  change point e z = point e (bar v).1 ↔ label v / 2 = z.val
  rw [(point e).injective.eq_iff,eq_comm,relabel.2.2.2]

end
end FP.Five
