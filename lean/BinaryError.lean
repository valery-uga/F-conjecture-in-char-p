import BinaryPart

namespace FP.BinF
open Finset FP.Matching
variable {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β]
variable {A B C D Z W : Finset α}

def Errors (A B C D Z W : Finset α) :=
  ((Z ∩ W) \ A) ∪ ((Zᶜ ∩ Wᶜ) \ D) ∪ (B \ (Z ∩ Wᶜ)) ∪ (C \ (Zᶜ ∩ W))

theorem expand (w : ℚ) (E : Finset α) :
    mass w E = ∑ x : α, if x ∈ E then w else 0 := by
  rw [← sum_filter]
  simp [mass]

theorem alternatives (p : Part A B C D) (i : α) :
    (i ∈ A ∧ i ∉ B ∧ i ∉ C ∧ i ∉ D) ∨
    (i ∉ A ∧ i ∈ B ∧ i ∉ C ∧ i ∉ D) ∨
    (i ∉ A ∧ i ∉ B ∧ i ∈ C ∧ i ∉ D) ∨
    (i ∉ A ∧ i ∉ B ∧ i ∉ C ∧ i ∈ D) := by
  obtain ⟨h,ab,ac,ad,bc,bd,cd⟩ := p.facts i
  rcases h with a|b|c|d
  · exact .inl ⟨a, ab a, ac a, ad a⟩
  · exact .inr (.inl ⟨fun f => ab f b,b,bc b,bd b⟩)
  · exact .inr (.inr (.inl ⟨fun f => ac f c,fun f => bc f c,c,cd c⟩))
  · exact .inr (.inr (.inr ⟨fun f => ad f d,fun f => bd f d,fun f => cd f d,d⟩))

set_option maxHeartbeats 1000000 in
theorem measure_error (w : ℚ) (p : Part A B C D) (Z W : Finset α) :
    mass w (delta (A ∪ B) Z) + mass w (delta (A ∪ C) W) + mass w (B ∪ C) =
    mass w (delta Z W) + 2 * mass w (Errors A B C D Z W) := by
  simp only [expand,two_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases alternatives p i with ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩ <;>
    by_cases z : i ∈ Z <;> by_cases h : i ∈ W <;> simp [Errors,delta,a,b,c,d,z,h,add_assoc]

omit [Fintype α] in
theorem triangle_delta (w : ℚ) (hw : 0 ≤ w) (X Y T : Finset α) :
    mass w (delta (delta X Y) T) ≤ mass w X + mass w Y + mass w T := by
  have a : delta X Y ⊆ X ∪ Y := by intro i; simp only [delta,mem_sdiff,mem_union]; tauto
  have b : delta (delta X Y) T ⊆ delta X Y ∪ T := by
    intro i; simp only [delta,mem_sdiff,mem_union]; tauto
  exact le_trans (cover hw b) (add_le_add (cover hw a) le_rfl)

set_option maxHeartbeats 800000 in
theorem triple_delta (p : Part A B C D) (Z W Y : Finset α) :
    delta (delta (delta (A ∪ B) Z) (delta (A ∪ C) W)) (delta (B ∪ C) Y) =
    delta (delta Z W) Y := by
  ext i
  rcases alternatives p i with ⟨a,b,c,_⟩|⟨a,b,c,_⟩|⟨a,b,c,_⟩|⟨a,b,c,_⟩ <;>
    by_cases z : i ∈ Z <;> by_cases w : i ∈ W <;> by_cases y : i ∈ Y <;>
      simp [delta,a,b,c,z,w,y]

namespace Data
variable {m : Data α β}
omit [Fintype β] in
theorem triple_half {Y : Finset α} (z : Z ∈ m.blocks) (w : W ∈ m.blocks) (y : Y ∈ m.blocks) :
    m.μ (delta (delta Z W) Y) = 2 := by
  let X := delta (delta Z W) Y
  have tog (i : α) : m.swap i ∈ X ↔ i ∈ Xᶜ := by
    simp only [X,delta,mem_sdiff,mem_union,mem_compl,m.flip Z z,m.flip W w,m.flip Y y]
    tauto
  have eq : m.μ X = m.μ Xᶜ := by
    rw [μ,μ,expand,expand,← m.swap.sum_comp (fun i => if i ∈ X then m.w else 0)]
    simp only [tog]
  change m.μ X = 2
  linarith only [eq,m.compl X]

theorem Fault.three (p : m.Fault A B C D)
    (x : m.PicksC (A ∪ B)) (y : m.PicksC (A ∪ C)) (t : m.PicksC (B ∪ C)) : False := by
  obtain ⟨X,hx⟩ := x
  obtain ⟨Y,hy⟩ := y
  obtain ⟨T,ht⟩ := t
  have a := triangle_delta m.w m.pos.le (delta (A ∪ B) X) (delta (A ∪ C) Y) (delta (B ∪ C) T)
  rw [triple_delta p.toPart] at a
  have b := triple_half hx.1 hy.1 ht.1
  have u := m.z_lower hx
  have v := m.z_lower hy
  have r := m.z_lower ht
  unfold μ at b u v r
  linarith only [a,b,u,v,r,p.below]

theorem Fault.opposite (p : m.Fault A B C D) (g : m.Graph)
    (x : m.PicksZ (A ∪ B) Z) (y : m.PicksZ (A ∪ C) Zᶜ)
    (t : m.PicksO (B ∪ C)) : False := by
  have eq := measure_error m.w p.toPart Z Zᶜ
  rw [show delta Z Zᶜ = univ by ext i; simp [delta], m.total] at eq
  have a := m.z_lower x
  have b := m.z_lower y
  have c := m.o_lower g t
  have d := m.nn (Errors A B C D Z Zᶜ)
  unfold μ at a b c d
  linarith only [a,b,c,d,eq,p.below]

end Data
end FP.BinF
