import BinaryPart
namespace FP.BinF
open Finset FP.Matching
variable {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β]
variable {A B C D : Finset α}
omit [Fintype α] in
theorem cut {X Y : Finset α} (w : ℚ) (E : Finset α) (d : Disjoint X Y) :
    mass w (E ∩ (X ∪ Y)) = mass w (E ∩ X) + mass w (E ∩ Y) := by
  rw [inter_union_distrib_left, mass_union w
    (Disjoint.mono inter_subset_right inter_subset_right d)]

omit [Fintype α] in
theorem minus {X Y : Finset α} (w : ℚ) (E : Finset α) (d : Disjoint X Y) :
    mass w (E \ (X ∪ Y)) + mass w (E ∩ Y) = mass w (E \ X) := by
  have a : (E \ X) \ Y = E \ (X ∪ Y) := by ext i; simp only [mem_sdiff,mem_union]; tauto
  have b : (E \ X) ∩ Y = E ∩ Y := by
    ext i; have : i ∈ X → i ∉ Y := fun h => disjoint_left.mp d h
    simp only [mem_inter, mem_sdiff]; tauto
  simpa only [a,b] using split w (E \ X) Y

namespace Data
variable {m : Data α β}

omit [Fintype β] in
theorem triangle_local (p : Part A B C D) (i : β) :
    m.u i (A ∪ B) + m.u i (A ∪ C) + m.u i (B ∪ C) ≤
    m.u i A + m.u i B + m.u i C + m.u i (A ∪ B ∪ C) := by
  let E := m.E i
  let a := m.μ (E ∩ A)
  let b := m.μ (E ∩ B)
  let c := m.μ (E ∩ C)
  let d := m.μ (E \ (A ∪ B ∪ C))
  have h := split m.w E (A ∪ B ∪ C)
  rw [cut _ _ (disjoint_union_left.mpr ⟨p.ac,p.bc⟩),cut _ _ p.ab] at h
  have big : 0.9895 ≤ a+b+c+d := by
    rw [add_comm _ d]
    exact le_trans (m.size i).1 h.ge
  have hA : m.μ (E \ A) = b+c+d := by
    simp only [b,c,d,μ]; linarith only [split m.w E A,h]
  have hB : m.μ (E \ B) = a+c+d := by
    simp only [a,c,d,μ]; linarith only [split m.w E B,h]
  have hC : m.μ (E \ C) = a+b+d := by
    simp only [a,b,d,μ]; linarith only [split m.w E C,h]
  have ab : m.μ (E \ (A ∪ B)) = c+d := by
    simp only [b,c,d,μ] at hA ⊢
    linarith only [minus m.w E p.ab,hA]
  have ac : m.μ (E \ (A ∪ C)) = b+d := by
    simp only [b,c,d,μ] at hA ⊢
    linarith only [minus m.w E p.ac,hA]
  have bc : m.μ (E \ (B ∪ C)) = a+d := by
    simp only [a,c,d,μ] at hB ⊢
    linarith only [minus m.w E p.bc,hB]
  change Binary.L (m.μ (E \ (A ∪ B))) + Binary.L (m.μ (E \ (A ∪ C))) +
    Binary.L (m.μ (E \ (B ∪ C))) ≤ Binary.L (m.μ (E \ A)) + Binary.L (m.μ (E \ B)) +
    Binary.L (m.μ (E \ C)) + Binary.L d
  rw [hA,hB,hC,ab,ac,bc]
  have t := Binary.triangle a b c d (m.nn _) (m.nn _) (m.nn _) (m.nn _) big
  linarith only [t]

theorem Fault.triangle (p : m.Fault A B C D) (g : m.Graph)
    (x : m.PicksO (A ∪ B)) (y : m.PicksO (A ∪ C)) (t : m.PicksO (B ∪ C)) : False := by
  have eq : m.h (A ∪ B ∪ C) = m.h D := by rw [← p.toPart.abc, m.symm]
  have co : m.μ (A ∪ B) + m.μ (A ∪ C) + m.μ (B ∪ C) =
      m.μ A + m.μ B + m.μ C + m.μ (A ∪ B ∪ C) := by
    unfold μ
    rw [mass_union m.w (disjoint_union_left.mpr ⟨p.ac,p.bc⟩),
      mass_union _ p.ab,mass_union _ p.ac,mass_union _ p.bc]
    ring
  have a := p.compare (congrArg (m.h A + m.h B + m.h C + ·) eq) (m.mem_ord A) (m.mem_ord B) (m.mem_ord C)
    (m.mem_ord (A ∪ B ∪ C)) (by
      simp only
      linarith only [m.o_lower g x,m.o_lower g y,m.o_lower g t,co])
  have v := a.2.2.2.2
  rw [x.2,y.2,t.2] at v
  have s := sum_le_sum (s := univ) (fun i _ => triangle_local (m := m) p.toPart i)
  simp only [u,sum_add_distrib] at s
  simp only [O,ordValue] at v
  unfold μ at co
  linarith only [s,v,co]

abbrev family (m : Data α β) (Y : Finset α) := active m.w m.E Y

omit [Fintype β] in
theorem disjoint_active (m : Data α β) {i j : β} (bc : Disjoint B C)
    (small : m.μ A < 0.0972)
    (hi : 0 < m.u i (A ∪ B)) (hj : 0 < m.u j (A ∪ C)) :
    Disjoint (m.E i) (m.E j) := by
  apply disjoint_left.mpr
  intro x a b
  have e := m.four i j ⟨x,mem_inter.mpr ⟨a,b⟩⟩
  have sub : m.E i ∩ m.E j ⊆ A ∪ (m.E i \ (A ∪ B) ∪ (m.E j \ (A ∪ C))) := by
    intro y
    have : y ∈ B → y ∉ C := fun h => disjoint_left.mp bc h
    simp only [mem_inter,mem_union,mem_sdiff]
    tauto
  have f := cover m.pos.le sub
  have h := cover (X := m.E i \ (A ∪ B) ∪ (m.E j \ (A ∪ C)))
    (Y := m.E i \ (A ∪ B)) (Z := m.E j \ (A ∪ C)) m.pos.le (Subset.refl _)
  change 0 < Binary.L (mass m.w (m.E i \ (A ∪ B))) at hi
  change 0 < Binary.L (mass m.w (m.E j \ (A ∪ C))) at hj
  unfold μ at small
  linarith only [hi,hj,Binary.active hi,Binary.active hj,h,f,e,small]

theorem star_bound (m : Data α β) (A B : Finset α) :
    (∑ i, m.u i (A ∪ B)) - (∑ i, m.u i B) ≤
      ∑ x ∈ A, load m.w m.E (m.family (A ∪ B)) x := by
  rw [← sum_sub_distrib,← charge]
  apply le_trans (restrict_active m.w m.E (A ∪ B) B)
  apply sum_le_sum
  intro i _
  simpa using unmatched m.pos.le (m.E i) A B ∅

theorem star_sep (m : Data α β) (bc : Disjoint B C) (small : m.μ A < 0.0972) (x : α) :
    load m.w m.E (m.family (A ∪ B)) x = 0 ∨ load m.w m.E (m.family (A ∪ C)) x = 0 := by
  by_cases h : ∃ i ∈ m.family (A ∪ B), x ∈ m.E i
  · obtain ⟨i,hi,xh⟩ := h
    right
    apply sum_eq_zero
    intro j hj
    exact if_neg (disjoint_left.mp
      (m.disjoint_active bc small (mem_filter.mp hi).2 (mem_filter.mp hj).2) xh)
  left
  apply sum_eq_zero
  intro i hi
  exact if_neg (fun xi => h ⟨i,hi,xi⟩)

theorem Fault.star (p : m.Fault A B C D) (g : m.Graph)
    (x : m.PicksO (A ∪ B)) (y : m.PicksO (A ∪ C)) (t : m.PicksO (A ∪ D)) : False := by
  have opp := m.symm (B ∪ C)
  rw [p.toPart.swapAB.swapBC.opp] at opp
  have co : m.μ (A ∪ B) + m.μ (A ∪ C) + m.μ (A ∪ D) = 4 + 2 * m.μ A := by
    have b := p.toPart.total m
    unfold μ at b ⊢
    rw [mass_union _ p.ab,mass_union _ p.ac,mass_union _ p.ad]
    linarith only [b]
  have a : 4 + 2 * m.μ A - 3 * 0.0648 ≤ m.h (A ∪ B) + m.h (A ∪ C) + m.h (B ∪ C) := by
    linarith only [co,opp,m.o_lower g x,m.o_lower g y,m.o_lower g t]
  have small : m.μ A < 0.0972 := by linarith only [a,p.below]
  have v := p.ord_compare (by linarith only [a,m.nn A])
  rw [← opp,x.2,y.2,t.2] at v
  have loadsum : (∑ i ∈ A, load m.w m.E (m.family (A ∪ B)) i) +
      (∑ i ∈ A, load m.w m.E (m.family (A ∪ C)) i) +
      (∑ i ∈ A, load m.w m.E (m.family (A ∪ D)) i) ≤ 4 * m.μ A := by
    rw [← sum_add_distrib,← sum_add_distrib,μ,mass,mul_sum]
    apply sum_le_sum
    intro i _
    have l := cap m.pos.le m.E _ i (g.incidence _ x.1 i)
    have n := cap m.pos.le m.E _ i (g.incidence _ y.1 i)
    have r := cap m.pos.le m.E _ i (g.incidence _ t.1 i)
    rcases m.star_sep p.bc small i with h|h
    · rw [h,zero_add]
      rcases m.star_sep p.cd small i with f|f
      · rwa [f,zero_add]
      · rwa [f,add_zero]
    · rw [h,add_zero]
      rcases m.star_sep p.bd small i with f|f
      · rwa [f,zero_add]
      · rwa [f,add_zero]
  have non : 0 ≤ ∑ i, m.u i A := sum_nonneg fun i _ => c_nonneg _ _ _
  have j := m.star_bound A B
  have k := m.star_bound A C
  have l := m.star_bound A D
  have tot := p.toPart.total m
  have n := m.nn A
  simp only [O,ordValue] at v
  simp only [μ,u] at co non j k l tot n loadsum
  linarith only [v,co,non,j,k,l,tot,n,loadsum]

end Data
end FP.BinF
