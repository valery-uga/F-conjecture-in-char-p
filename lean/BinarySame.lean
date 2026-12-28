import BinaryOrdinary
set_option maxHeartbeats 400000
namespace FP.BinF
open Finset FP.Matching
variable {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β]
variable {A B C D Z : Finset α}

omit [Fintype α] in
theorem same_cost (w : ℚ) (Z : Finset α) (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) :
    mass w (delta (A ∪ B) Z) + mass w (delta (A ∪ C) Z) + mass w (B ∪ C) =
    mass w (delta A Z) + mass w (delta (A ∪ B ∪ C) Z) + mass w B + mass w C := by
  have t : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨ac,bc⟩
  simp only [delta_size]
  rw [inter_comm _ Z,inter_comm (A ∪ C) Z,inter_comm A Z,inter_comm (A ∪ B ∪ C) Z]
  rw [cut w Z t,cut w Z ab,cut w Z ac,mass_union w t,mass_union w ab,mass_union w ac,mass_union w bc]
  ring

omit [Fintype α] in
theorem pieces (w : ℚ) (E Y Z : Finset α) :
    mass w (E ∩ Y) = mass w (E ∩ Z ∩ Y) + mass w ((E \ Z) ∩ Y) := by
  have s := split w (E ∩ Y) Z
  have a : (E ∩ Y) \ Z = (E \ Z) ∩ Y := by ext x; simp only [mem_sdiff,mem_inter]; tauto
  have b : E ∩ Y ∩ Z = E ∩ Z ∩ Y := by ext x; simp only [mem_inter]; tauto
  rw [a,b,add_comm] at s
  exact s.symm

namespace Data
variable {m : Data α β}

omit [Fintype β] in
theorem same_cross (p : Part A B C D) (z : Z ∈ m.blocks) (i : β) (cr : Cross (m.E i) Z) :
    m.v i Z (A ∪ B) + m.v i Z (A ∪ C) + m.u i (B ∪ C) ≤
    m.v i Z A + m.v i Z (A ∪ B ∪ C) + m.u i B + m.u i C := by
  let E := m.E i
  let a := m.μ (E ∩ Z ∩ A)
  let b := m.μ (E ∩ Z ∩ B)
  let c := m.μ (E ∩ Z ∩ C)
  let d := m.μ ((E \ Z) \ (A ∪ B ∪ C))
  let e := m.μ ((E \ Z) ∩ B)
  let f := m.μ ((E \ Z) ∩ C)
  let x := m.μ (E \ (B ∪ C))
  have dc : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨p.ac,p.bc⟩
  have l : m.μ ((E \ Z) \ (A ∪ B)) = d + f := (minus m.w (E \ Z) dc).symm
  have r : m.μ ((E \ Z) \ (A ∪ C)) = d + e := by
    have t := minus m.w (E \ Z) (disjoint_union_left.mpr ⟨p.ab,p.bc.symm⟩)
    rw [union_right_comm A C B] at t
    exact t.symm
  have mid : m.μ ((E \ Z) \ A) = d + e + f := by
    have t : m.μ ((E \ Z) \ (A ∪ B)) + e = m.μ ((E \ Z) \ A) := minus m.w (E \ Z) p.ab
    rw [← t,l,add_right_comm]
  have uc : m.μ (E \ C) = x + b + e := by
    have t := minus m.w E p.bc.symm
    rw [union_comm C B,pieces m.w E B Z,← add_assoc] at t
    exact t.symm
  have ub : m.μ (E \ B) = x + c + f := by
    have t := minus m.w E p.bc
    rw [pieces m.w E C Z,← add_assoc] at t
    exact t.symm
  have ab : m.μ (E ∩ Z ∩ (A ∪ B)) = a+b := cut m.w (E ∩ Z) p.ab
  have ac : m.μ (E ∩ Z ∩ (A ∪ C)) = a+c := cut m.w (E ∩ Z) p.ac
  have abc : m.μ (E ∩ Z ∩ (A ∪ B ∪ C)) = a+b+c := by
    exact (cut m.w (E ∩ Z) dc).trans (congrArg (· + c) ab)
  have norm (I : Finset α) : E \ (Z ∪ I) = (E \ Z) \ I := by
    ext y; simp only [mem_sdiff,mem_union]; tauto
  have form (I : Finset α) : m.v i Z I =
      max (Binary.L (m.μ (E ∩ Z ∩ I))) (Binary.L (m.μ ((E \ Z) \ I))) := by
    rw [← norm]
    simp only [v,center,if_pos cr]
    rfl
  rw [form,form,form,form,ab,ac,abc,l,r,mid]
  change max (Binary.L (a+b)) (Binary.L (d+f)) + max (Binary.L (a+c)) (Binary.L (d+e)) +
    Binary.L x ≤ max (Binary.L a) (Binary.L (d+e+f)) +
    max (Binary.L (a+b+c)) (Binary.L d) + Binary.L (m.μ (E \ B)) + Binary.L (m.μ (E \ C))
  rw [ub,uc]
  rcases le_or_gt (Binary.L x) 0 with h | h
  · have t := Binary.same_center a b c d e f (m.nn _) (m.nn _) (m.nn _) (m.nn _)
    linarith only [t,h,Binary.nonneg (x+c+f),Binary.nonneg (x+b+e)]
  have left : 0.486 ≤ a+b+c+x := by
    rw [← abc]
    refine le_trans (m.cross i Z z cr) (cover m.pos.le ?_)
    intro y hy
    by_cases f : y ∈ B ∪ C
    · exact mem_union_left _ (mem_inter.mpr ⟨hy,by
        rw [union_assoc]
        exact mem_union_right _ f⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hy).1,f⟩)
  have right : 0.486 ≤ d+e+f+x := by
    rw [← mid]
    refine le_trans (m.outside i Z z cr) (cover m.pos.le ?_)
    intro y hy
    by_cases f : y ∈ A
    · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,fun h =>
        (mem_union.mp h).elim (disjoint_left.mp p.ab f) (disjoint_left.mp p.ac f)⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hy,f⟩)
  have miss : a+d ≤ x := by
    have dj : Disjoint (E ∩ Z ∩ A) ((E \ Z) \ (A ∪ B ∪ C)) := by
      apply disjoint_left.mpr
      intro y h t
      exact (mem_sdiff.mp (mem_sdiff.mp t).1).2 (mem_inter.mp (mem_inter.mp h).1).2
    unfold a d x μ
    rw [← mass_union m.w dj]
    apply monotone_mass m.pos.le
    intro y hy
    rcases mem_union.mp hy with ha|hd
    · obtain ⟨h',f'⟩ := mem_inter.mp ha
      exact mem_sdiff.mpr ⟨(mem_inter.mp h').1,fun h =>
        (mem_union.mp h).elim (disjoint_left.mp p.ab f') (disjoint_left.mp p.ac f')⟩
    · obtain ⟨h',f'⟩ := mem_sdiff.mp hd
      rw [union_assoc] at f'
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp h').1,fun h => f' (mem_union_right _ h)⟩
  have k := Binary.same_positive a b c d e f x (m.nn _) (m.nn _) (m.nn _) (m.nn _)
    (m.nn _) (m.nn _) left right miss h
  linarith only [k,le_max_left (Binary.L a) (Binary.L (d+e+f)),
    le_max_right (Binary.L (a+b+c)) (Binary.L d)]

omit [Fintype β] in
theorem same_local (p : Part A B C D) (z : Z ∈ m.blocks) (i : β)
    (lo : m.μ (Z \ A) ≤ 0.598) (hi : m.μ ((A ∪ B ∪ C) \ Z) ≤ 0.598) :
    m.v i Z (A ∪ B) + m.v i Z (A ∪ C) + m.u i (B ∪ C) ≤
    m.v i Z A + m.v i Z (A ∪ B ∪ C) + m.u i B + m.u i C := by
  by_cases cr : Cross (m.E i) Z
  · exact same_cross p z i cr
  have off : 0.0405 ≤ mass m.w (m.E i \ (B ∪ C)) := by
    unfold μ at lo hi
    rcases not_and_or.mp cr with a|b
    · have a' := not_not.mp a
      have sub : m.E i ⊆ (Z \ A) ∪ (m.E i \ (B ∪ C)) := by
        intro y hy
        by_cases f : y ∈ A
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hy,fun t =>
            (mem_union.mp t).elim (disjoint_left.mp p.ab f) (disjoint_left.mp p.ac f)⟩)
        · exact mem_union_left _ (mem_sdiff.mpr ⟨a' hy,f⟩)
      linarith only [cover m.pos.le sub,lo,(m.size i).1]
    · have b' := not_not.mp b
      have sub : m.E i ⊆ ((A ∪ B ∪ C) \ Z) ∪ (m.E i \ (B ∪ C)) := by
        intro y hy
        by_cases f : y ∈ B ∪ C
        · have g : y ∈ A ∪ B ∪ C := by rw [union_assoc]; exact mem_union_right _ f
          exact mem_union_left _ (mem_sdiff.mpr ⟨g,disjoint_left.mp b' hy⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hy,f⟩)
      linarith only [cover m.pos.le sub,hi,(m.size i).1]
  have h : m.u i (B ∪ C) = 0 := Binary.zero off
  rw [h]
  simp only [v,center,if_neg cr,zero_add]
  exact add_nonneg (c_nonneg _ _ _) (c_nonneg _ _ _)

theorem Fault.same (p : m.Fault A B C D) (g : m.Graph)
    (x : m.PicksZ (A ∪ B) Z) (y : m.PicksZ (A ∪ C) Z) (t : m.PicksO (B ∪ C)) : False := by
  have eq : m.h (A ∪ B ∪ C) = m.h D := by rw [← p.toPart.abc,m.symm]
  have co := same_cost m.w Z p.ab p.ac p.bc
  have budget : 1 + m.μ (delta A Z) + m.μ B + m.μ C +
      (1 + m.μ (delta (A ∪ B ∪ C) Z)) - 0.196 ≤
      m.h (A ∪ B) + m.h (A ∪ C) + m.h (B ∪ C) := by
    have a := m.z_lower x
    have b := m.z_lower y
    have c := m.o_lower g t
    unfold μ at a b c ⊢
    linarith only [a,b,c,co]
  obtain ⟨a,_,_,d,v⟩ := p.compare (congrArg (m.h A + m.h B + m.h C + ·) eq)
    (m.mem_cen x.1 A) (m.mem_ord B) (m.mem_ord C) (m.mem_cen x.1 (A ∪ B ∪ C)) budget
  have s := sum_le_sum (s := univ) (fun i _ => same_local p.toPart x.1 i
    (m.close x.1 a).1 (m.close x.1 d).2)
  rw [x.2.2,y.2.2,t.2] at v
  simp only [Data.C,O,cenValue,ordValue] at v
  simp only [sum_add_distrib,u,Data.v] at s
  linarith only [v,s,co]

end Data
end FP.BinF
