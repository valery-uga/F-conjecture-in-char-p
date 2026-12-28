import BinaryBounds
namespace FP.BinF
open Finset FP.Matching
variable {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β]
variable {A B C D : Finset α}

/-- The argument works also with empty flags. -/
structure Part (A B C D : Finset α) : Prop where
  ab : Disjoint A B
  ac : Disjoint A C
  ad : Disjoint A D
  bc : Disjoint B C
  bd : Disjoint B D
  cd : Disjoint C D
  cover : A ∪ B ∪ C ∪ D = univ

namespace Part
variable (p : Part A B C D)
include p

theorem facts (x : α) :
    ((x ∈ A ∨ x ∈ B ∨ x ∈ C ∨ x ∈ D) ∧
    (x ∈ A → x ∉ B) ∧ (x ∈ A → x ∉ C) ∧ (x ∈ A → x ∉ D) ∧
    (x ∈ B → x ∉ C) ∧ (x ∈ B → x ∉ D) ∧ (x ∈ C → x ∉ D)) := by
  have t : x ∈ A ∪ B ∪ C ∪ D := by rw [p.cover]; exact mem_univ _
  simp only [mem_union] at t
  exact ⟨by tauto,fun a => disjoint_left.mp p.ab a, fun a => disjoint_left.mp p.ac a,
    fun a => disjoint_left.mp p.ad a, fun a => disjoint_left.mp p.bc a,
    fun a => disjoint_left.mp p.bd a, fun a => disjoint_left.mp p.cd a⟩

theorem swapAB : Part B A C D :=
  ⟨p.ab.symm,p.bc,p.bd,p.ac,p.ad,p.cd, by rw [union_comm B A, p.cover]⟩
theorem swapBC : Part A C B D :=
  ⟨p.ac,p.ab,p.ad,p.bc.symm,p.cd,p.bd,by rw [union_right_comm A C B,p.cover]⟩
theorem swapCD : Part A B D C :=
  ⟨p.ab,p.ad,p.ac,p.bd,p.bc,p.cd.symm,by rw [union_right_comm _ D C,p.cover]⟩

theorem abc : Dᶜ = A ∪ B ∪ C := by
  ext x; have := p.facts x; simp only [mem_compl, mem_union]; tauto

theorem opp : (A ∪ B)ᶜ = C ∪ D := by
  ext x; have := p.facts x; simp only [mem_compl, mem_union]; tauto

omit [Fintype β] in
theorem total (m : Data α β) : m.μ A + m.μ B + m.μ C + m.μ D = 4 := by
  have x : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨p.ac,p.bc⟩
  have y : Disjoint (A ∪ B ∪ C) D :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨p.ad,p.bd⟩,p.cd⟩
  unfold Data.μ
  rw [← mass_union m.w p.ab, ← mass_union m.w x, ← mass_union m.w y, p.cover,m.total]

end Part

namespace Data
variable {m : Data α β}

structure Fault (m : Data α β) (A B C D : Finset α) : Prop extends Part A B C D where
  bad : m.h (A ∪ B) + m.h (A ∪ C) + m.h (B ∪ C) < m.h A + m.h B + m.h C + m.h D

namespace Fault
variable (p : m.Fault A B C D)
include p

theorem swapAB : m.Fault B A C D := by
  refine ⟨p.toPart.swapAB, ?_⟩
  rw [union_comm B A]
  linarith only [p.bad]

theorem swapBC : m.Fault A C B D := by
  refine ⟨p.toPart.swapBC, ?_⟩
  rw [union_comm C B]
  linarith only [p.bad]

theorem swapCD : m.Fault A B D C := by
  refine ⟨p.toPart.swapCD, ?_⟩
  have a := m.symm (A ∪ C)
  rw [p.toPart.swapBC.opp] at a
  have b := m.symm (B ∪ C)
  rw [p.toPart.swapAB.swapBC.opp] at b
  linarith only [p.bad,a,b]

theorem below : m.h (A ∪ B) + m.h (A ∪ C) + m.h (B ∪ C) < 4 := by
  linarith only [p.bad, p.toPart.total m, m.h_le A,m.h_le B,m.h_le C,m.h_le D]

/-- A violation and the slack inequality force all proposed flag entries
to be retained, with a strict inequality between their corrected values. -/
theorem compare {X Y U V : Finset α} {a b c d : Entry}
    (e : m.h X + m.h Y + m.h U + m.h V = m.h A + m.h B + m.h C + m.h D)
    (ax : a ∈ m.entries X) (by' : b ∈ m.entries Y)
    (cu : c ∈ m.entries U) (dv : d ∈ m.entries V)
    (budget : a.1 + b.1 + c.1 + d.1 - 0.196 ≤
      m.h (A ∪ B) + m.h (A ∪ C) + m.h (B ∪ C)) :
    m.Keep X a ∧ m.Keep Y b ∧ m.Keep U c ∧ m.Keep V d ∧
      m.h (A ∪ B) + m.h (A ∪ C) + m.h (B ∪ C) < a.2 + b.2 + c.2 + d.2 := by
  have h := p.bad
  rw [← e] at h
  have i := m.cost_bound ax
  have j := m.cost_bound by'
  have k := m.cost_bound cu
  have l := m.cost_bound dv
  have t : m.Keep X a := m.keep_of_close (by linarith only [h,budget,j,k,l])
  have u : m.Keep Y b := m.keep_of_close (by linarith only [h,budget,i,k,l])
  have v : m.Keep U c := m.keep_of_close (by linarith only [h,budget,i,j,l])
  have w : m.Keep V d := m.keep_of_close (by linarith only [h,budget,i,j,k])
  exact ⟨t,u,v,w,by linarith only [h,m.bound ax t,m.bound by' u,m.bound cu v,m.bound dv w]⟩

theorem ord_compare (budget : 4 - 0.196 ≤ m.h (A ∪ B) + m.h (A ∪ C) + m.h (B ∪ C)) :
    m.h (A ∪ B) + m.h (A ∪ C) + m.h (B ∪ C) < m.O A + m.O B + m.O C + m.O D := by
  have b := p.toPart.total m
  rw [← b] at budget
  exact (p.compare rfl (m.mem_ord A) (m.mem_ord B) (m.mem_ord C) (m.mem_ord D)
    budget).2.2.2.2

theorem one [DecidableEq β] (g : m.Graph) (x : m.PicksC (A ∪ B))
    (y : m.PicksO (B ∪ C)) (t : m.PicksO (B ∪ D)) : False := by
  obtain ⟨Z,z⟩ := x
  have o := m.symm (A ∪ C)
  rw [p.toPart.swapBC.opp] at o
  have budget : 1 + m.μ (delta A Z) + m.μ B + m.μ C + m.μ D - 0.196 ≤
      m.h (A ∪ B) + m.h (A ∪ C) + m.h (B ∪ C) := by
    have eq := Matching.cost m.w A B C D Z p.ab p.bc p.bd
    change 1 + m.μ _ + m.μ _ + m.μ _ = 1 + m.μ _ + m.μ _ + m.μ _ + m.μ _ + 2 * m.μ _ at eq
    linarith only [eq,m.nn (B \ Z),m.z_lower z,m.o_lower g y,m.o_lower g t,o]
  obtain ⟨a,_,_,_,v⟩ := p.compare rfl (m.mem_cen z.1 A) (m.mem_ord B)
    (m.mem_ord C) (m.mem_ord D) budget
  have h := Matching.one_center m.pos.le m.E A B C D Z p.ab p.ac p.ad p.bc p.bd p.cd
    (fun i _ => g.incidence _ y.1 i) (fun i _ => g.incidence _ t.1 i)
    (fun i j => m.five i j Z z.1) (fun i => (m.size i).1) (m.close z.1 a).1
    (fun i => m.outside i Z z.1) (m.unique_second z.1 z.2.1)
  rw [← o,z.2.2,y.2,t.2] at v
  change m.C _ _ + m.O _ + m.O _ < m.C _ _ + m.O _ + m.O _ + m.O _ at v
  change m.C _ _ + m.O _ + m.O _ + m.O _ ≤ m.C _ _ + m.O _ + m.O _ at h
  linarith only [v,h]

end Fault
end Data
end FP.BinF
