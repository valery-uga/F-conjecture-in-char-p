import BinaryError
import BinaryLocal
namespace FP.BinF.Data
open Finset FP.Matching
variable {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β]
variable {A B C D Z W J : Finset α} {m : Data α β}

/-- Sum the local allocations. Each of three error terms is paid at most
once per label, while the two opposite cells contribute two full ramps. -/
theorem Near.sum_bound (n : m.Near A B C D Z W J)
    (k : m.Keep (A ∪ B) (m.cen Z (A ∪ B))) (l : m.Keep (A ∪ C) (m.cen W (A ∪ C))) :
    2 * 0.0405 + (∑ i, m.u i (B ∪ C)) + (∑ i, m.v i Z (A ∪ B)) +
      (∑ i, m.v i W (A ∪ C)) ≤
    (∑ i, m.u i A) + (∑ i, m.u i B) + (∑ i, m.u i C) + (∑ i, m.u i D) + 3 * m.μ J := by
  have h := sum_le_sum (s := univ) (fun i _ => n.local_bound i)
  simp only [sum_add_distrib] at h
  have a := m.pay_sum J (m.inner Z W) n.unique_inner
  have b := m.pay_sum J (m.paid Z (A ∪ B)) (n.unique_paid k)
  have c := m.pay_sum J (m.paid W (A ∪ C)) (n.swap.unique_paid l)
  linarith only [h,a,b,c,m.award_sum n.z n.w n.diff,m.award_sum n.turn.z n.turn.w n.turn.diff]

omit [Fintype β] in
theorem make_near (p : Part A B C D) (z : Z ∈ m.blocks) (w : W ∈ m.blocks)
    (d : Different Z W) (h : m.μ (Errors A B C D Z W) < 0.084) :
    m.Near A B C D Z W (Errors A B C D Z W) := by
  refine ⟨p,z,w,d,h,?_,?_,?_,?_⟩
  · intro x j a b
    by_contra t
    exact j (mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_sdiff.mpr ⟨mem_inter.mpr ⟨a,b⟩,t⟩))))
  · intro x j a b
    by_contra t
    exact j (mem_union_left _ (mem_union_left _ (mem_union_right _
      (mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_compl.mpr a,mem_compl.mpr b⟩,t⟩))))
  · intro x j a
    have t : x ∈ Z ∩ Wᶜ := Classical.byContradiction (fun u =>
      j (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨a,u⟩))))
    simpa only [mem_inter,mem_compl] using t
  · intro x j a
    have t : x ∈ Zᶜ ∩ W := Classical.byContradiction (fun u =>
      j (mem_union_right _ (mem_sdiff.mpr ⟨a,u⟩)))
    simpa only [mem_inter,mem_compl] using t

theorem Fault.different (p : m.Fault A B C D) (g : m.Graph)
    (x : m.PicksZ (A ∪ B) Z) (y : m.PicksZ (A ∪ C) W)
    (t : m.PicksO (B ∪ C)) (d : Different Z W) : False := by
  let J := Errors A B C D Z W
  have cost : 4 + 2 * m.μ J - 2 * 0.0105 ≤
      2 + m.μ (delta (A ∪ B) Z) + m.μ (delta (A ∪ C) W) + m.μ (B ∪ C) := by
    have eq := measure_error m.w p.toPart Z W
    rw [delta_size m.w Z W,m.half _ x.1,m.half _ y.1] at eq
    obtain ⟨i,hi⟩ := m.full Z x.1 W y.1 d
    have r := (m.size i).2
    rw [hi] at r
    unfold J μ
    linarith only [eq,r]
  have a : 4 + 2 * m.μ J - 2 * 0.0105 - 0.141 ≤
      m.h (A ∪ B) + m.h (A ∪ C) + m.h (B ∪ C) := by
    linarith only [cost,m.z_lower x,m.z_lower y,m.o_lower g t]
  have h : m.μ J < 0.084 := by linarith only [a,p.below]
  have v := p.ord_compare (by linarith only [a,m.nn J])
  have n := make_near p.toPart x.1 y.1 d h
  have b := n.sum_bound x.2.1 y.2.1
  have total := p.toPart.total m
  have r := m.nn J
  rw [x.2.2,y.2.2,t.2] at v
  simp only [Data.C,O,cenValue,ordValue] at v
  simp only [μ,Data.v,u] at b
  unfold μ at total cost r
  linarith only [v,total,cost,r,b]

end FP.BinF.Data
