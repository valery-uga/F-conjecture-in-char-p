import SevenTest

namespace FP.Seven.Packed
open Finset

def chooseColor (I J K : Sub) : Coloring := fun n =>
  if hn : n < 16 then
    if (⟨n, hn⟩ : Label) ∈ I then 0 else
      if (⟨n, hn⟩ : Label) ∈ J then 1 else
        if (⟨n, hn⟩ : Label) ∈ K then 2 else 3
  else 3

def Fits (f : Coloring) (s : Select) (I : Sub) : Prop :=
  ∀ i : Label, s (f i.val).val = decide (i ∈ I)

theorem fits {I J K : Sub} (t : Triple I J K) :
    let f := chooseColor I J K
    Fits f A I ∧ Fits f B J ∧ Fits f C K ∧ Fits f U (I ∪ J ∪ K) ∧
    Fits f AB (I ∪ J) ∧ Fits f AC (I ∪ K) ∧ Fits f BC (J ∪ K) := by
  have hx (i : Label) :
      let v := (chooseColor I J K i.val).val
      A v = decide (i ∈ I) ∧ B v = decide (i ∈ J) ∧ C v = decide (i ∈ K) ∧
      U v = decide (i ∈ I ∪ J ∪ K) ∧ AB v = decide (i ∈ I ∪ J) ∧
      AC v = decide (i ∈ I ∪ K) ∧ BC v = decide (i ∈ J ∪ K) := by
    have hi := i.isLt
    by_cases hI : i ∈ I
    · have hJ := disjoint_left.mp t.ab hI
      have hK := disjoint_left.mp t.ac hI
      simp [chooseColor,hI,hJ,hK,hi,A,B,C,U,AB,AC,BC]
    · by_cases hJ : i ∈ J
      · have hK := disjoint_left.mp t.bc hJ
        simp [chooseColor,hI,hJ,hK,hi,A,B,C,U,AB,AC,BC]
      · by_cases hK : i ∈ K <;> simp [chooseColor,hI,hJ,hK,hi,A,B,C,U,AB,AC,BC]
  exact ⟨fun i => (hx i).1,fun i => (hx i).2.1,fun i => (hx i).2.2.1,
    fun i => (hx i).2.2.2.1,fun i => (hx i).2.2.2.2.1,fun i => (hx i).2.2.2.2.2.1,
    fun i => (hx i).2.2.2.2.2.2⟩

theorem code_mask {f : Coloring} {s : Select} {I : Sub} (h : Fits f s I) :
    codeOf f s 16 = mask I := by
  have hh (k : ℕ) (hk : k ≤ 16) : codeOf f s k = mask I % 2^k := by
    induction k with
    | zero => simp [codeOf,Nat.mod_one]
    | succ k ih =>
      have hm : s (f k).val = (mask I).testBit k := by
        let i : Label := ⟨k,hk⟩
        rw [show k = i.val by rfl,h i]
        have hb : (mask I).testBit i.val = true ↔ i ∈ I := by
          have hh : i ∈ maskSet (mask I) ↔ i ∈ I := by rw [maskSet_mask]
          simpa only [maskSet,mem_filter,mem_univ,true_and] using hh
        exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,hb])
      rw [codeOf,ih (by omega),hm,pow_succ,Nat.mod_mul,Nat.testBit_eq_decide_div_mod_eq]
      have h2 : (decide (mask I / 2 ^ k % 2 = 1)).toNat = mask I / 2^k % 2 := by
        rcases Nat.mod_two_eq_zero_or_one (mask I / 2^k) with e|e <;> rw [e] <;> decide
      rw [h2,add_comm]
  exact (hh 16 le_rfl).trans (Nat.mod_eq_of_lt (mask_bound I))

theorem code_split (f : Coloring) (s : Select) (n k : ℕ) :
    codeOf f s (n+k) = 2^n * codeOf (fun i => f (n+i)) s k + codeOf f s n := by
  induction k with
  | zero => simp [codeOf]
  | succ k ih =>
    rw [← Nat.add_assoc,codeOf,codeOf,ih,pow_add]
    ring

def upper (f : Coloring) : Coloring := fun i => f (9+i)
def high (f : Coloring) (s : Select) := codeOf (upper f) s 7
def top (I : Sub) := mask I / 512

theorem high_mask {f : Coloring} {s : Select} {I : Sub} (h : Fits f s I) :
    high f s = top I := by
  have hm : mask I = 512 * high f s + codeOf f s 9 :=
    (code_mask h).symm.trans (code_split f s 9 7)
  rw [top,hm,add_comm,Nat.add_mul_div_left _ _ (by decide : 0 < 512),
    Nat.div_eq_of_lt (show codeOf f s 9 < 512 from code_bound f s 9),zero_add]

theorem extract_mask {f : Coloring} {s : Select} {I : Sub} (h : Fits f s I) :
    (extractVal f (high f s) s : ℤ) = g I + 43 := by
  have hm : 2^9 * high f s + codeOf f s 9 = mask I :=
    (code_split f s 9 7).symm.trans (code_mask h)
  rw [extractVal,hm,read_mask]

theorem high_sum (f : Coloring) {s l r : Select}
    (h : ∀ v : Fin 4, (s v.val).toNat = (l v.val).toNat + (r v.val).toNat) :
    high f s = high f l + high f r := by
  have aux (k : ℕ) : codeOf (upper f) s k = codeOf (upper f) l k + codeOf (upper f) r k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [codeOf,codeOf,codeOf,h,ih]
      ring
  exact aux _

theorem high_ab (f) : high f AB = high f A + high f B := high_sum f (by decide +kernel)
theorem high_ac (f) : high f AC = high f A + high f C := high_sum f (by decide +kernel)
theorem high_bc (f) : high f BC = high f B + high f C := high_sum f (by decide +kernel)
theorem high_u (f) : high f U = high f A + high f B + high f C := by
  rw [← high_ab]
  exact high_sum f (by decide +kernel)

/-- The finite condition evaluated by the kernel. -/
def Exhaustive := ∀ f : Coloring, high f A ≥ high f B → high f B ≥ high f C →
  test 9 (high f A) (high f B) (high f C) = true

def Good (I J K : Sub) := 0 ≤ margin I J K ∧ margin I J K ≤ 18

theorem ordered_good (checks : Exhaustive) {I J K : Sub} (t : Triple I J K)
    (hIJ : top I ≥ top J) (hJK : top J ≥ top K) : Good I J K := by
  let f := chooseColor I J K
  obtain ⟨ha,hb,hc,hu,hab,hac,hbc⟩ := fits t
  have he := checks f (by rw [high_mask ha,high_mask hb]; exact hIJ)
    (by rw [high_mask hb,high_mask hc]; exact hJK)
  have hsize : high f A + high f B + high f C < 128 := by
    rw [← high_u]; exact code_bound (upper f) U 7
  have h0 := test_sound f hsize he
  have hp : (pos f (high f A) (high f B) (high f C) : ℤ) =
      g (I ∪ J ∪ K)+43+(g I+43)+(g J+43)+(g K+43) := by
    unfold pos
    rw [← high_u]
    simp only [f,Nat.cast_add,extract_mask hu,extract_mask ha,extract_mask hb,extract_mask hc]
  have hn : (neg f (high f A) (high f B) (high f C) : ℤ) =
      g (I ∪ J)+43+(g (I ∪ K)+43)+(g (J ∪ K)+43) := by
    unfold neg
    rw [← high_ab,← high_ac,← high_bc]
    simp only [f,Nat.cast_add,extract_mask hab,extract_mask hac,extract_mask hbc]
  unfold Good margin
  omega

variable {I J K : Sub}

theorem swap_first : Good I J K ↔ Good J I K := by
  have h : margin I J K = margin J I K := by
    unfold margin
    rw [union_comm J I]
    ring
  unfold Good
  rw [h]

theorem swap_last : Good I J K ↔ Good I K J := by
  have h : margin I J K = margin I K J := by
    unfold margin
    rw [union_assoc,union_assoc I K,union_comm K J]
    ring
  unfold Good
  rw [h]

theorem all_good (checks : Exhaustive) (t : Triple I J K) : Good I J K := by
  rcases le_total (top J) (top I) with hj | hi
  · rcases le_total (top K) (top J) with hk | hk
    · exact ordered_good checks t hj hk
    · rcases le_total (top K) (top I) with h | h
      · exact swap_last.mpr (ordered_good checks ⟨t.a,t.c,t.b,t.ac,t.ab,t.bc.symm⟩ h hk)
      · exact swap_last.mpr (swap_first.mpr
          (ordered_good checks ⟨t.c,t.a,t.b,t.ac.symm,t.bc.symm,t.ab⟩ h hj))
  · rcases le_total (top K) (top I) with hk | hk
    · exact swap_first.mpr (ordered_good checks ⟨t.b,t.a,t.c,t.ab.symm,t.bc,t.ac⟩ hi hk)
    · rcases le_total (top K) (top J) with h | h
      · exact swap_first.mpr (swap_last.mpr
          (ordered_good checks ⟨t.b,t.c,t.a,t.bc,t.ab.symm,t.ac.symm⟩ h hk))
      · exact swap_first.mpr (swap_last.mpr (swap_first.mpr
          (ordered_good checks ⟨t.c,t.b,t.a,t.bc.symm,t.ac.symm,t.ab.symm⟩ h hi)))

theorem finite_of_checks (checks : Exhaustive) : FiniteCheck := by
  intro V hsize _ R hr hr' S hs hs'
  obtain ⟨hrv,hvr⟩ := subset_erase.mp hr'
  obtain ⟨hsr,hrs⟩ := subset_erase.mp hs'
  have hv : V.Nonempty := card_pos.mp (by omega)
  have tt : Triple (V \ R) (R \ S) S := by
    refine ⟨⟨_,mem_sdiff.mpr ⟨first_mem hv,hvr⟩⟩,⟨_,mem_sdiff.mpr ⟨first_mem hr,hrs⟩⟩,hs,?_,?_,?_⟩
    · exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
    · exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (hsr hy)
    · exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 hy
  have h1 : V \ R ∪ R \ S = V \ S := by
    ext x
    simp only [mem_union,mem_sdiff]
    by_cases hrx : x ∈ R
    · simp [hrx,hrv hrx]
    · simp [hrx,show x ∉ S from fun hx => hrx (hsr hx)]
  have h2 : V \ R ∪ S = V \ (R \ S) := by
    ext x
    simp only [mem_union,mem_sdiff]
    by_cases hsx : x ∈ S
    · simp [hsx,hrv (hsr hsx)]
    · simp [hsx]
  have h3 : R \ S ∪ S = R := sdiff_union_of_subset hsr
  have h4 : V \ R ∪ R \ S ∪ S = V := by
    rw [h1,sdiff_union_of_subset (hsr.trans hrv)]
  have hloop : loopValue V R S = margin (V \ R) (R \ S) S := by
    unfold loopValue margin
    rw [h4,h1,h2,h3]
    ring
  rw [hloop]
  exact all_good checks tt

end FP.Seven.Packed
