import SevenColumns
namespace FP.Seven.Packed
open Finset

theorem max_correct (f : Label → ℕ) (v : Label → ℕ → ℕ)
    (h : ∀ j, Has width (f j) (v j)) (hb : ∀ j i, v j i ≤ 16) :
    Has width (maxi f) (fun i => univ.sup (fun j => v j i)) := by
  have aux (l : List Label) :
      Has width (l.foldr (fun j m => mx width (f j) m) 0)
        (fun i => l.toFinset.sup (fun j => v j i)) := by
    induction l with
    | nil => simp [Has,digit]
    | cons j l ih =>
      rw [List.foldr_cons,List.toFinset_cons]
      refine ((h j).max ih (fun i _ => (hb j i).trans (by decide))
         (fun i _ => Finset.sup_le (fun k _ => (hb k i).trans (by decide)))).congr ?_
      intro i _
      rw [Finset.sup_insert]
  simpa only [maxi,List.toFinset_finRange] using aux (List.finRange 16)

theorem mVal_correct : Has width mVal (fun i => (maskSet i).card) := by
  simpa only [mVal,inter_univ] using count_correct univ

theorem aVal_correct : Has width aVal (fun i => a (maskSet i)) :=
  max_correct _ (fun j i => (maskSet i ∩ block j).card)
    (fun _ => count_correct _) (fun _ _ => card_bound _)

theorem bVal_correct : Has width bVal (fun i => b (maskSet i)) := by
  unfold bVal b
  simp_rw [sdiff_eq_inter_compl]
  exact max_correct _ (fun j i => (maskSet i ∩ (block j)ᶜ).card)
    (fun _ => count_correct _) (fun _ _ => card_bound _)

theorem cVal_correct : Has width cVal (fun i => c (maskSet i)) := by
  let val (j k : Label) (i : ℕ) :=
    if (block j ∩ block k).card = 3 then (maskSet i ∩ (block j ∪ block k)).card else 0
  have hb (j k : Label) (i : ℕ) : val j k i ≤ 16 := by
    unfold val
    split
    · exact card_bound _
    · decide
  apply max_correct _ (fun j i => univ.sup (fun k => val j k i)) _ (fun j i =>
      Finset.sup_le (fun k _ => hb j k i))
  intro j
  apply max_correct _ (val j) _ (hb j)
  intro k
  unfold val
  split
  · exact count_correct _
  · simp [Has,digit]

def value (m a b c : ℕ) : ℕ :=
  max 43 (max (5*m) (max (3*m+2*c+2) (max (5*a+15)
    (max (3*a+2*b+13) (max (m+3*a+c+11) (max (a+c+31) (b+37)))))))

theorem value_cast (m a b c : ℕ) :
    (value m a b c : ℤ) = coeff m a b c + 43 := by
  unfold value coeff
  omega

theorem value_bound {m a b c : ℕ} (hm : m ≤ 16) (ha : a ≤ 16) (hb : b ≤ 16) (hc : c ≤ 16) :
    value m a b c ≤ 100 := by
  unfold value
  omega

theorem aggregate_correct {x y z w : ℕ} {m a b c : ℕ → ℕ}
    (hm : Has width x m) (ha : Has width y a) (hb : Has width z b) (hc : Has width w c)
    (bd : ∀ i, m i ≤ 16 ∧ a i ≤ 16 ∧ b i ≤ 16 ∧ c i ≤ 16) :
    Has width (aggregate x y z w) (fun i => value (m i) (a i) (b i) (c i)) := by
  have h0 := filled width (by decide : 43 < 1024)
  have h1 := hm.mul 5 (by intro i _; have := bd i; omega)
  have h2 := ((hm.mul 3 (by intro i _; have := bd i; omega)).add
      (hc.mul 2 (by intro i _; have := bd i; omega)) (by intro i _; have := bd i; omega)).add
      (filled width (by decide : 2 < 1024)) (by intro i _; have := bd i; omega)
  have h3 := (ha.mul 5 (by intro i _; have := bd i; omega)).add
      (filled width (by decide : 15 < 1024)) (by intro i _; have := bd i; omega)
  have h4 := ((ha.mul 3 (by intro i _; have := bd i; omega)).add
      (hb.mul 2 (by intro i _; have := bd i; omega)) (by intro i _; have := bd i; omega)).add
      (filled width (by decide : 13 < 1024)) (by intro i _; have := bd i; omega)
  have h5 := ((hm.add (ha.mul 3 (by intro i _; have := bd i; omega))
      (by intro i _; have := bd i; omega)).add hc (by intro i _; have := bd i; omega)).add
      (filled width (by decide : 11 < 1024)) (by intro i _; have := bd i; omega)
  have h6 := (ha.add hc (by intro i _; have := bd i; omega)).add
      (filled width (by decide : 31 < 1024)) (by intro i _; have := bd i; omega)
  have h7 := hb.add (filled width (by decide : 37 < 1024)) (by intro i _; have := bd i; omega)
  refine h0.max (h1.max (h2.max (h3.max (h4.max (h5.max (h6.max h7 ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_)
      ?_ ?_) ?_ ?_) ?_ ?_ <;> intro i _ <;> have := bd i <;> omega

def lookup (i : ℕ) := value (maskSet i).card (a (maskSet i)) (b (maskSet i)) (c (maskSet i))

theorem args (i : ℕ) :
    (maskSet i).card ≤ 16 ∧ a (maskSet i) ≤ 16 ∧ b (maskSet i) ≤ 16 ∧ c (maskSet i) ≤ 16 := by
  have hm := card_bound (maskSet i)
  have h := bounds (maskSet i)
  omega

theorem table_correct : Has width table lookup :=
  aggregate_correct mVal_correct aVal_correct bVal_correct cVal_correct args

theorem lookup_bound (i : ℕ) : lookup i ≤ 100 :=
  value_bound (args i).1 (args i).2.1 (args i).2.2.1 (args i).2.2.2

theorem read_mask (I : Sub) : (lookup (mask I) : ℤ) = g I + 43 := by
  rw [lookup,maskSet_mask,value_cast]
  rfl

end FP.Seven.Packed
