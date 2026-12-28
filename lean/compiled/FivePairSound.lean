import compiled.FivePairCheck

/-! All ordered pairs required by the characteristic-five reduction occur in
the sweep. This proof is independent of whether or how the sweep is run. -/
namespace FP.Five.Compiled
open Test
set_option maxHeartbeats 3000000

theorem scan_sound (book : Hints) (i j : I) (ij : i ≤ j) (q : G) (b : Bool)
    (bound : ℕ) (hb : bound < 26 + 1)
    (small : units (flip b (rep i) ^^^ word j q) ≤ (bound : ℤ))
    (active : 1081 * units (flip b (rep i) ^^^ word j q) + radius j ≤ 56211-radius i)
    (hard : HardPair (set (rep i)) (set (flip b (word j q))) (radius i) (radius j))
    (test : scan data book i.val (rep i) (charge data i.val) b
      (UInt64.ofNat (flip b (rep i))) (UInt64.ofNat bound)
      (Sweep.packCell j.val (word j q)) = true) : Pass i j q b := by
  let d := distance (UInt64.ofNat (flip b (rep i))) (Sweep.packCell j.val (word j q))
  have hd : (d.toNat : ℤ) = units (flip b (rep i) ^^^ word j q) :=
    distance_eq _ (flip_lt b (rep_lt i)) _ _
  have hn : ¬ UInt64.ofNat bound < d := by
    rw [UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt'
      (show bound < UInt64.size by change bound < 2^64; omega)]
    omega
  dsimp only [d] at hn
  exact accept_sound book i j ij q b d (by omega) hard
    (by simpa only [scan,hn,if_false] using test)

theorem visit_sound (book : Hints) (i j : I) (ij : i ≤ j) (q : G) (b : Bool)
    (hit₀ : Hit i (flip b (rep i)) j q (56211-radius i))
    (hard : HardPair (set (rep i)) (set (flip b (word j q))) (radius i) (radius j))
    (test : visit data book i.val (rep i) (charge data i.val) (band j).val b = true) :
    Pass i j q b := by
  obtain ⟨_,hl,⟨m,hm,ht,he⟩,hs,ha⟩ := hit₀
  have l := hl (band j) le_rfl
  have r := charge_eq i
  have x := lower i
  have y : 14029 ≤ lo (band j) := by
    rw [←(band_data (band j)).2.1]
    exact lower _
  let bound := (56211 - charge data i.val - data.low.getD (band j).val 0)/1081
  have eb : (bound : ℤ) = (56211-radius i-lo (band j))/1081 := by
    unfold bound; rw [floor_eq]; omega
  have hb : bound < 27 := by omega
  have km := keys_mem (bound/2) m (by omega) hm (by omega)
  simp only [visit,turn_eq,key_eq] at test
  have c := Array.all_eq_true_iff_forall_mem.mp test m km
  rw [he] at c
  have mem : Sweep.packCell j.val (word j q) ∈
      data.buckets.getD ((band j).val * 4096 + key (word j q)) #[] := by
    simpa only [data,Sweep.pos] using Sweep.mem j q
  have t := Array.all_eq_true_iff_forall_mem.mp c _ mem
  exact scan_sound book i j ij q b bound hb (by omega) ha hard t

theorem row_sound (book : Hints) (i j : I) (ij : i ≤ j) (q : G) (b : Bool)
    (hit₀ : Hit i (flip b (rep i)) j q (56211-radius i))
    (hard : HardPair (set (rep i)) (set (flip b (word j q))) (radius i) (radius j))
    (test : row data book i.val = true) : Pass i j q b := by
  have ord : ¬(band j).val < (band i).val := not_lt.mpr (band_order ij)
  have ce := charge_eq i
  have le := lo_bound j
  have hp := hard.2.2.2.2.2.2.2
  have hn : ¬ ((band j).val < (band i).val ∨ charge data i.val +
        (lo (band j)).toNat + 2162 ≥ 56212) := by
    have y : 14029 ≤ lo (band j) := by
      rw [←(band_data (band j)).2.1]
      exact lower _
    omega
  unfold row at test
  have c := List.all_eq_true.mp test (band j).val (List.mem_range.mpr (band j).isLt)
  simp only [repr_eq,group_eq,floor_eq,hn,if_false,Bool.and_eq_true] at c
  apply visit_sound book i j ij q b hit₀ hard
  cases b
  · exact c.1
  · exact c.2

theorem sound (s : String) (h : run data s 395589 = true) : Triple.PairScan := by
  intro i j ij hi q _ b x y hit₀ hard _
  have lt : i.val < 395589 := by
    have t : i.val ≤ j.val := ij
    omega
  exact row_sound (hints s) i j ij q b hit₀ hard
    (Array.all_eq_true_iff_forall_mem.mp h _ (Array.mem_range.mpr lt))

end FP.Five.Compiled
