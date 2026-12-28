import compiled.ThreeDictionary
import compiled.ThreeRun
import ThreeSquareFinite
import ThreeMapFinal

/-!
Bridge the pure array enumeration to the original table. The check tests
every ordered pair of live rows in range and *all* 2,106 group images,
without any dimension, stabilizer or flag filters. Four stored costs
minus one stored cost overcount the actual expression by three, hence
the constant 140 in accepted corresponds to the required 137.
-/
namespace FP.Three.Fast
open Descent
open scoped symmDiff

theorem unpack_and (x y : ℕ) : unpack (x &&& y) = unpack x ∩ unpack y := by
  ext i
  simp [unpack,Nat.testBit_and]
  tauto

theorem unpack_or (x y : ℕ) : unpack (x ||| y) = unpack x ∪ unpack y := by
  ext i
  simp [unpack,Nat.testBit_or]
  tauto

theorem unpack_xor (x y : ℕ) : unpack (x ^^^ y) = unpack x ∆ unpack y := by
  ext i
  simp only [unpack,Finset.mem_filter,Finset.mem_univ,Finset.mem_symmDiff,Nat.testBit_xor]
  cases x.testBit i.val <;> cases y.testBit i.val <;> simp

theorem unpack_sub (x y : ℕ) : unpack (x ^^^ (x &&& y)) = unpack x \ unpack y := by
  rw [unpack_xor,unpack_and]
  ext i
  simp [Finset.mem_symmDiff]
  tauto

theorem accepted_bound {v : Data} (hv : Correct v) (x y total : ℕ)
    (test : accepted v x y total) :
    let X := unpack x
    let Y := unpack y
    table.h (X ∩ Y) + table.h (X \ Y) + table.h (Y \ X) + table.h (X ∪ Y) -
      total - table.h (X ∆ Y) ≤ 137 := by
  simp only [accepted,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,hz⟩,limit⟩ := test
  have a := hv _ ha
  have b := hv _ hb
  have c := hv _ hc
  have d := hv _ hd
  have z := hv _ hz
  rw [unpack_and] at a
  rw [unpack_sub] at b
  rw [show unpack (y ^^^ (x &&& y)) = unpack y \ unpack x by
    rw [Nat.and_comm,unpack_sub]] at c
  rw [unpack_or] at d
  rw [unpack_xor] at z
  dsimp only
  omega

theorem in_data (i : I) : row i ∈ data := Array.mem_ofFn.mpr ⟨i,rfl⟩

theorem checked {i j : I} (li : Active table i) (lj : Active table j)
    (ord : ordered i j) (a : 3*price i < W) (b : price i + 2*price j < W) (g : G) :
    accepted (build grids data) (repMask i) (image (grid g) (repMask j)) ((row i).h+(row j).h) := by
  have pi : ((row i).h : ℤ) = price i := rfl
  have pj : ((row j).h : ℤ) = price j := rfl
  unfold W at a b
  unfold ordered at ord
  have hi : row i ∈ data.filter first :=
    Array.mem_filter.mpr ⟨in_data i,by
      rw [first,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨(active_iff i).mp li,by omega⟩⟩
  have hj : row j ∈ data.filter Row.live :=
    Array.mem_filter.mpr ⟨in_data j,(active_iff j).mp lj⟩
  have m : (data.filter Row.live).all (rowCheck (build grids data) grids (data.filter first)) :=
    passed
  have each := Array.all_eq_true_iff_forall_mem.mp m _ hj
  rw [rowCheck] at each
  have inner := Array.all_eq_true_iff_forall_mem.mp each _ hi
  rw [if_pos (by omega : (row i).h ≤ (row j).h ∧
    (row i).h + 2*(row j).h < 10172953340)] at inner
  exact Array.all_eq_true_iff_forall_mem.mp inner _
    (Array.mem_map.mpr ⟨grid g,(grids_iff _).mpr ⟨g,rfl⟩,rfl⟩)

theorem pairs : Pairs table := by
  constructor
  intro i j ha hb h s t g
  dsimp only
  intro _ _
  have raw := accepted_bound dictionary_ok _ _ _ (checked ha hb h s t g)
  dsimp only at raw
  rw [image_eq, Nat.cast_add, show ((row i).h : ℤ) = price i from rfl,
    show ((row j).h : ℤ) = price j from rfl] at raw
  exact raw

theorem all_inputs : Descent.SquareInputs table.h :=
  square_inputs squares_verified pairs

theorem characteristic_three {M : Numerical.Space} (facts : IntersectionFacts M) :
    M.AtDegree (-4248000) :=
  at_degree facts squares_verified pairs

theorem margin {M : Numerical.Space} (facts : IntersectionFacts M) (F : M.Curve) (hf : M.IsF F) :
    893 ≤ M.degree (divisor facts) F := f_margin facts squares_verified pairs F hf

theorem theorem_5_1 {M : Numerical.Space} (facts : IntersectionFacts M) (R : MapFacts facts) :
    R.overK (curve facts) ∧ R.imageField (curve facts) = ⊤ ∧ (∃ t, R.interior (curve facts) t) ∧
    IntegralPresentation facts (divisor facts) ∧ M.FNef (divisor facts) ∧
    M.degree (divisor facts) (curve facts) = -4248000 :=
  theorem_5_1_of_squares facts R squares_verified pairs

#print axioms pairs
#print axioms theorem_5_1
end FP.Three.Fast
