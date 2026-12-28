import TableResidual11
import TableLoopZero
/-!
Move labels from a flag into the fourth flag until the sum of the
sizes of the first three flags is minimal among violations. On each
of the six ordered pairs, shrinking the first argument must now
strictly reduce the submodularity gap.
-/
namespace FP.Table.Residual
open Uniform Ties Loop.Global
variable {α : Type} [Fintype α] [DecidableEq α]
variable {h : Mask α → ℤ}

def Triple (h : Mask α → ℤ) (X Y Z : Mask α) :=
  h (join (join X Y) Z) + h X + h Y + h Z ≤ h (join X Y) + h (join X Z) + h (join Y Z)
def Tight (h : Mask α → ℤ) (X Y : Mask α) :=
  ∀ U, sub U X → U ≠ X → h U - h (join U Y) < h X - h (join X Y)
def Six (h : Mask α → ℤ) (X Y Z : Mask α) :=
  Tight h X Y ∧ Tight h X Z ∧ Tight h Y X ∧ Tight h Y Z ∧ Tight h Z X ∧ Tight h Z Y

omit [Fintype α] [DecidableEq α] in
theorem swap (X Y Z : Mask α) : Triple h X Y Z ↔ Triple h Y X Z := by
  unfold Triple
  rw [show join X Y = join Y X by funext i; simp [join,Bool.or_comm]]
  omega

omit [Fintype α] [DecidableEq α] in
theorem tail (X Y Z : Mask α) : Triple h X Y Z ↔ Triple h X Z Y := by
  unfold Triple
  rw [show join Y Z = join Z Y by funext i; simp [join,Bool.or_comm],
    show join (join X Y) Z = join (join X Z) Y by
      funext i; simp [join,Bool.or_comm,Bool.or_left_comm]]
  omega

theorem tight (sq : ∀ X, Squares h X) {X Y Z : Mask α} (ha : Apart X Y)
    (bad : ¬ Triple h X Y Z) (smaller : ∀ U, sub U X → U ≠ X → Triple h U Y Z) :
    Tight h X Y := by
  intro U hu hne
  have good := smaller U hu hne
  have m := two_parts h sq (join (join U Y) Z) (join X Z)
  have bit : ∀ u x y z : Bool, (u → x) → (x → y → False) →
      (((u || y) || z) || (x || z)) = ((x || y) || z) ∧
      (((u || y) || z) && (x || z)) = (u || z) := by decide
  rw [show join (join (join U Y) Z) (join X Z) = join (join X Y) Z from
      funext fun i => (bit _ _ _ _ (hu i) (ha i)).1,
    show meet (join (join U Y) Z) (join X Z) = join U Z from
      funext fun i => (bit _ _ _ _ (hu i) (ha i)).2] at m
  unfold Triple at bad good
  omega

theorem descend (sq : ∀ X, Squares h X)
    (X Y Z : Mask α) (hxy : Apart X Y) (hxz : Apart X Z) (hyz : Apart Y Z)
    (test : ∀ U V W, sub U X → sub V Y → sub W Z → Six h U V W → Triple h U V W) :
    Triple h X Y Z := by
  classical
  by_contra bad
  let D := fun n => ∃ U V W : Mask α, sub U X ∧ sub V Y ∧ sub W Z ∧
    countLabels U + countLabels V + countLabels W = n ∧ ¬Triple h U V W
  have exists_bad : ∃ n, D n :=
    ⟨_,X,Y,Z,fun _ => id,fun _ => id,fun _ => id,rfl,bad⟩
  obtain ⟨U,V,W,hu,hv,hw,he,fail⟩ := Nat.find_spec exists_bad
  have nonbad {I J K} (hi : sub I X) (hj : sub J Y) (hk : sub K Z)
      (lt : countLabels I + countLabels J + countLabels K <
        countLabels U + countLabels V + countLabels W) : Triple h I J K := by
    by_contra hn
    have hh := Nat.find_min' exists_bad (show D _ from ⟨I,J,K,hi,hj,hk,rfl,hn⟩)
    omega
  have ss {I J : Mask α} (hi : sub I J) (hn : I ≠ J) : countLabels I < countLabels J :=
    lt_of_not_ge (fun h => hn (strict_mono hi h))
  have au : ∀ I, sub I U → I ≠ U → Triple h I V W := fun I hi hn =>
    nonbad (I:=I) (fun i h => hu i (hi i h)) hv hw (by have := ss hi hn;omega)
  have av : ∀ I, sub I V → I ≠ V → Triple h I U W := fun I hi hn =>
    (swap _ _ _).mp (nonbad hu (J:=I) (fun i h => hv i (hi i h)) hw (by have := ss hi hn;omega))
  have aw : ∀ I, sub I W → I ≠ W → Triple h I U V := fun I hi hn =>
    (swap _ _ _).mp ((tail _ _ _).mp
      (nonbad hu hv (K:=I) (fun i h => hw i (hi i h)) (by have := ss hi hn;omega)))
  have uv : Apart U V := fun i a b => hxy i (hu i a) (hv i b)
  have uw : Apart U W := fun i a b => hxz i (hu i a) (hw i b)
  have vw : Apart V W := fun i a b => hyz i (hv i a) (hw i b)
  have fv := mt (swap U V W).mpr fail
  have fw := mt (swap U W V).mpr (mt (tail U V W).mpr fail)
  apply fail
  refine test U V W hu hv hw ⟨tight sq uv fail au,?_,tight sq (apart_symm uv) fv av,?_,
      tight sq (apart_symm uw) fw aw,?_⟩
  · exact tight sq uw (mt (tail _ _ _).mpr fail) (fun i a b => (tail _ _ _).mp (au i a b))
  · exact tight sq vw (mt (tail _ _ _).mpr fv) (fun i a b => (tail _ _ _).mp (av i a b))
  · exact tight sq (apart_symm vw) (mt (tail _ _ _).mpr fw)
      (fun i a b => (tail _ _ _).mp (aw i a b))

#print axioms descend
end FP.Table.Residual
