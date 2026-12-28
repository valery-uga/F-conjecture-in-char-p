import SurfaceApplications
import TwoRealization
import SevenGeometry

/-! For a retained mark at infinity, adapt the local node and section
rules to the numbering of the finite labels in §§4 and 7. -/
namespace FP.Surface
open Finset Numerical Intersection
variable {A V P N : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]
  [Fintype P] [Fintype N] [DecidableEq N] {Y : P → Finset A} {d : ℚ}
  {X : Space}

/-- The side away from the section at infinity is recorded once. -/
def marked (tag : Finset A → Finset V) (star : V) (r : Resolution Y d N) : Height V :=
  both fun S => (∑ T, hit (tag T) S * side r.Δ r.ψ T) - hit {star} S * d

theorem retainedDegree (tag : Finset A → Finset V) (star : V) (r : Resolution Y d N)
    (h : Height V) (hs : Sym h) :
    pair h (marked tag star r) = liftedDegree (h ∘ tag) Y d - d * h {star} := by
  rw [marked,orientations _ _ hs]
  simp only [mul_sub,mul_sum,sum_sub_distrib]
  rw [sum_comm]
  simp only [hit,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq,mem_univ,↓reduceIte]
  rw [mul_comm (h {star})]
  congr 1
  rw [← degree r]
  change (∑ T, (h ∘ tag) T * side r.Δ r.ψ T) = _
  simp only [side,mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  rw [sum_comm]
  simp [hit]

end FP.Surface

namespace FP.Two
open Numerical Finset Surface
open scoped Classical

abbrev CenterIndex := Fin 32 ⊕ (Fin 8 × Bool)
def tag (S : Finset (Fin 32)) := S.image Fin.castSucc
noncomputable def recorded (p : CenterIndex) := univ.filter fun i : Fin 32 =>
  i.castSucc ∈ records p

theorem atStar (p : CenterIndex) : (32 : V) ∉ records p := by
  rcases p with b|⟨i,t⟩
  · change ¬ (32 < 32 ∧ _)
    omega
  · change 32 / 4 ≠ i.val
    omega

theorem encode (p : CenterIndex) : ↑(tag (recorded p)) = records p := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have eq : Fin.last 32 = (32:V) := rfl
    rw [eq]
    simp [tag,atStar,Fin.ext_iff]
    intro x _
    omega
  · simp [tag,recorded,Fin.castSucc_inj]

structure SurfaceFacts (M : Space) where
  system : System M V
  curve : M.Curve
  resolution : ContactFacts →
    ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N) (r : Resolution recorded 2 N),
      system.split curve = marked tag 32 r

variable {M : Space}

noncomputable def geometric (G : SurfaceFacts M) : IntersectionFacts M where
  divisor := fun w => G.system.divisor (integral w)
  curve := G.curve
  flags := integralFlags G.system
  sections := by
    intro c w hs
    obtain ⟨N,_,_,r,e⟩ := G.resolution c
    rw [G.system.linear _ (symm hs),e,retainedDegree _ _ _ _ (symm hs)]
    simp only [Intersection.liftedDegree,Function.comp_apply,integral,encode]
    simp only [Intersection.multiplicity,recorded,mem_filter,mem_univ,true_and]
    simp only [tag,image_singleton,coe_singleton,Int.cast_sub,Int.cast_sum,
      Int.cast_mul,Int.cast_ofNat,Int.cast_ite,Int.cast_one,Int.cast_zero]
end FP.Two

namespace FP.Seven.Geometry
open Numerical Finset

structure SurfaceFacts (M : Space) where
  system : Surface.System M (Option Label)
  curve : Forms → M.Curve
  resolution : ∀ s U Z, Contacts s U Z →
    ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N)
      (r : Surface.Resolution (records U Z) 3 N),
      system.split (curve s) = Surface.marked (side ∘ number) none r

theorem fourParts {A B C D : Marked} (p : Uniform.Partition A B C D) :
    Partition A B C D := by
  rcases p with ⟨a,b,c,d,ab,ac,bc,rfl⟩
  refine ⟨a,b,c,d,ab,ac,?_,bc,?_,?_,?_⟩
  · exact disjoint_left.mpr fun x hx h => (mem_sdiff.mp h).2 (by simp [hx])
  · exact disjoint_left.mpr fun x hx h => (mem_sdiff.mp h).2 (by simp [hx])
  · exact disjoint_left.mpr fun x hx h => (mem_sdiff.mp h).2 (by simp [hx])
  · exact union_sdiff_of_subset (subset_univ _)

def geometric {M : Space} (G : SurfaceFacts M) : IntersectionFacts M where
  divisor := G.system.divisor
  curve := G.curve
  flags := by
    intro w hs f hf
    obtain ⟨A,B,C,D,p,e⟩ := Surface.flags G.system w (fun I => (hs I).symm) f hf
    exact ⟨A,B,C,D,fourParts p,e⟩
  sections := by
    intro s U Z hc w hs
    obtain ⟨N,_,_,r,e⟩ := G.resolution s U Z hc
    have h : Surface.Sym w := fun I => (hs I).symm
    rw [G.system.linear _ h,e,Surface.retainedDegree _ _ _ _ h]
    rfl

end FP.Seven.Geometry
