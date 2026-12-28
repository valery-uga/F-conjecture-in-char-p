import TwoGeometry

namespace FP.Two
open Centers Numerical
open scoped Classical
set_option maxHeartbeats 30000000

/-- Each pair of the 32 finite sections meets with total multiplicity two.
The second summand counts the successive contacts at infinity. -/
theorem pair_count : ∀ i j : Fin 32, i ≠ j →
    (∑ b : Fin 32, if Obstruction.onBlock b i ∧ Obstruction.onBlock b j then 1 else 0) +
    (if i.val/4 = j.val/4 then 2 else 0) = (2 : ℕ) := by decide +kernel

def records : Fin 32 ⊕ (Fin 8 × Bool) → Set V
  | .inl b => block b
  | .inr (a,_) => group a

theorem ten : ∀ i : Fin 32,
    (∑ b : Fin 32, if Obstruction.onBlock b i then 1 else 0) +
    2*(∑ a : Fin 8, if i.val/4 = a.val then 1 else 0) = (10 : ℕ) := by decide +kernel

theorem contact_count (i : Fin 32) :
    (∑ r, if i.castSucc ∈ records r then 1 else 0) = (10 : ℤ) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  have hy (b : Fin 32) : i.castSucc ∈ block b ↔ Obstruction.onBlock b i := by
    change (i.val < 32 ∧ Obstruction.onBlock b (Fin.ofNat 32 i.val)) ↔ _
    rw [and_iff_right i.isLt,show Fin.ofNat 32 i.val = i by
      apply Fin.ext; exact Nat.mod_eq_of_lt i.isLt]
  have hx (a : Fin 8) : i.castSucc ∈ group a ↔ i.val/4 = a.val := Iff.rfl
  have h := congrArg (Nat.cast : ℕ → ℤ) (ten i)
  simp only [records,hy,hx,Fintype.sum_bool,Finset.sum_add_distrib]
  push_cast at h
  linear_combination h


/-- Contact data for the marked quadratics on the two standard charts.
The equations over extension fields exclude additional collisions. -/
structure ContactFacts : Prop where
  chart : ∀ (E : Type) [Field E] (ι : K →+* E) (i j : Fin 32),
    a i ≠ a j →
      (infinitySection ι i 0 ≠ infinitySection ι j 0 ∧
        ∃ r s : K, ι r ≠ ι s ∧ ι ((a i)^2-(a j)^2) ≠ 0 ∧
          ∀ t : E, finiteSection ι i t - finiteSection ι j t =
            ι ((a i)^2-(a j)^2)*(t-ι r)*(t-ι s))
  fixed : ∀ (E : Type) [Field E] (ι : K →+* E) (i j : Fin 32),
    i ≠ j → a i = a j → ι (c i-c j) ≠ 0 ∧
      (∀ t, finiteSection ι i t - finiteSection ι j t = ι (c i-c j)) ∧
      (∀ v, infinitySection ι i v - infinitySection ι j v = ι (c i-c j)*v^2)
  finite : ∀ b i : Fin 32, i.castSucc ∈ block b ↔ value i (a b) = c b
  infinite : ∀ j i : Fin 32, i.castSucc ∈ group (Fin.ofNat 8 (j.val/4)) ↔ a j = a i
  stable_b : ∀ b, weight (fun _ => 1) (block b) = 8
  stable_g : ∀ j, weight (fun _ => 1) (group j) = 4

theorem actual : ContactFacts := by
  refine ⟨fun _ _ ι _ _ h => ⟨different_slope ι h,roots ι h⟩,
    fun _ _ ι _ _ h e => same_slope ι h e,?_,recorded_group,block_size,group_size⟩
  intro b i
  simpa only [value,L,finiteSection,RingHom.id_apply] using recorded_block (RingHom.id K) b i

/-- The F-curve rule and the boundary and cotangent rules for this
marked family, for every symmetric integral height. -/
structure IntersectionFacts (X : Space) where
  divisor : (Set V → ℤ) → X.Divisor
  curve : X.Curve
  flags : ∀ w : Set V → ℤ, (∀ S, w Sᶜ = w S) → ∀ f, X.IsF f →
    ∃ A B C E : Set V, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ E = (A ∪ B ∪ C)ᶜ ∧
      X.degree (divisor w) f = ((w (A ∪ B) + w (A ∪ C) + w (B ∪ C) -
        (w A + w B + w C + w E) : ℤ) : ℚ)
  sections : ContactFacts → ∀ w : Set V → ℤ, (∀ S, w Sᶜ = w S) →
    X.degree (divisor w) curve = (((∑ r, w (records r)) -
      (∑ i : Fin 32, w {i.castSucc} * ((∑ r, if i.castSucc ∈ records r then 1 else 0) - 2)) -
        2*w {32} : ℤ) : ℚ)

theorem witness {X : Space} (G : IntersectionFacts X) :
    X.FNef (G.divisor (h D)) ∧ X.degree (G.divisor (h D)) G.curve = -2 := by
  have sym : ∀ S, h D Sᶜ = h D S := (cost D).symm
  constructor
  · exact Small.on_centers (X:=X) (c:=cost D)
      ⟨G.divisor (h D), G.curve, G.flags (h D) sym⟩ sides
  · rw [G.sections actual _ sym]
    have singleton (i : Fin 32) : h D {i.castSucc} = 1 := single_height _
    simp only [contact_count,singleton,single_height]
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    norm_num [records,block_height,group_height,Finset.sum_const]

theorem two {X : Space} (G : IntersectionFacts X) : X.AtDegree (-2) :=
  ⟨_,_,witness G⟩

end FP.Two
