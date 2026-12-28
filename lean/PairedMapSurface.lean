import PairedMap
import Surface

/-! The blow-up charts and the paired instance of the surface formula.
We carry the individual node and self-intersection rules through to
the intersection facts, including chains of contracted components. -/
namespace FP.PairedMap
open FP.Blocks FP.Uniform.Incidence FP.Numerical FP.Intersection Finset Polynomial
noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "q" => Fintype.card F
local notation "V" => Label F

/-- Successive strict transforms in the chart y = f(0) + X u. -/
def strict (f : F[X]) : ℕ → F[X]
  | 0 => f
  | n+1 => divX (strict f n)

omit [Fintype F] [DecidableEq F] in
theorem chart_identity (f : F[X]) (n : ℕ) :
    X * strict f (n+1) + C ((strict f n).eval 0) = strict f n := by
  rw [strict,← coeff_zero_eq_eval_zero,X_mul_divX_add]

omit [Fintype F] [DecidableEq F] in
theorem strict_coeff (f : F[X]) (n i : ℕ) : (strict f n).coeff i = f.coeff (i+n) := by
  induction n generalizing i with
  | zero => simp [strict]
  | succ n ih =>
    rw [strict,coeff_divX,ih,show i+1+n=i+(n+1) by omega]

omit [Fintype F] [DecidableEq F] in
theorem separation_order (f g : F[X]) (n : ℕ) (hn : 0 < n)
    (h : rootMultiplicity 0 (f-g) = n) :
    (∀ j < n, (strict f j).eval 0 = (strict g j).eval 0) ∧
    (strict f n).eval 0 ≠ (strict g n).eval 0 := by
  have nz : f-g ≠ 0 := by
    intro e
    rw [e,rootMultiplicity_zero] at h
    omega
  have ord (m : ℕ) : m ≤ n ↔ ∀ i < m, (strict f i).eval 0 = (strict g i).eval 0 := by
    rw [← h,le_rootMultiplicity_iff nz,map_zero,sub_zero,X_pow_dvd_iff]
    simp only [← coeff_zero_eq_eval_zero,strict_coeff,zero_add,coeff_sub,sub_eq_zero]
  have eq := (ord n).mp le_rfl
  refine ⟨eq,fun he => Nat.not_succ_le_self n ((ord (n+1)).mpr ?_)⟩
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
  · exact eq _ hlt
  · exact he

/-- Conditions to apply the usual node rule. On each simple arm the first
exceptional component separates its marks. The two marks on the remaining
arm stay together for the first d centers and then separate. -/
structure Resolved (A : Option F → Bool → Finset V) (B : Option F → Finset V)
    : Prop extends Classes A B where
  chart : ∀ (z : Option F) (i : Label F) (n : ℕ), X * strict (sectionAt z i) (n+1) +
    C ((strict (sectionAt z i) n).eval 0) = strict (sectionAt z i) n
  separated : ∀ z b, Set.InjOn (fun i => (strict (sectionAt z i) 1).eval 0) (A z b : Set V)
  chain : ∀ z, ∃ i j, i ≠ j ∧ B z = {i,j} ∧
    (∀ n < q/2, (strict (sectionAt z i) n).eval 0 = (strict (sectionAt z j) n).eval 0) ∧
    (strict (sectionAt z i) (q/2)).eval 0 ≠ (strict (sectionAt z j) (q/2)).eval 0
  central : ∀ z, 3 ≤ (univ.image (fun i : V => (sectionAt z i).eval 0)).card

theorem resolved {A : Option F → Bool → Finset V} {B : Option F → Finset V}
    (h : Classes A B) : Resolved A B := by
  have hq : 1 < q := Fintype.one_lt_card
  refine ⟨h,fun _ _ _ => chart_identity _ _,?_,?_,?_⟩
  · intro z b i hi j hj he
    by_contra hne
    exact (separation_order _ _ 1 (by decide) (h.simple z b i j hi hj hne)).2 he
  · intro z
    obtain ⟨i,j,hij,hb,ho⟩ := h.repeated z
    exact ⟨i,j,hij,hb,separation_order _ _ _ (by omega) ho⟩
  · intro z
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (A z true).card from lt_of_lt_of_le
      (by decide : 0 < 2) (h.stable (z,.inl true)).1)
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (A z false).card from lt_of_lt_of_le
      (by decide : 0 < 2) (h.stable (z,.inl false)).1)
    obtain ⟨k,l,_,he,_⟩ := h.repeated z
    have hk : k ∈ B z := by simp [he]
    have ne (r s : V) (ha : r ∈ A z true) (hb : s ∈ A z false) :
        (sectionAt z r).eval 0 ≠ (sectionAt z s).eval 0 := by
      intro e
      exact ((h.partition z r s).mp e).elim (fun u =>
        disjoint_left.mp ((h.different z).2 true) ha u.1)
        (fun v => v.elim (fun u => disjoint_left.mp (h.different z).1 u.2 hb)
          (fun u => disjoint_left.mp (h.different z).1 ha u.1))
    have nk (r : V) (b : Bool) (ha : r ∈ A z b) :
        (sectionAt z r).eval 0 ≠ (sectionAt z k).eval 0 := by
      intro e
      exact ((h.partition z r k).mp e).elim (fun u =>
        disjoint_left.mp ((h.different z).2 b) ha u.1)
        (fun v => v.elim (fun u => disjoint_left.mp ((h.different z).2 true) u.2 hk)
          (fun u => disjoint_left.mp ((h.different z).2 false) u.2 hk))
    exact two_lt_card_iff.mpr ⟨_,_,_,mem_image_of_mem _ (mem_univ i),
      mem_image_of_mem _ (mem_univ j),mem_image_of_mem _ (mem_univ k),
      ne i j hi hj,nk i true hi,nk j false hj⟩

variable {M : Space}

/-- Usual intersection and stabilization laws, with no target degrees.
The split formula records the two sides of the forgetful pullback and
the correction to cotangent classes. -/
structure SurfaceFacts (M : Space) (F : Type) [Field F] [Fintype F] [DecidableEq F] where
  system : Surface.System M (Label F)
  curve : M.Curve
  Δ : Height (Label F)
  ψ : Label F → ℚ
  forget : system.split curve = Surface.both (Surface.side Δ ψ)
  resolve : ∀ A B, Resolved (F := F) A B →
    ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N)
      (r : Surface.Resolution (points A B) ((Fintype.card F/2:ℕ):ℚ) N), r.Δ = Δ ∧ r.ψ = ψ

omit [Field F] in
theorem sym {h : Height V} (hs : ∀ S, h S = h (univ \ S)) : Surface.Sym h := by
  intro S
  rw [hs S,show univ \ S = Sᶜ by ext; simp]

def SurfaceFacts.intersections (s : SurfaceFacts M F) : IntersectionFacts M F where
  divisor := s.system.divisor
  curve := s.curve
  δ := s.Δ
  ψ := s.ψ
  flags := fun h hs => Surface.flags s.system h (sym hs)
  linear := fun h hs => by
    rw [s.system.linear h (sym hs),s.forget,Surface.pullback h (sym hs)]
  nodes := by
    intro A B hc S
    obtain ⟨N,f,d,r,he,_⟩ := s.resolve A B (resolved hc)
    rw [← he,Surface.nodes r]
  cotangent := by
    intro A B hc i
    obtain ⟨N,f,d,r,_,he⟩ := s.resolve A B (resolved hc)
    rw [← he,Surface.psi r]
    rfl

end
end FP.PairedMap
