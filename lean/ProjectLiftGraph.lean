import ProjectLiftSigns

/-! Geometric data used after extending the framed map to the
normalization. All components are allowed, including contracted ones. -/
namespace FP.ProjectLift
open FP.SpecialMap FP.Projected FP.Pencil Polynomial Finset
noncomputable section

structure Graph (m k e H : ℤ) where
  G : Type
  Y : Type
  [fg : Fintype G]
  [fy : Fintype Y]
  g : G
  y : Y
  n : G → ℤ
  deg : G → ℤ
  pos : ∀ j, 0 < n j
  nef : ∀ j, 0 ≤ deg j
  mult : n g = e
  mapping : deg g = k
  flat : ∑ j, n j * deg j = H
  φ : G → Option Y
  main : φ g = some y
  onto : ∀ i, ∃ j, φ j = some i ∧ 0 < deg j
  r : Y → ℤ
  d : Y → ℤ
  KC : Y → ℤ
  inter : Y → Y → ℤ
  eff : ∀ i, 1 ≤ r i
  special : d y = k
  canonical : KC y = (m-6)*d y
  adjunction : inter y y + KC y = -2
  degree : ℤ
  arithmetic : ℤ
  genus : ℤ
  δ : ℤ
  flatDegree : degree = ∑ i, r i * d i
  flatGenus : 2*arithmetic-2 = ∑ i, r i * ((∑ j, r j * inter i j) + KC i)
  normal : arithmetic = genus + δ
  nonneg : 0 ≤ genus
  defects : 0 ≤ δ

attribute [instance] Graph.fg Graph.fy

theorem Graph.rational {m k e H : ℤ} (g : Graph m k e H)
    (hm : 8 ≤ m) (hk : 0 < k) (hH : H ≤ e*k) :
    g.degree = k ∧ g.genus = 0 ∧ g.δ = 0 := by
  obtain ⟨_,_,hd,_,hg,hδ⟩ := image_of_graph m k e H hm hk g.n g.deg g.g g.pos g.nef
    g.mult g.mapping g.flat hH g.φ g.y g.main g.onto g.r g.d g.KC g.inter g.eff
    g.special g.canonical g.adjunction g.degree g.arithmetic g.genus g.δ g.flatDegree
    g.flatGenus g.normal g.nonneg g.defects
  exact ⟨hd,hg,hδ⟩

structure Param {I : Type} (K L : Type) [Field K] [Field L]
    (c : K →+* L) (v : I → L) (k : ℕ) where
  z : I → K[X]
  deg : ∀ i, (z i).natDegree = k
  free : ∀ x : K, ∃ i, (z i).eval x ≠ 0
  frac : K[X] →+* L
  inj : Function.Injective frac
  extend : ∀ x, frac (C x) = c x
  α : L
  nz : α ≠ 0
  rep : ∀ i, v i = α * frac (z i)

def Jacobian {I K : Type} [Fintype I] [Field K] (s t : I → K) :=
  ∀ (Q : Quad K) (z : I → K), (∀ i, value Q (s i) (t i) = z i ^ 2) →
  (∃ i, z i ≠ 0) → ∀ w : I → K, (∀ U : Quad K, ∑ i, w i * value U (s i) (t i) = 0) →
  (∀ i, w i * (2 * z i) = 0) → ∀ i, w i = 0

/-- Pulling back the hyperplane and quartic divisors to the normalization.
The order identity is the local Cartier quotient rule in a trivialization of O(1). -/
structure Sections {I P K : Type} [Fintype P] [Field K] (s t : I → K) (order : P → I → I → ℤ) where
  Q : P → Quad K
  z : P → I → K
  eq : ∀ x i, value (Q x) (s i) (t i) = z x i ^ 2
  nz : ∀ x, ∃ i, z x i ≠ 0
  Δ : P → ℤ
  Z : P → I → ℤ
  H : ℤ
  support : ∀ x i, z x i ≠ 0 → Z x i = 0
  deg : ∑ x, Δ x = 4*H
  order_eq : ∀ x i j, i ≠ j → Δ x - 2*Z x i - 2*Z x j = order x i j

/-- An effective specialization before choosing a generic component,
over an extension of the valuation ring. -/
structure Cycle where
  J : Type
  T : Type
  [fj : Fintype J]
  [ft : Fintype T]
  n : J → ℤ
  m : J → T → ℤ
  generic : ∀ j, 0 < n j
  special : ∀ j t, 0 ≤ m j t
  A : T → ℤ
  ample : ∀ j, 0 < ∑ t, m j t*A t
  target : T

attribute [instance] Cycle.fj Cycle.ft
open scoped Classical in
def Cycle.supported (c : Cycle) (e : ℤ) := ∀ t, ∑ j, c.n j*c.m j t =
    if t = c.target then e else 0

theorem Cycle.component (c : Cycle) {e : ℤ} (he : 0 < e) (h : c.supported e) :
    ∃ j, 0 < c.m j c.target ∧ ∀ t, t ≠ c.target → c.m j t = 0 := by
  classical
  have ht := h c.target
  simp at ht
  obtain ⟨j⟩ : Nonempty c.J := by
    by_contra! hh
    simp at ht
    omega
  exact ⟨j,isolate c.A c.n c.m c.generic c.special c.ample c.target
    (fun t ht => by simpa [ht] using h t) j⟩
end
end FP.ProjectLift
