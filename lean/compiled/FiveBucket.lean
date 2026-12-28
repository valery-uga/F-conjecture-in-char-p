import compiled.FiveSweepTables

/-! Every pair consisting of a centre and a signed action reaches its
designated bucket. Repeated entries can coexist in the same bucket. -/
namespace FP.Five.Sweep

private def Extends (a b : Buckets) : Prop :=
  b.size = a.size ∧ ∀ p z, z ∈ a.getD p #[] → z ∈ b.getD p #[]

private theorem fold_extends {α : Type} (f : Buckets → α → Buckets)
    (hf : ∀ a v, Extends a (f a v)) (a : Buckets) (xs : List α) :
    Extends a (xs.foldl f a) := by
  induction xs generalizing a with
  | nil => exact ⟨rfl,fun _ _ h => h⟩
  | cons v vs ih =>
    have h₁ := hf a v
    have h₂ := ih (f a v)
    exact ⟨h₂.1.trans h₁.1,fun p z h => h₂.2 p z (h₁.2 p z h)⟩

private theorem fold_mem {α : Type} (f : Buckets → α → Buckets)
    (hf : ∀ a v, Extends a (f a v)) (a : Buckets) (ha : a.size = 14*4096)
    (xs : List α) (v : α) (hv : v ∈ xs) (p z : ℕ)
    (h : ∀ t : Buckets, t.size = 14*4096 → z ∈ (f t v).getD p #[]) :
    z ∈ (xs.foldl f a).getD p #[] := by
  obtain ⟨ys,ws,rfl⟩ := List.mem_iff_append.mp hv
  rw [List.foldl_append,List.foldl_cons]
  have ht := (fold_extends f hf a ys).1.trans ha
  exact (fold_extends f hf _ ws).2 p z (h _ ht)

private theorem cell_extends (a : Buckets) (k x : ℕ) : Extends a (addCell a k x) := by
  refine ⟨Array.size_modify,?_⟩
  intro p z hz
  by_cases hp : p < a.size
  · have hm : z ∈ a[p] := by simpa [Array.getD,hp] using hz
    by_cases he : pos (group k) x = p <;>
      simp [addCell,Array.getD,hp,Array.getElem_modify,he,hm]
  · simp [Array.getD,hp] at hz

private theorem row_extends (a : Buckets) (k : ℕ) : Extends a (addRow a k) :=
  fold_extends (fun t g => addCell t k (image (base k) g)) (fun t _ => cell_extends t k _) a indices

private theorem cell_mem (k : I) (r : G) (a : Buckets) (ha : a.size = 14*4096) :
    packCell k.val (word k r) ∈
      (addCell a k.val (image (base k.val) r)).getD (pos (band k).val (word k r)) #[] := by
  have hp : pos (band k).val (word k r) < a.size := by
    have h₁ := (band k).isLt
    have h₂ := key_lt (word k r)
    unfold pos
    omega
  simp [addCell,group_eq,image_eq,Array.getD,hp,Array.getElem_modify]

private theorem row_mem (k : I) (r : G) (a : Buckets) (ha : a.size = 14*4096) :
    packCell k.val (word k r) ∈ (addRow a k.val).getD (pos (band k).val (word k r)) #[] :=
  fold_mem (fun t g => addCell t k.val (image (base k.val) g))
    (fun t _ => cell_extends t k.val _) a ha indices r (List.mem_finRange r)
    _ _ (cell_mem k r)

theorem mem (k : I) (r : G) :
    packCell k.val (word k r) ∈ buckets.getD (pos (band k).val (word k r)) #[] :=
  fold_mem addRow row_extends (Array.replicate (14*4096) #[]) Array.size_replicate
    labels k.val (List.mem_range.mpr k.isLt) _ _ (row_mem k r)

end FP.Five.Sweep
