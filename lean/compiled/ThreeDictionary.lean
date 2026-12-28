import compiled.ThreeImages

/-!
Soundness of the full mask dictionary. The empty marker cannot be used
as a price. Repeated writes are safe because every write to a given
position has the same value, by invariance of the table price.
-/
namespace FP.Three.Fast

def Correct (v : Data) : Prop :=
  ∀ x : ℕ, value v x ≠ 0 → (value v x : ℤ) = table.h (unpack x) + 1

theorem Correct.empty (n : ℕ) : Correct (Array.replicate n 0) := by
  intro x h
  rw [value,Array.getElem?_replicate] at h
  split at h <;> exact (h rfl).elim

theorem Correct.write {v : Data} (hv : Correct v) {n k : ℕ}
    (e : (k : ℤ) = table.h (unpack n) + 1) :
    Correct (v.setIfInBounds n k) := by
  intro x
  by_cases eq : n = x
  · subst x
    rw [value,Array.getElem?_setIfInBounds_self]
    split
    · exact fun _ => e
    · exact fun h => (h rfl).elim
  · rw [value,Array.getElem?_setIfInBounds_ne eq]
    exact hv x

theorem Correct.fill {gs : Array Grid}
    (h : ∀ t ∈ gs, ∀ i : I, ∃ g : G, unpack (image t (repMask i)) = act g (rep i))
    {v : Data} (hv : Correct v) (i : I) : Correct (addRow gs v (row i)) := by
  unfold addRow
  refine Array.foldl_induction (fun _ => Correct) hv ?_
  intro j acc ha
  obtain ⟨g,e⟩ := h _ (Array.getElem_mem j.isLt) i
  apply Correct.write ha
  change ((cost (entry i) + 1 : ℕ) : ℤ) =
    table.h (unpack (image gs[j.val] (repMask i))) + 1
  rw [e,table.invariant,table.price_rep,Nat.cast_add,Nat.cast_one]
  rfl

theorem Correct.of_images {gs : Array Grid}
    (h : ∀ t ∈ gs, ∀ i : I, ∃ g : G, unpack (image t (repMask i)) = act g (rep i)) :
    Correct (build gs data) := by
  unfold build
  refine Array.foldl_induction (fun _ => Correct) (Correct.empty _) ?_
  intro j acc ha
  have mem : data[j] ∈ data := Array.getElem_mem j.isLt
  obtain ⟨i,e⟩ := Array.mem_ofFn.mp mem
  rw [← e]
  exact Correct.fill h ha i

theorem dictionary_ok : Correct (build grids data) := by
  apply Correct.of_images
  intro t ht i
  obtain ⟨g,rfl⟩ := (grids_iff t).mp ht
  exact ⟨g,image_eq g i⟩

#print axioms dictionary_ok
end FP.Three.Fast

