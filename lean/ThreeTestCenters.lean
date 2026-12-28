import ThreeTestGates

/-!
A single kernel-checked word identifies all the nonempty center rows.
Row 0 is the empty set. The complementary orientation supplies every
insertion price using the same 27 networks as for the deletion prices.
-/
namespace FP.Three
open Descent
open scoped symmDiff
open Net

def activeWord : ℕ := candidateActive

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem active_checked : activeWord = activeBits := by decide +kernel

theorem active_count : popWord activeWord = 32768 := by decide +kernel

namespace Net

theorem val_lt (x : V) : x.val < 27 ↔ x ≠ 27 := by
  rw [Ne,Fin.ext_iff]
  change x.val < 27 ↔ ¬ x.val = 27
  omega

theorem orient_action (b : Bool) (g : G) (X : S) :
    positive b (act g X) ↔ positive b X := by
  have er (x : V) : (act g X).erase (perm g x) = act g (X.erase x) :=
    (Finset.map_erase _ _ _).symm
  have lt (x : V) : (perm g x).val < 27 ↔ x.val < 27 := by
    rw [val_lt,val_lt]
    exact not_congr ((perm g).injective.eq_iff' (perm_star g))
  constructor
  · intro h x hx
    have v := h (perm g x) ((lt x).mpr hx)
    rwa [er,oriented_inv,oriented_inv] at v
  · intro h x hx
    obtain ⟨y,rfl⟩ := (perm g).surjective x
    rw [er,oriented_inv,oriented_inv]
    exact h y ((lt y).mp hx)

private theorem routed {i j : ℕ} {f : ℕ → ℕ} (x : ℕ)
    (e : ∀ a : Wires, bitsAt i (a.map f) = bitsAt j a) :
    (f x).testBit i = x.testBit j := by
  have h := congrArg (fun t : ℕ => t.testBit 0) (e [x])
  rw [read_bit, read_bit] at h
  exact h

theorem reverse_pass (r : I) : (route (steps reverseHints) (passed true 27)).testBit r.val ↔
    positive true (other (rep r)) := by
  obtain ⟨j,e,g,h⟩ := orbit_output complement_checked r
  have same := routed (passed true 27) e
  rw [clear_other] at h
  rw [same,all_passed,← h,orient_action]

theorem double_other (r : I) : other (other (rep r)) = rep r := by
  ext x
  by_cases e : x = 27
  · subst x; simp [other,exterior_free]
  · simp [other,e]

theorem insert_other (r : I) (x : V) (hx : x.val < 27) :
    other ((other (rep r)).erase x) = insert x (rep r) := by
  ext y
  by_cases e : y = 27
  · subst y
    simp [other,exterior_free, Ne.symm ((val_lt x).mp hx)]
  · simp [other, e, Finset.mem_erase]

theorem toggle_star (r : I) : table.h (toggle (rep r) 27) = table.h (other (rep r)) := by
  have h : toggle (rep r) 27 = insert 27 (rep r) := by
    ext i
    by_cases e : i = 27
    · subst i; simp [toggle,Finset.mem_symmDiff,exterior_free]
    · simp [toggle,Finset.mem_symmDiff,e]
  rw [h,other,table.symmetry]

theorem edge_orient (r : I) :
    (∀ x, 550 < table.h (toggle (rep r) x) + w x - price r) ↔
      (positive false (rep r) ∧ positive true (other (rep r))) ∧
        price r < table.h (other (rep r)) + 86476120 := by
  have ins (x : V) (h : x ∉ rep r) : toggle (rep r) x = insert x (rep r) := by
    ext y
    by_cases e : y=x
    · subst y; simp [toggle,Finset.mem_symmDiff,h]
    · simp [toggle,Finset.mem_symmDiff,e]
  have del (x : V) (h : x ∈ rep r) : toggle (rep r) x = (rep r).erase x := by
    ext y
    by_cases e : y=x
    · subst y; simp [toggle,Finset.mem_symmDiff,h]
    · simp [toggle,Finset.mem_symmDiff,e]
  have val := table.price_rep r
  constructor
  · intro h
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro x hx
      change table.h (rep r) < table.h ((rep r).erase x) + 373572660
      by_cases k : x ∈ rep r
      · have a := h x
        rw [del x k,w,if_neg ((val_lt x).mp hx)] at a
        omega
      · rw [Finset.erase_eq_of_notMem k]
        omega
    · intro x hx
      change table.h (other (other (rep r))) <
        table.h (other ((other (rep r)).erase x)) + 373572660
      rw [double_other, insert_other _ _ hx]
      by_cases k : x ∈ rep r
      · rw [Finset.insert_eq_of_mem k]
        omega
      · have a := h x
        rw [ins x k,w,if_neg ((val_lt x).mp hx)] at a
        omega
    · have a := h 27
      rw [toggle_star,w,if_pos rfl] at a
      omega
  · rintro ⟨⟨a,b⟩,c⟩ x
    by_cases star : x=27
    · subst x
      rw [toggle_star,w,if_pos rfl]
      omega
    rw [w,if_neg star]
    have hx := (val_lt x).mpr star
    by_cases k : x ∈ rep r
    · have u := a x hx
      change table.h (rep r) < table.h ((rep r).erase x) + 373572660 at u
      rw [del x k]
      omega
    · have u := b x hx
      change table.h (other (other (rep r))) <
        table.h (other ((other (rep r)).erase x)) + 373572660 at u
      rw [double_other,insert_other _ _ hx] at u
      rw [ins x k]
      omega

theorem not_empty (r : I) : (valid ^^^ 1).testBit r.val ↔ repMask r ≠ 0 := by
  have v : valid.testBit r.val := by
    rw [valid,Nat.testBit_two_pow_sub_one,decide_eq_true r.isLt]
  have zero : repMask r = 0 ↔ r.val = 0 := by
    constructor
    · intro e
      exact congrArg Fin.val (masks_injective (e.trans empty_entry.1.symm))
    · intro e
      exact (congrArg repMask (show r = 0 from Fin.ext e)).trans empty_entry.1
  rw [Nat.testBit_xor,v,show 1 = 2^1-1 by decide,Nat.testBit_two_pow_sub_one]
  rw [Ne,zero]
  by_cases e : r.val = 0
  · simp [e]
  · simp [e]

end Net

theorem active_iff (i : I) : Active table i ↔ activeWord.testBit i.val := by
  rw [active_checked,activeBits,Nat.testBit_and,Nat.testBit_and,Nat.testBit_and,
    Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,not_empty,all_passed,reverse_pass,
    marginGate_eq _ _ _ (by decide),price_eq,cost_reverse,Active,edge_orient]
  exact ⟨fun h => ⟨⟨⟨h.1,h.2.1.1⟩,h.2.1.2⟩,h.2.2⟩,
    fun h => ⟨h.1.1.1,⟨h.1.1.2,h.1.2⟩,h.2⟩⟩

def activeRows := Finset.univ.filter fun i : I => activeWord.testBit i.val

theorem mem_activeRows (i : I) : i ∈ activeRows ↔ Active table i := by
  simp [activeRows, active_iff]

theorem active_card : activeRows.card = 32768 := by
  rw [activeRows, Finset.card_filter,← active_count,popWord_eq,
    ← Fin.sum_univ_eq_sum_range (bit activeWord)]
  rfl

end FP.Three
