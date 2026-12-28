import Incidence17

namespace FP.Uniform.Incidence

def boundA := S17 ||| P17
def boundB := w17 ||| P17
def keep (b : ℕ) (X : List ℕ) := X.filter fun t => t &&& b == t

theorem prune (b m : ℕ) (h : m &&& b = m) (t : ℕ) (ht : t &&& m = t) :
    t &&& b = t := by
  calc
    _ = (t &&& m) &&& b := congrArg (· &&& b) ht.symm
    _ = t := by rw [Nat.and_assoc,h,ht]

def goodA (j : ℕ) := (S17 ||| j) &&& boundA == (S17 ||| j)
def goodB (j : ℕ) := (w17 ||| (P17 ^^^ j)) &&& boundB == (w17 ||| (P17 ^^^ j))

theorem restrictA (j : ℕ) (X : List ℕ) (h : goodA j) :
    columnA j (keep boundA X) = columnA j X := by
  unfold columnA keep
  rw [List.filter_filter]
  congr 2
  funext t
  by_cases hv : t &&& (S17 ||| j) = t
  · simp [hv,prune _ _ (eq_of_beq h) _ hv]
  · simp [hv]

theorem restrictB (j : ℕ) (X : List ℕ) (h : goodB j) :
    columnB j (keep boundB X) = columnB j X := by
  unfold columnB keep
  rw [List.filter_filter]
  congr 2
  funext t
  by_cases hv : t &&& (w17 ||| (P17 ^^^ j)) = t
  · simp [hv,prune _ _ (eq_of_beq h) _ hv]
  · simp [hv]

def fast5 (j : ℕ) :=
  goodA j && goodB j &&
  columnA j (keep boundA E17) == 1 && columnA j (keep boundA L17) == 0 &&
  ((columnB j (keep boundB E17) == 1 && columnB j (keep boundB L17) == 1) ||
   (columnB j (keep boundB E17) == 2 && columnB j (keep boundB L17) == 0))

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
theorem computed : db.all fast5 := by decide +kernel

theorem c5 : doubles.all (fun j => check5 j E17 L17) := by
  rw [List.all_eq_true]
  intro j hj
  have he := (List.all_eq_true.mp doubles_covered) _ hj
  have hb := List.all_eq_true.mp computed j (by simpa using he)
  have ha : goodA j = true ∧ goodB j = true := by
    simp only [fast5,Bool.and_eq_true] at hb
    exact hb.1.1.1
  unfold fast5 at hb
  simp only [restrictA _ _ ha.1,restrictB _ _ ha.2,ha.1,ha.2,Bool.true_and] at hb
  exact hb

#print axioms c5
end FP.Uniform.Incidence
