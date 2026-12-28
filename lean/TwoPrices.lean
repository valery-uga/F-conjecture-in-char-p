import TwoDegree
namespace FP.Two
open Centers Seven.Packed
set_option maxHeartbeats 50000000
set_option maxRecDepth 10000

/-- The thirteen seed masks, radii, sizes and numbers of lanes in their
order down the two halves of the table in §4.2. -/
def rows : I → ℕ × ℕ × ℕ × ℕ :=
  ![(286331153,6,8,32),(295252821,10,14,448),(861902239,11,20,448),
    (858993459,12,16,48),(861377949,12,18,1792),(287201763,13,15,1792),
    (288716147,13,16,5376),(287267315,13,17,1792),(328719797,13,19,1792),
    (2053875,14,15,2688),(286706599,14,15,5376),(3536559,14,16,1344),
    (4191919,14,18,672)]

theorem seeds : ∀ i : I,
    (∀ v : V, read ((D i).x v) 0 = (rows i).1.testBit v.val) ∧
    (D i).r = (rows i).2.1 ∧ (D i).n = (rows i).2.2.2 ∧
    allBits (D i).n (D i).x = fill (D i).n (rows i).2.2.1 ∧
    (D i).r ≤ (rows i).2.2.1 ∧ (D i).r + (rows i).2.2.1 ≤ 33 := by decide +kernel

theorem prices : ∀ i j : I, checkDist (D j).n ((D i).r-(D j).r)
    (repeatCol (D j).n (D i).x 0) (D j).x = true := by decide +kernel

theorem first_price (i : I) : h D (col (D i).x 0) = (D i).r := by
  have hi := (valid i).1
  have hs := (seeds i).2.2.2
  have hsz := bits (D i).n (D i).x hi
  rw [hs.1,digit_fill hi (by have := hs.2.2; omega)] at hsz
  let X := col (D i).x 0
  have hsz' : d (fun _ => 1) X ∅ = (rows i).2.2.1 := by
    simpa [X,d,diff] using hsz.symm
  have hc := overall X ∅
  apply le_antisymm
  · have u := (cost D).bound X (some ⟨i,⟨0,hi⟩⟩,false)
    change h D X ≤ (↑(D i).r : ℤ) + d (fun _ => 1) X X at u
    rw [d_refl,add_zero] at u
    exact u
  obtain ⟨⟨_|⟨j,k⟩,b⟩,e⟩ := (cost D).attain X
  · change h D X = 0 + d (fun _ => 1) X (orient b ∅) at e
    change _ ≤ h D X
    cases b <;> simp only [orient,Bool.false_eq_true,if_true,if_false] at e <;> omega
  · change h D X = (↑(D j).r : ℤ) + d (fun _ => 1) X (orient b (col (D j).x k)) at e
    have hh := checked_distance (by have := (radii i).2; omega) (prices i j) k k.isLt b
    rw [repeat_eq _ _ k.isLt] at hh
    change _ ≤ h D X
    rw [e]
    unfold X
    omega

theorem center_height (i : I) (a : ℕ) (ha : a < (D i).n) :
    h D (col (D i).x a) = (D i).r :=
  Family.reduce (valid i) (fun X => h D X = (D i).r) (first_price i)
    (fun X e => (invariant D P (stable_a D P Q valid) X).symm.trans e)
    (fun X e => (invariant D Q (stable_b D P Q valid) X).symm.trans e) a ha
end FP.Two
