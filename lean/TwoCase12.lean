import TwoData
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
set_option Elab.async false
namespace FP.Two
def c12_12 : Cert := ⟨[(0x1,12,0,false)],[],[],[(0x1,12,0,true)]⟩
theorem t12_12 : check D 12 12 c12_12 = true := by decide +kernel

theorem row12 (j : I) (hj : 12 ≤ j) : ∃ c, check D 12 j c = true := by
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact ⟨_,t12_12⟩

end FP.Two
