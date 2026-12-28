import TwoData
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
set_option Elab.async false
namespace FP.Two
def c10_10 : Cert := ⟨[(0x1,10,0,false)],[],[],[(0x1,10,0,true)]⟩
theorem t10_10 : check D 10 10 c10_10 = true := by decide +kernel

def c10_11 : Cert := ⟨[],[],[],[]⟩
theorem t10_11 : check D 10 11 c10_11 = true := by decide +kernel

def c10_12 : Cert := ⟨[],[],[],[]⟩
theorem t10_12 : check D 10 12 c10_12 = true := by decide +kernel

theorem row10 (j : I) (hj : 10 ≤ j) : ∃ c, check D 10 j c = true := by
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
  · exact ⟨_,t10_10⟩
  · exact ⟨_,t10_11⟩
  · exact ⟨_,t10_12⟩

end FP.Two
