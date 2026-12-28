import TwoData
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
set_option Elab.async false
namespace FP.Two
def c3_3 : Cert := ⟨[(0x1,3,0,false)],[(0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,3,47,false)],[(0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,3,0,false)],[(0x1,3,0,true)]⟩
theorem t3_3 : check D 3 3 c3_3 = true := by decide +kernel

def c3_4 : Cert := ⟨[],[],[],[]⟩
theorem t3_4 : check D 3 4 c3_4 = true := by decide +kernel

def c3_5 : Cert := ⟨[],[],[],[]⟩
theorem t3_5 : check D 3 5 c3_5 = true := by decide +kernel

def c3_6 : Cert := ⟨[],[],[],[]⟩
theorem t3_6 : check D 3 6 c3_6 = true := by decide +kernel

def c3_7 : Cert := ⟨[],[],[],[]⟩
theorem t3_7 : check D 3 7 c3_7 = true := by decide +kernel

def c3_8 : Cert := ⟨[],[],[],[]⟩
theorem t3_8 : check D 3 8 c3_8 = true := by decide +kernel

def c3_9 : Cert := ⟨[],[],[],[]⟩
theorem t3_9 : check D 3 9 c3_9 = true := by decide +kernel

def c3_10 : Cert := ⟨[],[],[],[]⟩
theorem t3_10 : check D 3 10 c3_10 = true := by decide +kernel

def c3_11 : Cert := ⟨[],[],[],[]⟩
theorem t3_11 : check D 3 11 c3_11 = true := by decide +kernel

def c3_12 : Cert := ⟨[],[],[],[]⟩
theorem t3_12 : check D 3 12 c3_12 = true := by decide +kernel

theorem row3 (j : I) (hj : 3 ≤ j) : ∃ c, check D 3 j c = true := by
  fin_cases j
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)
  · exact ⟨_,t3_3⟩
  · exact ⟨_,t3_4⟩
  · exact ⟨_,t3_5⟩
  · exact ⟨_,t3_6⟩
  · exact ⟨_,t3_7⟩
  · exact ⟨_,t3_8⟩
  · exact ⟨_,t3_9⟩
  · exact ⟨_,t3_10⟩
  · exact ⟨_,t3_11⟩
  · exact ⟨_,t3_12⟩

end FP.Two
