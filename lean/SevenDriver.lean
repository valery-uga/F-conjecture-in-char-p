import SevenTiles
namespace FP.Seven.Packed
set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 4096
/- The top seven labels are assigned one at a time to four cells.
All assignments of the remaining nine labels are checked in parallel.
We only need the ordering a ≥ b ≥ c of the three high masks. -/
def run : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a,b,c => if a < b ∨ b < c then true else test 9 a b c
  | h+1, a,b,c =>
    run h (2*a+1) (2*b) (2*c) && run h (2*a) (2*b+1) (2*c) &&
    run h (2*a) (2*b) (2*c+1) && run h (2*a) (2*b) (2*c)
end FP.Seven.Packed
