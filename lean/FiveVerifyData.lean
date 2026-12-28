import FiveVerifyRead
import FiveVerifyImage
namespace FP.Five.Verify
open FP.Five.Order Test
def inputs : ℕ × ℕ × ℕ := fiveRouting
def control : ℕ := inputs.1
def path : ℕ := inputs.2.1
def template : ℕ := inputs.2.2
def selected := gather 65536 16 control path
def witnesses := oriented 65536 selected (path >>> 47)

theorem price_bound (i : ℕ) (hi : i < 65536) :
    h (set (digit witnesses i)) ≤ (offset selected i : ℤ) :=
  orient_price (gather_ok _ _ _ _) hi _
end FP.Five.Verify
