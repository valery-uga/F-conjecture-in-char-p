import TableSquaresCircuit

namespace FP.Table.Sq
/-- Block of 2^k consecutive bits, starting at a multiple of 2^k. -/
def page (k q x : ℕ) := (x >>> (2^k*q)) &&& full k
end FP.Table.Sq

namespace FP.Table.Sq

/-- Exchange a and b by masking only the sites where their signs differ.
The bits above the table are preserved, so on one bounded page this
agrees exactly with trans. -/
def fastTrans (w : ℕ) (x : ℕ) (p : ℕ × ℕ) : ℕ :=
  let a := lane w p.1
  let b := lane w p.2
  let d := 2^p.2 - 2^p.1
  let y := ((x >>> d) &&& a) ||| ((x <<< d) &&& b)
  x ^^^ ((x ^^^ y) &&& (a ^^^ b))

def fastWire (w : ℕ) (x : ℕ) (ops : List (ℕ × ℕ)) := ops.foldl (fastTrans w) x

end FP.Table.Sq
