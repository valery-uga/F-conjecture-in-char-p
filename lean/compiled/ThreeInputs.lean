import compiled.ThreeCheck
import ThreeTestCenters

namespace FP.Three.Fast

def row (i : I) : Row := ⟨repMask i,cost (entry i),activeWord.testBit i.val⟩
def fieldMap (t : Triple) : Data :=
  Array.ofFn (fun j : Fin 27 => action t.1 t.2.1 t.2.2 j.val)
def data := Array.ofFn row
def maps := groupList.toArray.map fieldMap

end FP.Three.Fast
