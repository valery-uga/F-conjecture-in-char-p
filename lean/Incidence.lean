import Uniform

namespace FP.Uniform.Incidence

/-! Kernel computations on the two standard signed blocks. The bit at
  2i+b is the label (i,b), with the direction at infinity listed last. -/

abbrev Row := ℕ × ℕ

def orientations (x y : Row) : List ℕ :=
  [x.1 &&& y.1, x.1 &&& y.2, x.2 &&& y.1, x.2 &&& y.2]

def pairs : List Row → List ℕ
  | [] => []
  | x :: xs => xs.flatMap (orientations x) ++ pairs xs

def large (m : ℕ) (x : Row) := (m ^^^ x.1, m ^^^ x.2)
def cross (t z : ℕ) := (t &&& z) != 0 && (t &&& z) != t
def both (t z w : ℕ) := cross t z && cross t w
def missed (z w c : ℕ) (t : ℕ) := both t z w && t &&& c == 0
def pop (n x : ℕ) := ((List.range n).filter fun i => x.testBit i).length
def common (z w m : ℕ) (E K : List ℕ) :=
  let R := z &&& w
  let S := m ^^^ (z ||| w)
  let P := z ^^^ R
  let Q := w ^^^ R
  let L := E.filter (missed z w R)
  let H := K.filter (missed z w S)
  let t := m ^^^ w
  let T := m ^^^ (z ||| t)
  E.all (fun e => !(both e z t) || (e &&& z &&& t != 0 && e &&& T != 0)) &&
  E.all (fun e => !(missed z w S e)) &&
  K.all (fun e => !(missed z w R e)) &&
  H.all (fun k => L.all fun e => k &&& e &&& P != 0 && k &&& e &&& Q != 0)

def check3 (z w : ℕ) (E : List ℕ) :=
  let R := z &&& w
  let L := E.filter (missed z w R)
  L.all fun e => L.all fun t =>
    (e == t) || (7 ≤ pop 52 ((e ||| t) &&& (z ^^^ R)) &&
                 7 ≤ pop 52 ((e ||| t) &&& (w ^^^ R)))


def rows17 : List Row := [(45522507368, 23196969364), (44651076002, 24068400721), (41165350538, 27554126149), (44402317865, 24317158678), (40170317990, 28549157977), (40422187673, 28297285990), (41429666405, 27289798042), (45459581333, 23259846250), (44399371862, 24319908265), (40158533978, 28560156325), (40375051625, 28341279382), (41241122213, 27465771610), (44705404565, 23963740522), (41382664790, 27135485353), (45271574873, 22642595494), (43647346022, 21850905241), (37150430618, 18684144229), (11453246122, 5726623061)]
def z17 : ℕ := 45522507368
def w17 : ℕ := 11453246122
def m17 : ℕ := 68719476735
def E17 := pairs rows17
def K17 := pairs (rows17.map (large m17))
set_option maxHeartbeats 5000000 in
theorem common17 : common z17 w17 m17 E17 K17 = true := by decide +kernel
def rows25 : List Row := [(2913058789353128, 1590540838017364), (2646135413250722, 1857464214119761), (2702142794524298, 1801456832846149), (2926172319618602, 1577427307751701), (2698589534312618, 1805010093057109), (2715146885177945, 1788452742189478), (2979287119071590, 1524312508286617), (2909950294239641, 1593649333081702), (2632602994911845, 1870996632262042), (2649111558007190, 1854488068576873), (2715340241462693, 1788259382762074), (2978962106325653, 1524637508461930), (2909747609495126, 1593851967543721), (2632889622173018, 1870709803870885), (2649159629166953, 1854439192897174), (2913337077044645, 1590259329100378), (2646149054486165, 1857437687982442), (2702198431111766, 1801349656651177), (2926395937614170, 1576997531326117), (2698384496764265, 1804390496885398), (3000113481291353, 1500187611195814), (2993255744165222, 1497149743671961), (2966922159806873, 1483900909430374), (2861587822373477, 1430905572464026), (2439153108493718, 1220021588744809), (750599937895082, 375299968947541)]
def z25 : ℕ := 2913058789353128
def w25 : ℕ := 750599937895082
def m25 : ℕ := 4503599627370495
def E25 := pairs rows25
def K25 := pairs (rows25.map (large m25))
set_option maxHeartbeats 5000000 in
theorem common25 : common z25 w25 m25 E25 K25 = true := by decide +kernel
set_option maxHeartbeats 5000000 in
theorem c3 : check3 z25 w25 E25 = true := by decide +kernel
def bad17 := E17.filter (missed z17 w17 (z17 &&& w17))
def S17 := m17 ^^^ (z17 ||| w17)
def P17 := z17 ^^^ (z17 &&& w17)
def Q17 := w17 ^^^ (z17 &&& w17)

def check4 (p : ℕ) (L : List ℕ) :=
  bad17.all (fun e => pop 36 (e &&& p) == 3 &&
    bad17.all (fun f => e == f || ((e &&& p) != (f &&& p) &&
      bad17.all (fun g => e == g || f == g ||
        5 ≤ pop 36 ((e ||| f ||| g) &&& p))))) &&
  L.all (fun e => !(missed z17 w17 S17 e) &&
    (!(missed z17 w17 (z17 &&& w17) e) || pop 36 (e &&& p) == 5))

def doubles : List ℕ :=
  bad17.flatMap fun e => bad17.filterMap fun f =>
    let j := (e ||| f) &&& P17
    if e < f && pop 36 j == 4 then some j else none

def columnA (j : ℕ) (X : List ℕ) :=
  (X.filter fun t => t &&& (S17 ||| j) == t).length

def columnB (j : ℕ) (X : List ℕ) :=
  (X.filter fun t => cross t w17 && t &&& (w17 ||| (P17 ^^^ j)) == t).length

def check5 (j : ℕ) (X Y : List ℕ) :=
  columnA j X == 1 && columnA j Y == 0 &&
  ((columnB j X == 1 && columnB j Y == 1) || (columnB j X == 2 && columnB j Y == 0))

def nonempty (x : ℕ) : ℕ := if x = 0 then 0 else 1
def dropBit (x : ℕ) := x &&& (x - 1)
def pop4 (x : ℕ) :=
  nonempty x + nonempty (dropBit x) + nonempty (dropBit (dropBit x)) +
    nonempty (dropBit (dropBit (dropBit x)))

def histogram (sub : List ℕ) (j : ℕ) :=
  (sub.map fun t => 1 <<< (6 * pop4 (t &&& j))).sum

def good (sub : List ℕ) (j : ℕ) :=
  histogram sub j == 2 + 10*64 + 12*64^2 + 10*64^3

def chooseBits : ℕ → List ℕ → List ℕ
  | 0,_ => [0]
  | _+1,[] => []
  | k+1,x::xs => ((chooseBits k xs).map (· ||| x)) ++ chooseBits (k+1) xs

def bits (x : ℕ) := ((List.range 36).filter (fun i => x.testBit i)).map (fun i => 1 <<< i)

def firstPieces := (chooseBits 4 (bits z17)).filter (good (E17.filter fun t => t &&& z17 == t))


#print axioms common17
#print axioms common25
#print axioms c3
end FP.Uniform.Incidence
