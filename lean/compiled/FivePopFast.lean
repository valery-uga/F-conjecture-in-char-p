/-!
Simultaneous byte population counts on the forty labels. The first
three merges count the ones in pairs, nibbles and bytes respectively.
A second copy counts the labels of weight two. Each byte has place
value one modulo 255 and the total count is at most 52.
-/
namespace FP.Five.Compiled

@[inline] def merge (x m k : UInt64) : UInt64 :=
  (x &&& m) + ((x >>> k) &&& m)

@[inline] def bytes (x : UInt64) : UInt64 :=
  let a := merge x 0x5555555555 1
  let b := merge a 0x3333333333 2
  merge b 0x0f0f0f0f0f 4

@[inline] def pop (x : UInt64) : UInt64 :=
  (bytes x + bytes (x &&& 0x819008007f)) % 255

end FP.Five.Compiled
