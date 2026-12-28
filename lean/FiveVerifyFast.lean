import FiveVerifyBatch
namespace FP.Five.Verify.Batch
open FP.Five.Order

def fast (p : Packet) (u m n : ℕ) (k : Fin m) :=
  let x := slab seed u m
  certified (routed p) (result p) (48*n) (k.val*(96*n))
    (digit x k.val % 2^40) (offset x k.val) p.2.2

instance (p : Packet) (u m n : ℕ) (k : Fin m) : Decidable (fast p u m n k) := by
  unfold fast; infer_instance

theorem fast_ok {p : Packet} {u m n : ℕ}
    (len : u + m ≤ 480070) (h : ∀ k : Fin m, fast p u m n k) :
    ∀ k : Fin m, row p u n k.val := by
  intro k
  let i : I := ⟨k.val + u, by have := k.isLt; omega⟩
  have e : Fin.ofNat 480070 (k.val+u) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have v := h k
  dsimp only [fast,offset] at v
  have t : digit (slab seed u m) k.val = rep i + (radius i).toNat * 2^40 :=
    (slab_at seed u m k.isLt).trans (seed_at i)
  have b : rep i < 2^40 := Nat.mod_lt _ (by decide)
  rw [t,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt b,Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt b,zero_add] at v
  dsimp only [row]
  rw [e]
  exact v

theorem check {p : Packet} {u v m n : ℕ}
    (len : u+m ≤ 480070) (size : m*(96*n) ≤ 131072)
    (t : ∀ q e, template p.2.2 v n q e) (h : ∀ k : Fin m, fast p u m n k) :
    Rectangle u v m n :=
  rectangle (p:=p) ⟨size,t,fast_ok len h⟩

end FP.Five.Verify.Batch
