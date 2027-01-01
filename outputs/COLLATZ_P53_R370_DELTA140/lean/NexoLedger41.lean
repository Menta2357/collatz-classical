import K2Book
namespace NexoLedger41
open K2Period
theorem transport (s : Row) (z v A B a b h : Nat)
    (base : 2^(exp z + 5434) = A*v+B)
    (clock : h+s.shift=5434)
    (slope : A=2^h*(3*a*3^s.d))
    (offset : B+2^h*s.plus=2^h*((3*b+2)*3^s.d+s.minus)) :
    s.num z = (3*(a*v+b)+2)*3^s.d+s.minus := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2) : 0<2^h)
  unfold Row.num
  rw [Nat.mul_add, ← Nat.pow_add, show h+(exp z+s.shift)=exp z+5434 by omega, base,
    Nat.add_assoc, offset, slope]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc]
end NexoLedger41
