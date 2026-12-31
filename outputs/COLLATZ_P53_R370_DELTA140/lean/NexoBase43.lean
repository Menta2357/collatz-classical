import NexoMatch42
namespace NexoBase43
open K2Period NexoMatch42
set_option exponentiation.threshold 8192
set_option maxHeartbeats 6000000
def v (z : Nat) := 2^64 * quotient z + 14554241653716343095
theorem base (z : Nat) : 2^(exp z + 5434)=C*v z+D := by
  have a : M*2^5434=C*2^64 := by decide +kernel
  have b : r*2^5434=C*14554241653716343095+D := by decide +kernel
  rw [Nat.pow_add, book, Nat.add_mul, b, Nat.mul_right_comm M, a, Nat.mul_assoc C]
  unfold v
  rw [Nat.mul_add C, Nat.add_comm (C * 14554241653716343095 + D), Nat.add_assoc]
theorem matchesAll : K2Paid458.Matches (label v) := matchesBank v base
theorem paid (n : Nat) (hn : n ∈ K2Paid458.positions) (z : Nat) :
    CollatzCharacterBridge.CoberturaInverted.Transfer (label v n z) :=
  K2Paid458.bridge matchesAll n hn z
end NexoBase43
