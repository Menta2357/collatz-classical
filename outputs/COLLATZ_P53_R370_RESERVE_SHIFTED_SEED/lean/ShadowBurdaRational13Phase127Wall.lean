import ShadowBurdaRational13LowNetV2
namespace ShadowBurdaRational13Phase127Wall
open P53Balance (newRank weights522 NewDown)
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
theorem weightOrig : AutoRank.high weights522 18559 65536=1 := by decide +kernel
theorem weightLeaf : AutoRank.high weights522 3268581 42467328=1 := by decide +kernel
theorem origExact (t : Nat) : newRank (18559+65536*t)=2*(18559+65536*t)+1 := by
  have H := AutoRank.upper weights522 18559 65536 t
  rw [weightOrig] at H
  have hi := Nat.mul_le_mul_right (2*(18559+65536*t)+1) H
  rw [Nat.one_mul] at hi
  change newRank (18559+65536*t)≤2*(18559+65536*t)+1 at hi
  exact Nat.le_antisymm hi (ShadowBurdaRational13Low.raw _)
theorem leafExact (l : Nat) : newRank (3268581+42467328*l)=2*(3268581+42467328*l)+1 := by
  have H := AutoRank.upper weights522 3268581 42467328 l
  rw [weightLeaf] at H
  have hi := Nat.mul_le_mul_right (2*(3268581+42467328*l)+1) H
  rw [Nat.one_mul] at hi
  change newRank (3268581+42467328*l)≤2*(3268581+42467328*l)+1 at hi
  exact Nat.le_antisymm hi (ShadowBurdaRational13Low.raw _)
theorem wall (t u w l : Nat) (E : 13*(16723+59049*t)=4+16^8*u)
    (R : 13*w=4+3^8*u) (W : w=19+243*l) :
    ¬NewDown (18559+65536*t) (3268581+42467328*l) ∧
    4*newRank (3268581+42467328*l)<newRank (18559+65536*t) := by
  unfold NewDown
  rw [origExact,leafExact]
  omega
end ShadowBurdaRational13Phase127Wall
