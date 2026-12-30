import NexoReserveMinimalOneArm
namespace NexoInverseMinimumFilter
open Pruned370 NexoReserveMinimalOneArm
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem smallerPreimage (p q : Prog) (t : Nat)
    (h : trace t q=some p) (pos : 0<q.a) (a : q.a<p.a) (d : q.d≤p.d)
    (v : Nat) : ¬MinimalBad (p.eval v) := by
  rintro ⟨hp,bad,small⟩
  have P : 0<q.eval v := by unfold Prog.eval; omega
  have T := Nat.mul_le_mul_right v d
  have L : q.eval v<p.eval v := by unfold Prog.eval; omega
  have O := trace_sound t q p h v
  apply bad
  rw [←O]
  exact (conv_shift (q.eval v) t).mpr (small _ P L)
theorem r0 (v : Nat) : ¬MinimalBad (2+3*v) :=
  smallerPreimage ⟨2,3⟩ ⟨1,2⟩ 1 (by decide +kernel) (by decide) (by decide) (by decide) v
theorem r1 (v : Nat) : ¬MinimalBad (4+9*v) :=
  smallerPreimage ⟨4,9⟩ ⟨3,8⟩ 3 (by decide +kernel) (by decide) (by decide) (by decide) v
theorem r2 (v : Nat) : ¬MinimalBad (10+81*v) :=
  smallerPreimage ⟨10,81⟩ ⟨7,64⟩ 6 (by decide +kernel) (by decide) (by decide) (by decide) v
theorem r3 (v : Nat) : ¬MinimalBad (433+729*v) :=
  smallerPreimage ⟨433,729⟩ ⟨303,512⟩ 9 (by decide +kernel) (by decide) (by decide) (by decide) v
theorem r4 (v : Nat) : ¬MinimalBad (604+729*v) :=
  smallerPreimage ⟨604,729⟩ ⟨423,512⟩ 9 (by decide +kernel) (by decide) (by decide) (by decide) v
theorem r5 (v : Nat) : ¬MinimalBad (205+2187*v) :=
  smallerPreimage ⟨205,2187⟩ ⟨191,2048⟩ 11 (by decide +kernel) (by decide) (by decide) (by decide) v
theorem r6 (v : Nat) : ¬MinimalBad (991+2187*v) :=
  smallerPreimage ⟨991,2187⟩ ⟨927,2048⟩ 11 (by decide +kernel) (by decide) (by decide) (by decide) v
theorem r7 (v : Nat) : ¬MinimalBad (2170+2187*v) :=
  smallerPreimage ⟨2170,2187⟩ ⟨2031,2048⟩ 11 (by decide +kernel) (by decide) (by decide) (by decide) v
theorem r8 (v : Nat) : ¬MinimalBad (325+2187*v) :=
  smallerPreimage ⟨325,2187⟩ ⟨303,2048⟩ 11 (by decide +kernel) (by decide) (by decide) (by decide) v
theorem r9 (v : Nat) : ¬MinimalBad (1000+2187*v) :=
  smallerPreimage ⟨1000,2187⟩ ⟨935,2048⟩ 11 (by decide +kernel) (by decide) (by decide) (by decide) v
theorem r10 (v : Nat) : ¬MinimalBad (1171+2187*v) :=
  smallerPreimage ⟨1171,2187⟩ ⟨1095,2048⟩ 11 (by decide +kernel) (by decide) (by decide) (by decide) v
theorem r11 (v : Nat) : ¬MinimalBad (919+2187*v) :=
  smallerPreimage ⟨919,2187⟩ ⟨859,2048⟩ 11 (by decide +kernel) (by decide) (by decide) (by decide) v
theorem r12 (v : Nat) : ¬MinimalBad (1090+2187*v) :=
  smallerPreimage ⟨1090,2187⟩ ⟨1019,2048⟩ 11 (by decide +kernel) (by decide) (by decide) (by decide) v

#print axioms smallerPreimage
#print axioms r0
#print axioms r1
#print axioms r2
#print axioms r3
#print axioms r4
#print axioms r5
#print axioms r6
#print axioms r7
#print axioms r8
#print axioms r9
#print axioms r10
#print axioms r11
#print axioms r12
end NexoInverseMinimumFilter
