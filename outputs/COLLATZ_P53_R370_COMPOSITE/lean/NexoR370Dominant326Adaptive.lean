import NexoR370Dominant47
import NexoTernaryHeightX
namespace NexoR370Dominant326Adaptive
open Pruned370 NexoReserveMinimalOneArm NexoTernaryHeightX
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem pairRun (z h t : Nat) (H : z+1=2^h*t) :
    orbit (3*z+2) h=3*orbit z h+2 := by
  have E : 3*z+2+1=2^h*(3*t) := by
    have H' : 2^h*(3*t)=3*(2^h*t) := by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    rw [H',←H]; omega
  have X := oddRun h z t H
  have Y := oddRun h (3*z+2) (3*t) E
  have M : 3^h*(3*t)=3*(3^h*t) := by simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [M] at Y
  omega
theorem pairJoin2 (z : Nat) (h : z%4=2) : orbit (3*z+2) 2=orbit z 2 := by
  have E1 : step z=z/2 := by unfold step; split <;> omega
  have E2 : step (3*z+2)=(3*z+2)/2 := by unfold step; split <;> omega
  have E3 : step (z/2)=(3*(z/2)+1)/2 := by unfold step; split <;> omega
  have E4 : step ((3*z+2)/2)=((3*z+2)/2)/2 := by unfold step; split <;> omega
  change step (step (3*z+2))=step (step z)
  rw [E1,E2,E3,E4]
  omega
theorem adaptiveJoin (z h t : Nat) (H : z+1=2^h*t) (good : (3^h*t)%4=3) :
    orbit (3*z+2) (h+2)=orbit z (h+2) := by
  have X := oddRun h z t H
  have O : orbit z h%4=2 := by omega
  rw [orbit_add,orbit_add,pairRun z h t H,pairJoin2 _ O]
def N (w : Nat) : Nat := 2607+3072*w
def M (w : Nat) : Nat := 2475+2916*w
def Z (w : Nat) : Nat := 5570+6561*w
theorem nterm (w : Nat) : orbit (N w) 10=3*Z w+2 := by
  have E := trace_sound 10 ⟨2607,3072⟩ ⟨16712,19683⟩ (by decide +kernel) w
  have H : (⟨16712,19683⟩ : Prog).eval w=3*Z w+2 := by change 16712+19683*w=3*(5570+6561*w)+2; omega
  exact E.trans H
theorem mterm (w : Nat) : orbit (M w) 2=Z w := by
  exact trace_sound 2 ⟨2475,2916⟩ ⟨5570,6561⟩ (by decide +kernel) w
theorem excluded (w h t : Nat) (H : Z w+1=2^h*t) (good : (3^h*t)%4=3) :
    ¬MinimalBad (N w) := by
  intro bad
  have C := bad.2.2 (M w) (by unfold M; omega) (by unfold M N; omega)
  apply bad.2.1
  apply (conv_shift (N w) (10+(h+2))).mp
  rw [orbit_add,nterm,adaptiveJoin (Z w) h t H good,←mterm,←orbit_add]
  exact (conv_shift _ _).mpr C
#print axioms adaptiveJoin
#print axioms excluded
end NexoR370Dominant326Adaptive
