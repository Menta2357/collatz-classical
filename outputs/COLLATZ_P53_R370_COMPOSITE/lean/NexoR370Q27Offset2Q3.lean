import NexoR370Q27ReturnQ3
namespace NexoR370Q27Offset2Q3
open Pruned370 NexoReserveMinimalOneArm NexoR370Dominant326Adaptive NexoTernaryHeightX NexoR370Q3Recursive
set_option maxHeartbeats 500000
theorem block (s : Nat) : orbit (1+4*s) 2=1+3*s := by
  exact trace_sound 2 ⟨1,4⟩ ⟨1,3⟩ (by decide +kernel) s
theorem run (g b : Nat) : orbit (1+4^g*b) (2*g)=1+3^g*b := by
  induction g generalizing b with
  | zero => simp [orbit]
  | succ g ih =>
    rw [Nat.pow_succ, show 2*(g+1)=2+2*g by omega]
    have E : (4^g*4)*b=4*(4^g*b) := by ac_rfl
    rw [E,orbit_add,block]
    have F : 3*(4^g*b)=4^g*(3*b) := by ac_rfl
    rw [F,ih,Nat.pow_succ]
    ac_rfl
theorem bridge (a g b q : Nat) (H : a=1+4^g*b)
    (Q : 1+3^g*b=2*q) :
    orbit a (2*g+1)=q ∧ orbit (3*a-2) (2*g+1)=3*q-1 := by
  have E : 3*a-2=1+4^g*(3*b) := by
    rw [H]
    have F : 4^g*(3*b)=3*(4^g*b) := by ac_rfl
    omega
  have F : 1+3^g*(3*b)=2*(3*q-1) := by
    have H' : 3^g*(3*b)=3*(3^g*b) := by ac_rfl
    omega
  constructor
  · rw [orbit_add,H,run,Q]
    change step (2*q)=q
    unfold step; split <;> omega
  · rw [orbit_add,E,run,F]
    change step (2*(3*q-1))=3*q-1
    unfold step; split <;> omega
theorem excluded (w h t v g b q n : Nat)
    (H : Z w+1=2^h*t) (G : 3^h*t=29+32*v)
    (Hp : 17+18*v=1+4^g*b)
    (Q : 1+3^g*b=2*q) (hit : Hits q n) :
    ¬MinimalBad (N w) := by
  intro bad
  have C := bad.2.2 (M w) (by unfold M; omega) (by unfold M N; omega)
  have A := oddRun h (Z w) t H
  have E : orbit (Z w) h=28+32*v := by omega
  have F := pairRun (Z w) h t H
  have FF : orbit (3*Z w+2) h=86+96*v := by omega
  have P := trace_sound 4 ⟨28,32⟩ ⟨17,18⟩ (by decide +kernel) v
  have R := trace_sound 4 ⟨86,96⟩ ⟨49,54⟩ (by decide +kernel) v
  change orbit (28+32*v) 4=17+18*v at P
  change orbit (86+96*v) 4=49+54*v at R
  have J := bridge (17+18*v) g b q Hp Q
  have J2 : orbit (49+54*v) (2*g+1)=3*q-1 := by
    have E : 3*(17+18*v)-2=49+54*v := by omega
    rw [←E]; exact J.2
  have Hit := join hit
  apply bad.2.1
  apply (conv_shift (N w) (10+(h+(4+((2*g+1)+n))))).mp
  rw [orbit_add,nterm,orbit_add,FF,orbit_add,R,orbit_add,J2,←Hit,←J.1,←orbit_add,←P,←orbit_add,←E,←orbit_add,←mterm,←orbit_add]
  exact (conv_shift _ _).mpr C
#print axioms bridge
#print axioms excluded
end NexoR370Q27Offset2Q3
