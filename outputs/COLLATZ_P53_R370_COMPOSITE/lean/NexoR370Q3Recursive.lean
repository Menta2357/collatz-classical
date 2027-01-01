import NexoR370Q27Return3z2
namespace NexoR370Q3Recursive
open Pruned370 NexoReserveMinimalOneArm NexoR370Dominant326Adaptive NexoTernaryHeightX
set_option maxHeartbeats 500000
inductive Hits : Nat → Nat → Prop
 | base (u k c : Nat) : 2+3*u+1=2^k*c → (3^k*c)%4=3 → Hits (3+4*u) (k+4)
 | next {u n : Nat} : Hits (1+3*u) n → Hits (1+4*u) (2+n)
theorem join {x n : Nat} (H : Hits x n) :
    orbit x n=orbit (3*x-1) n := by
  induction H with
  | base u k c hc good =>
    have A := trace_sound 2 ⟨3,4⟩ ⟨8,9⟩ (by decide +kernel) u
    have B := trace_sound 2 ⟨8,12⟩ ⟨2,3⟩ (by decide +kernel) u
    change orbit (3+4*u) 2=8+9*u at A
    change orbit (8+12*u) 2=2+3*u at B
    have E : 3*(3+4*u)-1=8+12*u := by omega
    have F : 8+9*u=3*(2+3*u)+2 := by omega
    rw [show k+4=2+(k+2) by omega,E,
        orbit_add (3+4*u) 2 (k+2),orbit_add (8+12*u) 2 (k+2),A,B,F]
    exact adaptiveJoin (2+3*u) k c hc good
  | @next u n H ih =>
    have A := trace_sound 2 ⟨1,4⟩ ⟨1,3⟩ (by decide +kernel) u
    have B := trace_sound 2 ⟨2,12⟩ ⟨2,9⟩ (by decide +kernel) u
    change orbit (1+4*u) 2=1+3*u at A
    change orbit (2+12*u) 2=2+9*u at B
    have E : 3*(1+4*u)-1=2+12*u := by omega
    have F : 3*(1+3*u)-1=2+9*u := by omega
    rw [E,orbit_add (1+4*u) 2 n,orbit_add (2+12*u) 2 n,A,B,←F]
    exact ih
theorem excluded (w h t v n : Nat) (H : Z w+1=2^h*t)
    (G : 3^h*t=9+16*v) (hit : Hits (2+3*v) n) :
    ¬MinimalBad (N w) := by
  intro bad
  have C := bad.2.2 (M w) (by unfold M; omega) (by unfold M N; omega)
  have A := oddRun h (Z w) t H
  have E : orbit (Z w) h=8+16*v := by omega
  have F := pairRun (Z w) h t H
  have FF : orbit (3*Z w+2) h=26+48*v := by omega
  have P := trace_sound 4 ⟨8,16⟩ ⟨2,3⟩ (by decide +kernel) v
  have Q := trace_sound 4 ⟨26,48⟩ ⟨5,9⟩ (by decide +kernel) v
  change orbit (8+16*v) 4=2+3*v at P
  change orbit (26+48*v) 4=5+9*v at Q
  have J := join hit
  have J' : orbit (2+3*v) n=orbit (5+9*v) n := by
    have K : 3*(2+3*v)-1=5+9*v := by omega
    rwa [K] at J
  apply bad.2.1
  apply (conv_shift (N w) (10+(h+(4+n)))).mp
  rw [orbit_add,nterm,orbit_add,FF,orbit_add,Q,←J',←P,←orbit_add,←E,←orbit_add,←mterm,←orbit_add]
  exact (conv_shift _ _).mpr C
#print axioms join
#print axioms excluded
end NexoR370Q3Recursive
