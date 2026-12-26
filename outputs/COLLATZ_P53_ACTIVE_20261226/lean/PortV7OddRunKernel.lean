import Port1021HoldoutV7Down273
namespace PortV7OddRunKernel
open Phase85Unweighted (meet_sound)
open TerrasClock
set_option maxHeartbeats 15000000

private theorem oddStep (w : Nat) (hw : 0 < w) :
    orbit (2*w-1) 1 + 1 = 3*w := by
  have E := meet_sound ⟨1,2⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) (w-1)
  change orbit (1+2*(w-1)) 1 = 2+3*(w-1) at E
  rw [show 2*w-1=1+2*(w-1) by omega,E]
  omega

theorem oddRun (h q n : Nat) (H : n+1=2^h*q) :
    orbit n h + 1 = 3^h*q := by
  induction h generalizing q n with
  | zero => simpa [orbit] using H
  | succ h ih =>
    let w := 2^h*q
    have e : 2^(h+1)*q=2*w := by dsimp [w]; rw [Nat.pow_succ]; ac_rfl
    have pos : 0 < w := by omega
    have hn : n=2*w-1 := by omega
    have step : orbit n 1+1=2^h*(3*q) := by
      rw [hn,oddStep _ pos]
      dsimp [w]
      ac_rfl
    have go := ih (3*q) (orbit n 1) step
    rw [show h+1=1+h by omega,orbit_add,go]
    rw [show 1+h=h+1 by omega,Nat.pow_succ]
    ac_rfl

theorem join (h q n : Nat) (H : n+1=2^h*q)
    (cut : (3^h*q)%4=3) :
    orbit n (h+2)=orbit (3*n+2) (h+2) := by
  have H' : (3*n+2)+1=2^h*(3*q) := by
    calc
      (3*n+2)+1 = 3*(n+1) := by omega
      _ = 2^h*(3*q) := by rw [H]; ac_rfl
  have p := oddRun h q n H
  have p' := oddRun h (3*q) (3*n+2) H'
  have p'' : 3^h*(3*q)=3*(3^h*q) := by ac_rfl
  rw [p''] at p'
  let z := (3^h*q)/4
  have ev : orbit n h=4*z+2 := by dsimp [z]; omega
  have ev' : orbit (3*n+2) h=12*z+8 := by dsimp [z]; omega
  rw [orbit_add,orbit_add,ev,ev']
  simpa [Phase85Unweighted.Prog.at,Nat.add_comm] using
    meet_sound ⟨2,4⟩ 2 ⟨8,12⟩ 2 (by decide +kernel) z

end PortV7OddRunKernel
