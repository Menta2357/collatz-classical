import RedV54Gap3Return
import RedV54Gap1Return
namespace RedV54
open AdaptiveOddRun
theorem combined (j n v s : Nat) (hv:0<v)
    (link : 9^j*v=3+2*(4^n*(4*s)))
    (phase : (3^n*(3*s))%8=1) :
    orbit (8^j*(4*v)-7) ((3*j+3)+(2*n+5)) =
      orbit (8^j*(4*v)-10) ((3*j+3)+(2*n+5)) := by
  let r:=4^n*(4*s)
  have E:9^j*(4*v)=8*r+12 := by
    rw [show 9^j*(4*v)=4*(9^j*v) by ac_rfl,link]
    dsimp [r];omega
  obtain ⟨L,R⟩:=run j (4*v) (by omega)
  obtain ⟨S,T⟩:=exit3 r
  have H1:orbit (8^j*(4*v)-7) (3*j+3)=3*r+2 := by
    rw [add,L,E,show 8*r+12-7=8*r+5 by omega,S]
  have H2:orbit (8^j*(4*v)-10) (3*j+3)=3*r+1 := by
    rw [add,R,E,show 8*r+12-10=8*r+2 by omega,T]
  rw [add (8^j*(4*v)-7), add (8^j*(4*v)-10), H1,H2]
  have G:3*r=4^n*(4*(3*s)) := by dsimp [r];ac_rfl
  rw [G]
  exact adjacentArbitraryHeight n (3*s) phase
#print axioms combined
end RedV54
