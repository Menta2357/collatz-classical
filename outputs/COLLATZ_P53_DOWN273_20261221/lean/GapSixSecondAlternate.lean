import GapSixSecondCorridor
namespace GapSixSecondAlternate
open Phase85Unweighted
open TerrasClock (orbit orbit_add)

theorem entry (q : Nat) :
    orbit (90+128*q) 7=20+27*q ∧ orbit (96+128*q) 7=8+9*q :=
  ⟨meet_sound ⟨90,128⟩ 7 ⟨20,27⟩ 0 (by decide +kernel) q,
    meet_sound ⟨96,128⟩ 7 ⟨8,9⟩ 0 (by decide +kernel) q⟩

theorem exit (q h d t : Nat) (eq : 9*q+6=4^h*d) (ok : 3^h*d=10+64*t) :
    orbit (90+128*q) (7+2*h+6)=orbit (96+128*q) (7+2*h+6) := by
  have E := entry q
  have J := GapSixSecondCorridor.jump h d
  rw [orbit_add,orbit_add,orbit_add,orbit_add,E.1,E.2,
    show 20+27*q=2+3*(4^h*d) by omega,
    show 8+9*q=2+4^h*d by omega,J.1,J.2,ok,
    show 2+3*(10+64*t)=32+192*t by omega,show 2+(10+64*t)=12+64*t by omega]
  exact GapSixSecondCorridor.direct t
#print axioms entry
#print axioms exit
end GapSixSecondAlternate
