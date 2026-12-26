import TailTerminalGap3Family
import TailTerminalShapeRouter
namespace TailTerminalShapeExtensions
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem nineEven (v : Nat) :
    orbit (2+2*v) 1=1+v ∧ orbit (17+18*v) 1=26+27*v := by
  constructor
  · have q := meet_sound ⟨2,2⟩ 1 ⟨1,1⟩ 0 (by decide +kernel) v
    change orbit (2+2*v) 1=1+1*v at q
    simpa only [Nat.one_mul] using q
  · exact meet_sound ⟨17,18⟩ 1 ⟨26,27⟩ 0 (by decide +kernel) v
theorem nineOdd (v : Nat) :
    orbit (1+2*v) 1=2+3*v ∧ orbit (8+18*v) 1=4+9*v := by
  constructor
  · exact meet_sound ⟨1,2⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) v
  · exact meet_sound ⟨8,18⟩ 1 ⟨4,9⟩ 0 (by decide +kernel) v
theorem threeEven (v : Nat) :
    orbit (2+2*v) 1=1+v ∧ orbit (4+6*v) 1=2+3*v := by
  constructor
  · have q := meet_sound ⟨2,2⟩ 1 ⟨1,1⟩ 0 (by decide +kernel) v
    change orbit (2+2*v) 1=1+1*v at q
    simpa only [Nat.one_mul] using q
  · exact meet_sound ⟨4,6⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) v
theorem threeOdd (v : Nat) :
    orbit (1+2*v) 1=2+3*v ∧ orbit (1+6*v) 1=2+9*v := by
  constructor
  · exact meet_sound ⟨1,2⟩ 1 ⟨2,3⟩ 0 (by decide +kernel) v
  · exact meet_sound ⟨1,6⟩ 1 ⟨2,9⟩ 0 (by decide +kernel) v
theorem nineToGap3 (v : Nat) :
    orbit (1+4*v) 2=1+3*v ∧ orbit (8+36*v) 2=2+9*v := by
  constructor
  · exact meet_sound ⟨1,4⟩ 2 ⟨1,3⟩ 0 (by decide +kernel) v
  · exact meet_sound ⟨8,36⟩ 2 ⟨2,9⟩ 0 (by decide +kernel) v
theorem nineToGrowth (v : Nat) :
    orbit (3+4*v) 2=8+9*v ∧ orbit (26+36*v) 2=20+27*v ∧
    3+4*v<8+9*v := by
  refine ⟨?_,?_,by omega⟩
  · exact meet_sound ⟨3,4⟩ 2 ⟨8,9⟩ 0 (by decide +kernel) v
  · exact meet_sound ⟨26,36⟩ 2 ⟨20,27⟩ 0 (by decide +kernel) v
def A8 : Prog := ⟨8,32⟩
def B8 : Prog := ⟨20,96⟩
theorem entry8 (w : Nat) :
    orbit (A8.at w) 5=TailTerminalGap3Paid.Z.at w ∧
    orbit (B8.at w) 5=TailTerminalGap3Paid.V.at w := by
  constructor
  · exact meet_sound A8 5 TailTerminalGap3Paid.Z 0 (by decide +kernel) w
  · exact meet_sound B8 5 TailTerminalGap3Paid.V 0 (by decide +kernel) w
theorem entry8Iff (w : Nat) :
    (Converges (A8.at w) ↔ Converges (B8.at w)) ↔
    (Converges (TailTerminalGap3Paid.Z.at w) ↔ Converges (TailTerminalGap3Paid.V.at w)) := by
  have E := entry8 w
  have a := (converges_shift (A8.at w) 5).symm
  have b := (converges_shift (B8.at w) 5).symm
  rw [E.1] at a
  rw [E.2] at b
  constructor
  · intro ih
    exact a.symm.trans (ih.trans b)
  · intro ih
    exact a.trans (ih.trans b.symm)
#print axioms nineEven
#print axioms nineOdd
#print axioms threeEven
#print axioms threeOdd
#print axioms nineToGap3
#print axioms nineToGrowth
#print axioms entry8Iff
end TailTerminalShapeExtensions
