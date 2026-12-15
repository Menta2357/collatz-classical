import P53E199M32Cover
import P53E199Outer

namespace P53E199

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (U)

set_option maxHeartbeats 3000000

/-- The ordinary E199 physical bank consumes its M32 source. -/
theorem ordinary (ext : Exterior) (t : Nat)
    (tern : (199+256*t)%3≠2) : Transfer (199+256*t) := by
  have tb : (99+128*t)%3≠2 := by omega
  have pb := m32Transfer ext (99+128*t) (by omega) tb
  intro hx
  have hb := (P53Three.meeting (O0 t) (O1 t)).mp hx
  exact (P53Three.meeting (O2 t) (O3 t)).mp (pb hb)

/-- The exceptional bank consumes u then v, both directly outside all sectors. -/
theorem exceptional (ext : Exterior) (s : Nat) :
    Transfer (2503+6912*s) := by
  have pu : Transfer (53413+147456*s) :=
    payOuter ext 53413 147456 s (by decide)
  have pv : Transfer (480723+1327104*s) :=
    payOuter ext 480723 1327104 s (by decide)
  intro hx
  have hu := (P53Three.meeting (E0 s) (E1 s)).mp hx
  have huY := pu hu
  have bridge : Y (53413+147456*s)=X (480723+1327104*s) := by
    unfold X Y
    omega
  rw [bridge] at huY
  exact (P53Three.meeting (E2 s) (E3 s)).mp (pv huY)

/-- No old Outside or E199 premise appears: only the strictly cut exterior. -/
theorem transferFamily (ext : Exterior) (i : Nat)
    (phase : Family i) (_hu : U i) : Transfer i := by
  have eq : i=199+256*(i/256) := by unfold Family at phase; omega
  rw [eq] at _hu ⊢
  by_cases h : (i/256)%27=9
  · have eqE : 199+256*(i/256)=2503+6912*((i/256)/27) := by omega
    rw [eqE]
    exact exceptional ext ((i/256)/27)
  · exact ordinary ext (i/256) (P53M32.ternary _hu)

end P53E199
