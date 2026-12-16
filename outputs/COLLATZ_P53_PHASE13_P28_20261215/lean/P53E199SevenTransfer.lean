import P53E199SevenRows0
import P53E199SevenRows1

namespace P53E199Seven

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (U)

set_option maxHeartbeats 3000000

private theorem sourceCover (t : Nat)
    (tern : (199+256*t)%3≠2) :
    (99+128*t)%576=99 ∨ (99+128*t)%576=163 ∨
    (99+128*t)%576=291 ∨ (99+128*t)%576=355 ∨
    (99+128*t)%576=483 ∨ (99+128*t)%576=547 := by
  omega

/-- Only six M32 rows occur in the ordinary E199 branch. -/
theorem sourceTransfer (ext : Exterior) (t : Nat)
    (tern : (199+256*t)%3≠2) : Transfer (99+128*t) := by
  rcases sourceCover t tern with h|h|h|h|h|h
  · have eq : 99+128*t=99+576*((99+128*t)/576) := by omega
    rw [eq]
    exact row99 ext _
  · have eq : 99+128*t=163+576*((99+128*t)/576) := by omega
    rw [eq]
    exact row163 ext _
  · have eq : 99+128*t=291+576*((99+128*t)/576) := by omega
    rw [eq]
    exact row291 ext _
  · have eq : 99+128*t=355+576*((99+128*t)/576) := by omega
    rw [eq]
    exact row355 ext _
  · have eq : 99+128*t=483+576*((99+128*t)/576) := by omega
    rw [eq]
    exact row483 ext _
  · have eq : 99+128*t=547+576*((99+128*t)/576) := by omega
    rw [eq]
    exact row547 ext _

theorem ordinary (ext : Exterior) (t : Nat)
    (tern : (199+256*t)%3≠2) : Transfer (199+256*t) := by
  have pb := sourceTransfer ext t tern
  intro hx
  have hb := (P53Three.meeting (P53E199.O0 t) (P53E199.O1 t)).mp hx
  exact (P53Three.meeting (P53E199.O2 t) (P53E199.O3 t)).mp (pb hb)

theorem exceptional (ext : Exterior) (s : Nat) :
    Transfer (2503+6912*s) := by
  have pu : Transfer (53413+147456*s) :=
    payOuter ext 53413 147456 s (by decide)
  have pv : Transfer (480723+1327104*s) :=
    payOuter ext 480723 1327104 s (by decide)
  intro hx
  have hu := (P53Three.meeting (P53E199.E0 s) (P53E199.E1 s)).mp hx
  have huY := pu hu
  have bridge : Y (53413+147456*s)=X (480723+1327104*s) := by
    unfold X Y
    omega
  rw [bridge] at huY
  exact (P53Three.meeting (P53E199.E2 s) (P53E199.E3 s)).mp (pv huY)

/-- E199 under the stricter exterior, with no E199 or 7 source premise. -/
theorem transferFamily (ext : Exterior) (i : Nat)
    (phase : P53E199.Family i) (hu : U i) : Transfer i := by
  have eq : i=199+256*(i/256) := by unfold P53E199.Family at phase; omega
  rw [eq] at hu ⊢
  by_cases h : (i/256)%27=9
  · have eqE : 199+256*(i/256)=2503+6912*((i/256)/27) := by omega
    rw [eqE]
    exact exceptional ext ((i/256)/27)
  · exact ordinary ext (i/256) (P53M32.ternary hu)

end P53E199Seven
