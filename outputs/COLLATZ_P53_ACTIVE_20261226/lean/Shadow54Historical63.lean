import Shadow54HistoricalBase
namespace Shadow54Historical63
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Base0Variable620 (Path)
open TailEvenCleanDirect (Clean)
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
open Shadow54HistoricalBase (Exterior BoundedExterior meeting)
open CollatzResidualBase0Rank0Phase63
theorem bounded (j : Nat) : BoundedExterior (2^18) (a j) := by
  intro pay
  have p1 : Transfer (b j) := pay _ (by unfold Exterior Clean b; omega) (by unfold b a; omega)
  have p2 : Transfer (cFirst j) := pay _ (by unfold Exterior Clean cFirst; omega) (by unfold cFirst a; omega)
  have p3 : Transfer (cSecond j) := pay _ (by unfold Exterior Clean cSecond; omega) (by unfold cSecond a; omega)
  have pu : Transfer (u j) := by
    by_cases reentry : j%9=4
    · have eq : u j = uReentry (j/9) := by unfold u uReentry; omega
      rw [eq]
      have pi : j=4+9*(j/9) := by omega
      have p4 : Transfer (uFirst (j/9)) := pay _ (by unfold Exterior Clean uFirst; omega) (by unfold uFirst a; omega)
      have p5 : Transfer (uSecond (j/9)) := pay _ (by unfold Exterior Clean uSecond; omega) (by unfold uSecond a; omega)
      have p6 : Transfer (uThird (j/9)) := pay _ (by unfold Exterior Clean uThird; omega) (by unfold uThird a; omega)
      intro h
      have h1 := p4 ((meeting (uReentryX (j/9)) (uFirstX (j/9))).mp h)
      have h2 := p5 ((meeting (uFirstY (j/9)) (uSecondX (j/9))).mp h1)
      have h3 := p6 ((meeting (uSecondY (j/9)) (uThirdX (j/9))).mp h2)
      exact (meeting (uThirdY (j/9)) (uReentryY (j/9))).mp h3
    · apply pay
      · have no54 : u j%54≠9 := fun h => reentry ((reentry_iff j).mp h)
        unfold Exterior Clean u at *
        omega
      · unfold u a; omega
  have pc : Transfer (c j) := by
    intro h
    have h1 := p2 ((meeting (cX12 j) (cFirstX j)).mp h)
    have h2 := p3 ((meeting (cFirstY j) (cSecondX j)).mp h1)
    exact (meeting (cSecondY j) (cY12 j)).mp h2
  intro hx
  have hb := p1 ((meeting (aX j) (bX j)).mp hx)
  have hc := pc ((meeting (bY j) (cX j)).mp hb)
  have hu := pu ((meeting (cYZero j) (uX j)).mp hc)
  exact (meeting (uY j) (aY j)).mp hu
end Shadow54Historical63
