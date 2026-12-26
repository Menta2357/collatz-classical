import Shadow54HistoricalBase
namespace Shadow54HistoricalOne
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Base0Variable620 (Path)
open TailEvenCleanDirect (Clean)
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
open Shadow54HistoricalBase (Exterior BoundedExterior meeting)
open Base0Lift1Paths
theorem bounded (j : Nat) : BoundedExterior (2^10) (a j) := by
  intro pay
  have p1 : Transfer (b j) := pay _ (by unfold Exterior Clean b; omega) (by unfold b a; omega)
  have p2 : Transfer (c j) := pay _ (by unfold Exterior Clean c; omega) (by unfold c a; omega)
  have p3 : Transfer (u j) := pay _ (by unfold Exterior Clean u; omega) (by unfold u a; omega)
  intro hx
  have h1 := p1 ((meeting (ax j) (bx j)).mp hx)
  have h2 := p2 ((meeting (byPath j) (cx j)).mp h1)
  have h3 := p3 ((meeting (cy j) (ux j)).mp h2)
  exact (meeting (uy j) (ay j)).mp h3
end Shadow54HistoricalOne
