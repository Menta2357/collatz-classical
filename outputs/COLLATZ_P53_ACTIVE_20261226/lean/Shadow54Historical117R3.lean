import Shadow54HistoricalBase
namespace Shadow54Historical117R3
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Base0Variable620 (Path)
open TailEvenCleanDirect (Clean)
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
open Shadow54HistoricalBase (Exterior BoundedExterior meeting)
open CollatzResidualBase0Rank0Phase117
theorem bounded15 (j : Nat) : BoundedExterior (2^15) (a15 j) := by
  intro pay
  have p1 : Transfer (u15_1 j) := pay _ (by unfold Exterior Clean u15_1; omega) (by unfold u15_1 a15; omega)
  have p2 : Transfer (u15_2 j) := pay _ (by unfold Exterior Clean u15_2; omega) (by unfold u15_2 a15; omega)
  have p3 : Transfer (u15_3 j) := pay _ (by unfold Exterior Clean u15_3; omega) (by unfold u15_3 a15; omega)
  have p4 : Transfer (u15_4 j) := pay _ (by unfold Exterior Clean u15_4; omega) (by unfold u15_4 a15; omega)
  have p5 : Transfer (u15_5 j) := pay _ (by unfold Exterior Clean u15_5; omega) (by unfold u15_5 a15; omega)
  have p6 : Transfer (u15_6 j) := pay _ (by unfold Exterior Clean u15_6; omega) (by unfold u15_6 a15; omega)
  have p7 : Transfer (u15_7 j) := pay _ (by unfold Exterior Clean u15_7; omega) (by unfold u15_7 a15; omega)
  have p8 : Transfer (u15_8 j) := pay _ (by unfold Exterior Clean u15_8; omega) (by unfold u15_8 a15; omega)
  have p9 : Transfer (u15_9 j) := pay _ (by unfold Exterior Clean u15_9; omega) (by unfold u15_9 a15; omega)
  have p10 : Transfer (u15_10 j) := pay _ (by unfold Exterior Clean u15_10; omega) (by unfold u15_10 a15; omega)
  intro hx
  have h1 := p1 ((meeting (r15_0L j) (r15_0R j)).mp hx)
  have h2 := p2 ((meeting (r15_1L j) (r15_1R j)).mp h1)
  have h3 := p3 ((meeting (r15_2L j) (r15_2R j)).mp h2)
  have h4 := p4 ((meeting (r15_3L j) (r15_3R j)).mp h3)
  have h5 := p5 ((meeting (r15_4L j) (r15_4R j)).mp h4)
  have h6 := p6 ((meeting (r15_5L j) (r15_5R j)).mp h5)
  have h7 := p7 ((meeting (r15_6L j) (r15_6R j)).mp h6)
  have h8 := p8 ((meeting (r15_7L j) (r15_7R j)).mp h7)
  have h9 := p9 ((meeting (r15_8L j) (r15_8R j)).mp h8)
  have h10 := p10 ((meeting (r15_9L j) (r15_9R j)).mp h9)
  exact (meeting (r15_10L j) (r15_10R j)).mp h10
end Shadow54Historical117R3
