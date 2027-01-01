import Shadow54HistoricalBase
namespace Shadow54Historical117R2
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Base0Variable620 (Path)
open TailEvenCleanDirect (Clean)
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
open Shadow54HistoricalBase (Exterior BoundedExterior meeting)
open CollatzResidualBase0Rank0Phase117
theorem bounded11 (j : Nat) : BoundedExterior (2^15) (a11 j) := by
  intro pay
  have p1 : Transfer (u11_1 j) := pay _ (by unfold Exterior Clean u11_1; omega) (by unfold u11_1 a11; omega)
  have p2 : Transfer (u11_2 j) := pay _ (by unfold Exterior Clean u11_2; omega) (by unfold u11_2 a11; omega)
  have p3 : Transfer (u11_3 j) := pay _ (by unfold Exterior Clean u11_3; omega) (by unfold u11_3 a11; omega)
  have p4 : Transfer (u11_4 j) := pay _ (by unfold Exterior Clean u11_4; omega) (by unfold u11_4 a11; omega)
  have p5 : Transfer (u11_5 j) := pay _ (by unfold Exterior Clean u11_5; omega) (by unfold u11_5 a11; omega)
  have p6 : Transfer (u11_6 j) := pay _ (by unfold Exterior Clean u11_6; omega) (by unfold u11_6 a11; omega)
  have p7 : Transfer (u11_7 j) := pay _ (by unfold Exterior Clean u11_7; omega) (by unfold u11_7 a11; omega)
  intro hx
  have h1 := p1 ((meeting (r11_0L j) (r11_0R j)).mp hx)
  have h2 := p2 ((meeting (r11_1L j) (r11_1R j)).mp h1)
  have h3 := p3 ((meeting (r11_2L j) (r11_2R j)).mp h2)
  have h4 := p4 ((meeting (r11_3L j) (r11_3R j)).mp h3)
  have h5 := p5 ((meeting (r11_4L j) (r11_4R j)).mp h4)
  have h6 := p6 ((meeting (r11_5L j) (r11_5R j)).mp h5)
  have h7 := p7 ((meeting (r11_6L j) (r11_6R j)).mp h6)
  exact (meeting (r11_7L j) (r11_7R j)).mp h7
end Shadow54Historical117R2
