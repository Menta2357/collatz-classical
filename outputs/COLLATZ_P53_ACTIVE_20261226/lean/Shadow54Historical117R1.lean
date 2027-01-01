import Shadow54HistoricalBase
namespace Shadow54Historical117R1
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open Base0Variable620 (Path)
open TailEvenCleanDirect (Clean)
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
open Shadow54HistoricalBase (Exterior BoundedExterior meeting)
open CollatzResidualBase0Rank0Phase117
theorem bounded0 (j : Nat) : BoundedExterior (2^15) (a0 j) := by
  intro pay
  have p1 : Transfer (u0_1 j) := pay _ (by unfold Exterior Clean u0_1; omega) (by unfold u0_1 a0; omega)
  have p2 : Transfer (u0_2 j) := pay _ (by unfold Exterior Clean u0_2; omega) (by unfold u0_2 a0; omega)
  have p3 : Transfer (u0_3 j) := pay _ (by unfold Exterior Clean u0_3; omega) (by unfold u0_3 a0; omega)
  have p4 : Transfer (u0_4 j) := pay _ (by unfold Exterior Clean u0_4; omega) (by unfold u0_4 a0; omega)
  have p5 : Transfer (u0_5 j) := pay _ (by unfold Exterior Clean u0_5; omega) (by unfold u0_5 a0; omega)
  intro hx
  have h1 := p1 ((meeting (r0_0L j) (r0_0R j)).mp hx)
  have h2 := p2 ((meeting (r0_1L j) (r0_1R j)).mp h1)
  have h3 := p3 ((meeting (r0_2L j) (r0_2R j)).mp h2)
  have h4 := p4 ((meeting (r0_3L j) (r0_3R j)).mp h3)
  have h5 := p5 ((meeting (r0_4L j) (r0_4R j)).mp h4)
  exact (meeting (r0_5L j) (r0_5R j)).mp h5
theorem bounded1 (j : Nat) : BoundedExterior (2^15) (rowA1 j) := by
  intro pay
  have p1 : Transfer (u1_1 j) := pay _ (by unfold Exterior Clean u1_1; omega) (by unfold u1_1 rowA1; omega)
  intro hx
  have h1 := p1 ((meeting (r1_0L j) (r1_0R j)).mp hx)
  exact (meeting (r1_1L j) (r1_1R j)).mp h1
theorem bounded3 (j : Nat) : BoundedExterior (2^15) (a3 j) := by
  intro pay
  have p1 : Transfer (u3_1 j) := pay _ (by unfold Exterior Clean u3_1; omega) (by unfold u3_1 a3; omega)
  have p2 : Transfer (u3_2 j) := pay _ (by unfold Exterior Clean u3_2; omega) (by unfold u3_2 a3; omega)
  have p3 : Transfer (u3_3 j) := pay _ (by unfold Exterior Clean u3_3; omega) (by unfold u3_3 a3; omega)
  intro hx
  have h1 := p1 ((meeting (r3_0L j) (r3_0R j)).mp hx)
  have h2 := p2 ((meeting (r3_1L j) (r3_1R j)).mp h1)
  have h3 := p3 ((meeting (r3_2L j) (r3_2R j)).mp h2)
  exact (meeting (r3_3L j) (r3_3R j)).mp h3
theorem bounded19 (j : Nat) : BoundedExterior (2^15) (a19 j) := by
  intro pay
  have p1 : Transfer (u19_1 j) := pay _ (by unfold Exterior Clean u19_1; omega) (by unfold u19_1 a19; omega)
  have p2 : Transfer (u19_2 j) := pay _ (by unfold Exterior Clean u19_2; omega) (by unfold u19_2 a19; omega)
  intro hx
  have h1 := p1 ((meeting (r19_0L j) (r19_0R j)).mp hx)
  have h2 := p2 ((meeting (r19_1L j) (r19_1R j)).mp h1)
  exact (meeting (r19_2L j) (r19_2R j)).mp h2
theorem bounded7 (j : Nat) : BoundedExterior (2^15) (a7 j) := by
  intro pay
  have p1 : Transfer (u7_1 j) := pay _ (by unfold Exterior Clean u7_1; omega) (by unfold u7_1 a7; omega)
  intro hx
  have h1 := p1 ((meeting (r7_0L j) (r7_0R j)).mp hx)
  exact (meeting (r7_1L j) (r7_1R j)).mp h1
end Shadow54Historical117R1
