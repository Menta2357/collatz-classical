import NexoReserveShiftedSeedRouter
namespace NexoReserveShiftedSeedExamples
open NexoReserveShiftedSeedRouter
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def row0 : Route := ⟨3,255007790074960841539584,381,29014219670751100192948224,83,95,83,95⟩
theorem good0 : Good row0 := by decide +kernel
theorem pay0 (v : Nat) : CollatzCharacterBridge.CoberturaInverted.Transfer ((O row0).eval v) := pay row0 v good0
#print axioms pay0
def row1 : Route := ⟨4,8160249282398746929266688,250879,475368975085586025561263702016,97,100,97,100⟩
theorem good1 : Good row1 := by decide +kernel
theorem pay1 (v : Nat) : CollatzCharacterBridge.CoberturaInverted.Transfer ((O row1).eval v) := pay row1 v good1
#print axioms pay1
def row2 : Route := ⟨3,32640997129594987717066752,23935,237684487542793012780631851008,96,102,96,102⟩
theorem good2 : Good row2 := by decide +kernel
theorem pay2 (v : Nat) : CollatzCharacterBridge.CoberturaInverted.Transfer ((O row2).eval v) := pay row2 v good2
#print axioms pay2
def row3 : Route := ⟨3,32640997129594987717066752,95743,950737950171172051122527404032,98,102,98,102⟩
theorem good3 : Good row3 := by decide +kernel
theorem pay3 (v : Nat) : CollatzCharacterBridge.CoberturaInverted.Transfer ((O row3).eval v) := pay row3 v good3
#print axioms pay3
end NexoReserveShiftedSeedExamples
