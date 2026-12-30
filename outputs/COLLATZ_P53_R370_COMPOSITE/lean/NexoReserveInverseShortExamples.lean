import NexoReserveShiftedSeedRouter
namespace NexoReserveInverseShortExamples
open NexoReserveShiftedSeedRouter
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def row0 : Route := ⟨0,1,1003487205,1610612736,11,4,28,21⟩
theorem good0 : Good row0 := by decide +kernel
theorem pay0 (v : Nat) : CollatzCharacterBridge.CoberturaInverted.Transfer ((O row0).eval v) := pay row0 v good0
#print axioms pay0
def row1 : Route := ⟨0,9,148664761,2147483648,10,1,12,3⟩
theorem good1 : Good row1 := by decide +kernel
theorem pay1 (v : Nat) : CollatzCharacterBridge.CoberturaInverted.Transfer ((O row1).eval v) := pay row1 v good1
#print axioms pay1
def row2 : Route := ⟨6,9,1580320531,2147483648,11,2,31,22⟩
theorem good2 : Good row2 := by decide +kernel
theorem pay2 (v : Nat) : CollatzCharacterBridge.CoberturaInverted.Transfer ((O row2).eval v) := pay row2 v good2
#print axioms pay2
def row3 : Route := ⟨4,9,2206203877,4294967296,11,1,13,3⟩
theorem good3 : Good row3 := by decide +kernel
theorem pay3 (v : Nat) : CollatzCharacterBridge.CoberturaInverted.Transfer ((O row3).eval v) := pay row3 v good3
#print axioms pay3
def row4 : Route := ⟨4,2187,9079027,4294967296,10,0,32,22⟩
theorem good4 : Good row4 := by decide +kernel
theorem pay4 (v : Nat) : CollatzCharacterBridge.CoberturaInverted.Transfer ((O row4).eval v) := pay row4 v good4
#print axioms pay4
def row5 : Route := ⟨2,9,2503533401,8589934592,12,1,14,3⟩
theorem good5 : Good row5 := by decide +kernel
theorem pay5 (v : Nat) : CollatzCharacterBridge.CoberturaInverted.Transfer ((O row5).eval v) := pay row5 v good5
#print axioms pay5
def row6 : Route := ⟨4,2187,18158055,8589934592,11,0,33,22⟩
theorem good6 : Good row6 := by decide +kernel
theorem pay6 (v : Nat) : CollatzCharacterBridge.CoberturaInverted.Transfer ((O row6).eval v) := pay row6 v good6
#print axioms pay6
end NexoReserveInverseShortExamples
