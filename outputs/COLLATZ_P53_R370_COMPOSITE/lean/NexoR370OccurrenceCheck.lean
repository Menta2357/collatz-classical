import NexoR370OccurrenceExpansion
namespace NexoR370OccurrenceCheck
open Pruned370 Selector370Data R370RemProjection NexoR370ImageExpansion NexoR370OccurrenceExpansion
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
theorem complete : selectedBank.all (Complete root 3)=true := by decide +kernel
theorem count : occurrences.length=4229 := by decide +kernel
#print axioms complete
#print axioms count
end NexoR370OccurrenceCheck
