import NexoOddTernaryNoCut
namespace NexoR7Point1899NoOldGrammar
theorem checked : NexoOddTernaryNoCut.Check 49258347=true := by decide +kernel
theorem noCut : ¬R370OddTernaryInverseActive.Cut 49258347 := NexoOddTernaryNoCut.sound _ checked
#print axioms noCut
end NexoR7Point1899NoOldGrammar
