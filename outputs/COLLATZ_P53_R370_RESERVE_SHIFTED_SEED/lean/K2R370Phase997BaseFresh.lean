import ShadowBurdaGenericCheck

namespace K2R370Phase997BaseFresh

def origin : Nat := 24026085

theorem fresh : CentralBridge.LiveNow origin ∧ ¬ CompressionDelta.Updated origin := by
  have safe : ShadowBurdaGenericCheck.check 997 = true := by decide +kernel
  have net := ShadowBurdaGenericFreshV2.net 997 11731
    (ShadowBurdaGenericCheck.sound 997 safe) (by decide +kernel) (by decide +kernel)
  have eq : ShadowBurdaGenericFreshV2.a 997 11731 = origin := by
    decide +kernel
  rw [eq] at net
  exact ⟨net.1, net.2.1⟩

end K2R370Phase997BaseFresh
