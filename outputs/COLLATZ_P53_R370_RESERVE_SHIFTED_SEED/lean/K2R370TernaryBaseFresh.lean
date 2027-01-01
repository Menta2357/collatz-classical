import ShadowBurdaGenericCheck

namespace K2R370TernaryBaseFresh

def origin : Nat := 4155

theorem fresh : CentralBridge.LiveNow origin ∧ ¬ CompressionDelta.Updated origin := by
  have safe : ShadowBurdaGenericCheck.check 59 = true := by decide +kernel
  have net := ShadowBurdaGenericFreshV2.net 59 2
    (ShadowBurdaGenericCheck.sound 59 safe) (by decide +kernel) (by decide +kernel)
  have eq : ShadowBurdaGenericFreshV2.a 59 2 = origin := by
    decide +kernel
  rw [eq] at net
  exact ⟨net.1, net.2.1⟩

end K2R370TernaryBaseFresh
