import ShadowBurdaGenericCheck

namespace K2R370Phase1899BaseFresh

def origin : Nat := 49258347

theorem fresh : CentralBridge.LiveNow origin ∧ ¬ CompressionDelta.Updated origin := by
  have safe : ShadowBurdaGenericCheck.check 1899 = true := by decide +kernel
  have net := ShadowBurdaGenericFreshV2.net 1899 24051
    (ShadowBurdaGenericCheck.sound 1899 safe) (by decide +kernel) (by decide +kernel)
  have eq : ShadowBurdaGenericFreshV2.a 1899 24051 = origin := by
    decide +kernel
  rw [eq] at net
  exact ⟨net.1, net.2.1⟩

end K2R370Phase1899BaseFresh
