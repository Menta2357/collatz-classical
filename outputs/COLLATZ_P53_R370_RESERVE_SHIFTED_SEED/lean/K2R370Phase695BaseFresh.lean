import ShadowBurdaGenericCheck

namespace K2R370Phase695BaseFresh

def origin : Nat := 15863524604983164030494231223

theorem fresh : CentralBridge.LiveNow origin ∧ ¬ CompressionDelta.Updated origin := by
  have safe : ShadowBurdaGenericCheck.check 695 = true := by decide +kernel
  have net := ShadowBurdaGenericFreshV2.net 695 7745861623526935561764761
    (ShadowBurdaGenericCheck.sound 695 safe) (by decide +kernel) (by decide +kernel)
  have eq : ShadowBurdaGenericFreshV2.a 695 7745861623526935561764761 = origin := by
    decide +kernel
  rw [eq] at net
  exact ⟨net.1, net.2.1⟩

end K2R370Phase695BaseFresh
