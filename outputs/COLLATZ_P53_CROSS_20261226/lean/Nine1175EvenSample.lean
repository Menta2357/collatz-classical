import Nine1175EvenCore

namespace Nine1175Even
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock

def kSample (t : Nat) := 25510067654+34359738368*t
def sSample (t : Nat) := 17230159354433352522764143579+23207455796603704978886885376*t
def bSample (t : Nat) := 665494397978354241535137+896360358965349246640128*t
def uSample (t : Nat) := 177665557663410733183269+239299329230617529590083*t

theorem edgeSample (t : Nat) :
    VariableK16.Edge 7 (sSample t) (1243+2048*uSample t) := by
  refine ⟨by decide, ⟨bSample t, ?_, ?_, ?_⟩⟩
  · dsimp [bSample]; omega
  · rw [show (4:Nat)^7=16384 by decide]
    dsimp [sSample,bSample]
    omega
  · rw [show (3:Nat)^7=2187 by decide]
    dsimp [uSample,bSample]
    omega

theorem derivesSample (t : Nat) : VariableK16.Derives [7] (sSample t) :=
  VariableK16.Derives.next (edgeSample t) (VariableK16.Derives.base (uSample t))

theorem sampleGuard (t : Nat) : Guard (kSample t) := by
  refine ⟨sSample t,[7],?_,?_,derivesSample t⟩
  · dsimp [Nine1175Fast.q,Shadow1175InverseNineV2.q,kSample,sSample]
    omega
  · dsimp [sSample]
    omega

theorem samplePay (t : Nat) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w (kSample t))) :=
  pay (kSample t) (sampleGuard t)

end Nine1175Even
