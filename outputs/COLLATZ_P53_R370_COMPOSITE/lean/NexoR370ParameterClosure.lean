import NexoR370ParameterProjection
import R370RemProjectionCompose
namespace NexoR370ParameterClosure
open Pruned370 NexoR370ParameterProjection
theorem close (pay : ∀ s, Projected s → Transfer (27*s)) :
    ∀ n, 0<n → CollatzCharacterBridge.CoberturaInverted.Converges n :=
  classicalClosure R370RemProjection.rootTreeOK R370RemProjection.rootCovers pay
#print axioms close
end NexoR370ParameterClosure
