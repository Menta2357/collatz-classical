import VecinosRank
import CoberturaV4Nexo

namespace VecinosRank

open CollatzCharacterBridge.CoberturaInverted

/-- The low-rank bank suffices for convergence on all positive integers. -/
theorem positiveConvergenceIffLowRank :
    (∀ n : Nat, 0<n → Converges n) ↔ LowRankBase := by
  constructor
  · intro convergence j d _ _ _ _
    apply convergence (Y (2^j*d-2))
    unfold Y
    omega
  · intro base
    exact CollatzCharacterBridge.CoberturaV4Nexo.all_transfers_iff_positive_convergence.mp
      (allTransfersOfLowRank base)

end VecinosRank
