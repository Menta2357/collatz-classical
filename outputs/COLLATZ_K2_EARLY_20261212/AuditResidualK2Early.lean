import CollatzResidualK2Early

open CollatzResidualK2Early

#check former_iff
#check early_transfer
#check remaining_iff
#check convergence_iff_remaining
#check fresh_exact
#check fresh_original
#check fresh_R25
#print axioms former_iff
#print axioms early_transfer
#print axioms remaining_iff
#print axioms convergence_iff_remaining
#print axioms fresh_exact
#print axioms fresh_original
#print axioms fresh_R25

example (rem : CollatzResidualBase0W768Complete.Remaining0) (z : Nat) :
    CollatzCharacterBridge.CoberturaInverted.Transfer
      (Base65K2.originalIndex (7437170461+2^34*(8+2^23*z))) :=
  early_transfer rem (fresh_R25 z).2
