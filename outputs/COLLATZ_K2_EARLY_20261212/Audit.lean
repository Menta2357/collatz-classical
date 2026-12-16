import K2Early

open CollatzCharacterBridge.CoberturaInverted
open CollatzResidualBase0W768Complete (Remaining0)
open K2Early

#check leftX
#check rightX
#check leftY
#check rightY
#check source
#check originalIndex_eq
#check transferFamily
#check transferOriginal

example (rem : Remaining0) (z : Nat) :
    Transfer (Base65K2.originalIndex (7437170461+2^34*(8+2^23*z))) :=
  transferOriginal rem _

#print axioms leftX
#print axioms rightX
#print axioms leftY
#print axioms rightY
#print axioms source
#print axioms originalIndex_eq
#print axioms transferFamily
#print axioms transferOriginal
