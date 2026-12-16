import Base65ZeroPaths

open Base65ZeroPaths CollatzCharacterBridge.CoberturaInverted

#check originalX
#check sourceUX
#check middle
#check sourceVY
#check originalY
#check (transport : ∀ j : Nat,
  Transfer (6*(63+64*j)+4) → Transfer (54*(63+64*j)+42) → Transfer (63+64*j))

#print axioms originalX
#print axioms sourceUX
#print axioms middle
#print axioms sourceVY
#print axioms originalY
#print axioms transport
