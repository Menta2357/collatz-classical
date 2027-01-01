import Base65SelectorOdd

open CollatzCharacterBridge.CoberturaInverted

#check (Base65SelectorOdd.transfer : CollatzResidualBase0W768Complete.Remaining0 →
  ∀ a : Nat, a%81=65 → a%2=1 → Transfer a)

#print axioms Base65SelectorOdd.transfer

example (rem : CollatzResidualBase0W768Complete.Remaining0) (j : Nat) :
    Transfer (2495+5184*j) :=
  Base65SelectorOdd.transfer rem _ (by omega) (by omega)
