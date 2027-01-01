import Mer520
#print Mer520.Contact
#print Mer518.UniqueX
#check Mer520.lines
#check Mer520.progression
#print axioms Mer520.evenLine
#print axioms Mer520.oddLine
#print axioms Mer520.lines
#print axioms Mer520.progression
example : ∃ T<2^18, ∀ j, Mer520.Contact (T+2^18*j) 18 :=
  Mer520.evenLine (by decide) (by decide)
example : ∃ T<2^19, ∀ j, Mer520.Contact (T+2^19*j) 19 :=
  Mer520.oddLine (by decide) (by decide)
example : ∃ T<2^28, ∀ j, Mer520.Contact (T+2^28*j) 28 :=
  Mer520.evenLine (by decide) (by decide)
example : ∃ T<2^29, ∀ j, Mer520.Contact (T+2^29*j) 29 :=
  Mer520.oddLine (by decide) (by decide)
