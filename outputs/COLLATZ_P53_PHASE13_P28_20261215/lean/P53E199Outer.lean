import P53E199Books

namespace P53E199

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (U)

set_option maxHeartbeats 3000000

/-- The two exceptional sources avoid every excluded sector for all parameters. -/
def ESource (b d : Nat) : Prop :=
  P53Three.AffineSafe b d ∧
  b%Nat.gcd d 32≠3%Nat.gcd d 32 ∧
  b%Nat.gcd d 2048≠341%Nat.gcd d 2048 ∧
  b%Nat.gcd d 2048≠1075%Nat.gcd d 2048 ∧
  b%Nat.gcd d 256≠199%Nat.gcd d 256

instance (b d : Nat) : Decidable (ESource b d) := by
  unfold ESource P53Three.AffineSafe
  infer_instance

theorem payOuter (ext : Exterior) (b d t : Nat) (hs : ESource b d) :
    Transfer (b+d*t) := by
  rcases hs with ⟨safe,n3,n341,n1075,n199⟩
  have ok := P53Three.affineSafe b d t safe
  by_cases direct : Base0Direct27.Direct (b+d*t)
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed (b+d*t)
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  exact ext _ (P53Three.uOfSafe ok direct fav)
    (P53Three.affineAvoid n3) (P53Three.affineAvoid n341)
    (P53Three.affineAvoid n1075) (P53Three.affineAvoid n199)

theorem exceptionalEdgeU (s : Nat) :
    Four.Edge (53413+147456*s) (2503+6912*s) :=
  ⟨⟨2503,6912,53413,147456⟩, List.mem_of_getElem? (i:=203) rfl, s, rfl, rfl⟩

theorem exceptionalEdgeV (s : Nat) :
    Four.Edge (480723+1327104*s) (2503+6912*s) :=
  ⟨⟨2503,6912,480723,1327104⟩, List.mem_of_getElem? (i:=204) rfl, s, rfl, rfl⟩

theorem exceptionalContractionU (s : Nat) :
    4096*Four.rank (53413+147456*s)<729*Four.rank (2503+6912*s) :=
  Four.contraction (exceptionalEdgeU s)

theorem exceptionalContractionV (s : Nat) :
    4096*Four.rank (480723+1327104*s)<729*Four.rank (2503+6912*s) :=
  Four.contraction (exceptionalEdgeV s)

end P53E199
