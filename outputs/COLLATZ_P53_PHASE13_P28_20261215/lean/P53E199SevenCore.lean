import P53E199Transfer
import CollatzResidualBase0Rank0P53Phase1075

namespace P53E199Seven

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (U)

set_option maxHeartbeats 3000000

/-- The E199 exterior with the additional exclusion of 7 mod 2048. -/
def Exterior : Prop :=
  ∀ i, U i → i%32≠3 → i%2048≠341 → i%2048≠1075 →
    i%2048≠7 → i%256≠199 → Transfer i

def MSource (b d : Nat) : Prop :=
  P53E199.MSource b d ∧
  b%Nat.gcd d 2048≠7%Nat.gcd d 2048

instance (b d : Nat) : Decidable (MSource b d) := by
  unfold MSource
  infer_instance

/-- Pays one inherited M32 source from the narrower exterior. -/
theorem payM32 (ext : Exterior) (b d t : Nat) (hs : MSource b d) :
    Transfer (b+d*t) := by
  rcases hs with ⟨base,n7⟩
  rcases base with ⟨⟨safe,n3,_,_,n341⟩,n1075,n199⟩
  have ok := P53Three.affineSafe b d t safe
  by_cases direct : Base0Direct27.Direct (b+d*t)
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed (b+d*t)
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  exact ext _ (P53Three.uOfSafe ok direct fav)
    (P53Three.affineAvoid n3) (P53Three.affineAvoid n341)
    (P53Three.affineAvoid n1075) (P53Three.affineAvoid n7)
    (P53Three.affineAvoid n199)

def ESource (b d : Nat) : Prop :=
  P53E199.ESource b d ∧
  b%Nat.gcd d 2048≠7%Nat.gcd d 2048

instance (b d : Nat) : Decidable (ESource b d) := by
  unfold ESource
  infer_instance

/-- Pays an exceptional source directly outside every cut sector. -/
theorem payOuter (ext : Exterior) (b d t : Nat) (hs : ESource b d) :
    Transfer (b+d*t) := by
  rcases hs with ⟨base,n7⟩
  rcases base with ⟨safe,n3,n341,n1075,n199⟩
  have ok := P53Three.affineSafe b d t safe
  by_cases direct : Base0Direct27.Direct (b+d*t)
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed (b+d*t)
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  exact ext _ (P53Three.uOfSafe ok direct fav)
    (P53Three.affineAvoid n3) (P53Three.affineAvoid n341)
    (P53Three.affineAvoid n1075) (P53Three.affineAvoid n7)
    (P53Three.affineAvoid n199)

end P53E199Seven
