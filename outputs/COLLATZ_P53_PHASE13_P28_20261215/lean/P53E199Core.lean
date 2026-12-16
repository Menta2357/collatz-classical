import P53M32Equiv
import FourRank

namespace P53E199

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (U)

set_option maxHeartbeats 3000000

/-- The only permitted exterior. Every historical filter remains in U. -/
def Exterior : Prop :=
  ∀ i, U i → i%32≠3 → i%2048≠341 → i%2048≠1075 →
    i%256≠199 → Transfer i

def Family (i : Nat) : Prop := i%256=199

def MSource (b d : Nat) : Prop :=
  P53M32.Source b d ∧
  b%Nat.gcd d 2048≠1075%Nat.gcd d 2048 ∧
  b%Nat.gcd d 256≠199%Nat.gcd d 256

instance (b d : Nat) : Decidable (MSource b d) := by
  unfold MSource
  infer_instance

/-- A pointwise M32 leaf paid from Exterior, never from P53M32.Outside. -/
theorem payM32 (ext : Exterior) (b d t : Nat) (hs : MSource b d) :
    Transfer (b+d*t) := by
  rcases hs with ⟨⟨safe,n3,_,_,n341⟩,n1075,n199⟩
  have ok := P53Three.affineSafe b d t safe
  by_cases direct : Base0Direct27.Direct (b+d*t)
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed (b+d*t)
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  exact ext _ (P53Three.uOfSafe ok direct fav)
    (P53Three.affineAvoid n3) (P53Three.affineAvoid n341)
    (P53Three.affineAvoid n1075) (P53Three.affineAvoid n199)

theorem ordinaryEdge (t : Nat) : Four.Edge (99+128*t) (199+256*t) :=
  Four.actualCrossing t

theorem ordinaryContraction (t : Nat) :
    4096*Four.rank (99+128*t)<729*Four.rank (199+256*t) :=
  Four.contraction (ordinaryEdge t)

end P53E199
