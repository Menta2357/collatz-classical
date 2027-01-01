import P53ThreeSafePay
import P53ThreeRestore

namespace P53M32

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (U)

set_option maxHeartbeats 3000000

/-- Only the 3 modulo 32 family is removed from U. -/
def V (i : Nat) : Prop := U i ∧ i % 32 ≠ 3

def Outside : Prop := ∀ i, V i → Transfer i

/-- The ten routes even avoid these three other sectors. -/
def Spare (i : Nat) : Prop := i%256≠39 ∧ i%256≠217 ∧ i%2048≠341

def Leaves : Prop := ∀ i, V i → Spare i → Transfer i

theorem restrict (ext : Outside) : Leaves := fun i hi _ => ext i hi

/-- Sufficient modular obligations at every parameter of an affine source. -/
def Source (b d : Nat) : Prop :=
  P53Three.AffineSafe b d ∧
  b%Nat.gcd d 32 ≠ 3%Nat.gcd d 32 ∧
  b%Nat.gcd d 256 ≠ 39%Nat.gcd d 256 ∧
  b%Nat.gcd d 256 ≠ 217%Nat.gcd d 256 ∧
  b%Nat.gcd d 2048 ≠ 341%Nat.gcd d 2048

instance (b d : Nat) : Decidable (Source b d) := by
  unfold Source P53Three.AffineSafe
  infer_instance

/-- Use a certified terminal when available, otherwise ask only for a
    transfer at this source in the strictly restricted exterior. -/
theorem pay (leaves : Leaves) (b d t : Nat) (hs : Source b d) :
    Transfer (b+d*t) := by
  rcases hs with ⟨safe,n3,n39,n217,n341⟩
  have ok := P53Three.affineSafe b d t safe
  by_cases direct : Base0Direct27.Direct (b+d*t)
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed (b+d*t)
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  exact leaves _ ⟨P53Three.uOfSafe ok direct fav, P53Three.affineAvoid n3⟩
    ⟨P53Three.affineAvoid n39, P53Three.affineAvoid n217, P53Three.affineAvoid n341⟩

theorem ternary {i : Nat} (hu : U i) : i%3≠2 := by
  have prior : CollatzResidualBase0Rank0A11Favorable.PriorAdmitted i := hu.1.1.1.1
  have el : Eligible0 i := prior.2.1
  intro eq
  apply el.1
  omega

end P53M32
