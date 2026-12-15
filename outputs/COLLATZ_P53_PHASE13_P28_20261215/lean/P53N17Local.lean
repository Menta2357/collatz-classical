import P53_341_Families

namespace P53N17

open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (IH U Down)
open P53Flex (AffineFlex FlexSafe)

set_option maxHeartbeats 3000000

/-- Only the original rank is used. Even the whole 341 sector and the
    independently handled 3 mod 32 family are absent from recursive calls. -/
def Local (i : Nat) : Prop :=
  ∀ j, U j → j%32 ≠ 3 → j%2048 ≠ 341 → Down i j → Transfer j

theorem ofIH {i : Nat} (ih : IH i) : Local i := fun j uj _ _ d => ih j uj d

def Allowed (b d : Nat) : Prop :=
  AffineFlex b d ∧
  b%Nat.gcd d 32 ≠ 3%Nat.gcd d 32 ∧
  b%Nat.gcd d 2048 ≠ 341%Nat.gcd d 2048

instance (b d : Nat) : Decidable (Allowed b d) := by
  unfold Allowed
  infer_instance

/-- The cutoffs apply to every physical source, even if a direct theorem
    makes the inductive call unnecessary. -/
theorem pay {i di : Nat} (t : Nat) (ih : Local (i+di*t)) (b db : Nat)
    (ok : Allowed b db)
    (h0 : 4096*(2*b+1)<729*(2*i+1)) (h1 : 4096*db≤729*di) :
    Transfer (b+db*t) := by
  rcases ok with ⟨safe,n3,n341⟩
  have hf : FlexSafe (b+db*t) := P53Flex.affineFlex b db t safe
  have down : Down (i+di*t) (b+db*t) :=
    P53Three.oldBound i di b db 1 1 t (P53Three.lowerOne _)
      (Nat.le_of_eq (P53Flex.weightOne hf)) h0 h1
  by_cases ng : Fusion701Pruned.NeighborGuard (b+db*t)
  · exact P53Flex.neighborTransfer ng
  by_cases direct : Base0Direct27.Direct (b+db*t)
  · exact Base0Direct27.transfer _ direct
  by_cases fav : CollatzResidualBase0Rank0A11Favorable.Removed (b+db*t)
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved fav
  exact ih _ (P53Flex.uOfFlex hf ng direct fav) (P53Three.affineAvoid n3)
    (P53Three.affineAvoid n341) down

end P53N17
