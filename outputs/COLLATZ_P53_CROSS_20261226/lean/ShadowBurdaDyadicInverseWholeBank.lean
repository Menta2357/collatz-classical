import ShadowBurdaDyadicInverseNetFamilies
namespace ShadowBurdaDyadicInverseWholeBank
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open ShadowBurdaGenericGroup ShadowBurdaGenericCheck ShadowBurdaDyadicAdjacent
open ShadowBurdaThreeBank (Bank banks)
set_option maxHeartbeats 5000000
def validRaw (b : Bank) : Bool :=
  b.entries.all (fun e => validEntry b.shape e 11) && b.pairs.all (valid b.shape)
theorem allOK : banks.all validRaw=true := by decide +kernel
def Paid (j : Nat) : Prop :=
  ∃ b : Bank, b∈banks ∧ ∃ e : Entry, e∈b.entries ∧
    ∃ r : PairRow, r∈b.pairs ∧ ∃ t s : Nat, j=e.root.at t ∧ e.base.at t=r.root.at s
theorem sound (j : Nat) (P : Paid j) : Converges (X j) ↔ Converges (Y j) := by
  obtain ⟨b,bm,e,em,r,rm,t,s,rfl,E⟩ := P
  have H := List.all_eq_true.mp allOK b bm
  simp only [validRaw,Bool.and_eq_true] at H
  exact ShadowBurdaDyadicInverseBankV2.pairEquiv b.shape e 11
    (List.all_eq_true.mp H.1 e em) t r (List.all_eq_true.mp H.2 r rm) s E
theorem transfer (r : Row) (rm : r∈entries) (t p h c : Nat)
    (E : r.e.base.at t+1=2^r.sep*(2*p)) (ent : p+1=2^h*c)
    (hh : 13≤h) (ph : (3^h*c)%4=1)
    (pay : Paid (ShadowBurdaAdjacentInverseWallV2.target h c)) : Transfer (r.e.root.at t) :=
  ShadowBurdaDyadicInverseBankV2.transfer r rm t p h c E ent hh ph (sound _ pay)
end ShadowBurdaDyadicInverseWholeBank
