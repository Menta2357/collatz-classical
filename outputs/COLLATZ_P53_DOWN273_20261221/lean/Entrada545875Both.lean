import Entrada545875WideCandidate
import Entrada545875Sibling
namespace Entrada545875Both
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank NewDown)

def Extra (i : Nat) : Prop :=
  Entrada545875Wide.Extra i ∨ ∃ t : Nat, i=12429199692883+17832200896512*t ∧ t%9≠1
def Exterior : Prop := ∀ i : Nat, Salida545875.Pending i → ¬Extra i → Transfer i

theorem candidate_iff : CollatzResidualBase0Rank0P53Phase1107Net56.Remaining0 ↔ Exterior := by
  constructor
  · intro h i hp _
    exact Salida545875.scope.mp h i hp
  · intro ext
    apply Salida545875.scope.mpr
    have all : ∀ n : Nat, ∀ i : Nat, newRank i=n → Salida545875.Pending i → Transfer i := by
      intro n
      refine Nat.strongRecOn n ?_
      intro n ih i hR hp
      by_cases e : Extra i
      · have ind : Salida545875.Restricted i := by
          intro j jp jd
          have low : newRank j<n := by unfold NewDown at jd; omega
          exact ih _ low _ rfl jp
        rcases e with ⟨t,rfl⟩ | ⟨t,rfl,guard⟩
        · exact Entrada545875Wide.finishWide t ind
        · exact Entrada545875Sibling.finishSibling t guard ind
      · exact ext i hp e
    intro i p
    exact all _ _ rfl p
theorem extra_pending {i : Nat} (h : Extra i) : Salida545875.Pending i := by
  rcases h with p | ⟨t,rfl,_⟩
  · exact Entrada545875Wide.extra_pending p
  · have p := Salida545875.activeA (1975568 + 2834352*t)
    have h : Salida545875.a (1975568+2834352*t)=12429199692883+17832200896512*t := by
      unfold Salida545875.a
      omega
    rwa [h] at p
theorem disjoint (s t : Nat) : 6485132727379+17832200896512*s ≠ 12429199692883+17832200896512*t := by omega
#print axioms candidate_iff
#print axioms extra_pending
#print axioms disjoint
end Entrada545875Both
