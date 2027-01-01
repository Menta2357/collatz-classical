import Entrada545875Wide
namespace Entrada545875Wide
open CollatzCharacterBridge.CoberturaInverted
open P53Balance (newRank NewDown)

def Extra (i : Nat) : Prop := ∃ t : Nat, i=6485132727379+17832200896512*t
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
        obtain ⟨t,rfl⟩ := e
        exact finishWide t ind
      · exact ext i hp e
    intro i p
    exact all _ _ rfl p

theorem extra_pending {i : Nat} (h : Extra i) : Salida545875.Pending i := by
  obtain ⟨t,rfl⟩ := h
  have p := Salida545875.activeA (1030784 + 2834352*t)
  have h : Salida545875.a (1030784+2834352*t)=6485132727379+17832200896512*t := by
    unfold Salida545875.a
    omega
  rwa [h] at p
#print axioms candidate_iff
#print axioms extra_pending
end Entrada545875Wide
