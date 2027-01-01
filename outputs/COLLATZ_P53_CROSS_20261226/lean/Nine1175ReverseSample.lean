import Nine1175Reverse

namespace Nine1175Reverse
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock

def k9 (t : Nat) := 677298371+17179869184*t
def b9 (t : Nat) := 5235269556135399965899+132794127254125814317056*t
def s9 (t : Nat) := 51522905336706538764395009+1306893403371479201601306624*t
def d9 (t : Nat) := 201261348971509917048418+5105052356919840631255104*t

theorem b9Mod (t : Nat) : b9 t%32768=17611 := by dsimp [b9]; omega
theorem d9Mod (t : Nat) : d9 t%64=34 := by dsimp [d9]; omega

theorem sample9Guard (t : Nat) : Guard (k9 t) := by
  refine ⟨9,b9 t,s9 t,4,d9 t,by decide,by decide,?_,?_,?_,?_,?_⟩
  · dsimp [b9]; omega
  · rw [show (4:Nat)^9=262144 by decide]
    dsimp [Nine1175Fast.q,Shadow1175InverseNineV2.q,k9,b9]
    omega
  · rw [show (3:Nat)^9=19683 by decide]
    dsimp [b9,s9]
    omega
  · rw [show (4:Nat)^4=256 by decide]
    dsimp [s9,d9]
    omega
  · have e : (3^4*d9 t)%64=2 := by
      rw [show (3:Nat)^4=81 by decide]
      dsimp [d9]
      omega
    unfold ReverseQ64.Terminal
    exact Or.inl e

theorem sample9All (t : Nat) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w (k9 t))) ∧
    ¬Nine1175Table.New (k9 t) ∧ ¬Nine1175Table.Old37 (k9 t) ∧
    ¬Shadow1175InverseNineV2.Guard (k9 t) ∧
    ¬Shadow1175DifferenceFourSelectorV2.Guard (Nine1175Fast.w (k9 t)) ∧
    (∀ v, k9 t≠Nine1175H8.k v) :=
  cylinder (k9 t) (sample9Guard t)

end Nine1175Reverse
