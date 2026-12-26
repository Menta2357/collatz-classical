import Nine1175DisjointV2

namespace Nine1175Table
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock

def k5 (t : Nat) := 8306883+134217728*t
def b5 (t : Nat) := 64209180883186249207+1037454119172857924352*t

theorem b5Mod (t : Nat) : b5 t%256=247 := by
  dsimp [b5]
  omega

theorem sample5New (t : Nat) : New (k5 t) := by
  have eq : 3*Nine1175Fast.q (k5 t)+1=2*(1+4^9*b5 t) := by
    rw [show (4:Nat)^9=262144 by decide]
    dsimp [Nine1175Fast.q,Shadow1175InverseNineV2.q,k5,b5]
    omega
  have pe : (3^9*b5 t)%256=5 := by
    rw [show (3:Nat)^9=19683 by decide]
    dsimp [b5]
    omega
  refine ⟨9,b5 t,by decide,eq,?_⟩
  rw [pe]
  unfold Phase
  decide

theorem sample5All (t : Nat) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w (k5 t))) ∧
    ¬Shadow1175InverseNineV2.Guard (k5 t) ∧
    ¬Shadow1175DifferenceFourSelectorV2.Guard (Nine1175Fast.w (k5 t)) ∧
    ¬Old37 (k5 t) ∧ (∀ s, k5 t≠Nine1175H8.k s) := by
  obtain ⟨h,b,hh,eq,phase⟩ := sample5New t
  obtain ⟨pay,na,nb⟩ := cylinder (k5 t) h b hh eq phase
  exact ⟨pay,na,nb,disjoint37 (k5 t) (sample5New t),freshH8 (k5 t) (sample5New t)⟩

end Nine1175Table
