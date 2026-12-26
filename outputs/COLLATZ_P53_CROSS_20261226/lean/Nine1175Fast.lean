import Nine1175Prefix

namespace Nine1175Fast
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def k9 (t : Nat) := 25084099+134217728*t
def b9 (t : Nat) := 193890945779793489751+1037454119172857924352*t

theorem highCylinder (k h b : Nat) (hh : 9≤h)
    (eq : 3*q k+1=2*(1+4^h*b))
    (phase : (3^h*b)%256=37) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (w k)) ∧
    ¬Shadow1175InverseNineV2.Guard k ∧
    ¬Shadow1175DifferenceFourSelectorV2.Guard (w k) :=
  ⟨transferHigh k h b hh eq phase,
   outsideNine16 k h b hh eq,
   outsideFour16 k h b hh eq⟩

theorem oddCofactor (h b : Nat) (phase : (3^h*b)%256=37) : b%2=1 := by
  have pm : (3^h*b)%2=1 := by omega
  by_cases hb : b%2=1
  · exact hb
  · have even : b%2=0 := by omega
    have be : b=2*(b/2) := by omega
    rw [be,show 3^h*(2*(b/2))=2*(3^h*(b/2)) by ac_rfl] at pm
    omega

theorem outsideH8 (k h b : Nat) (hh : 9≤h)
    (eq : 3*q k+1=2*(1+4^h*b)) (t : Nat) : k≠Nine1175H8.k t := by
  obtain ⟨u,qu⟩ := normalIndex k h b hh eq
  intro same
  have highMod : q k%524288=174763 := by rw [qu]; omega
  have lowMod : q (Nine1175H8.k t)%524288=43691 := by
    dsimp [q,Shadow1175InverseNineV2.q,Nine1175H8.k]
    omega
  rw [same] at highMod
  omega

theorem sample9All (t : Nat) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (w (k9 t))) ∧
    ¬Shadow1175InverseNineV2.Guard (k9 t) ∧
    ¬Shadow1175DifferenceFourSelectorV2.Guard (w (k9 t)) := by
  have eq : 3*q (k9 t)+1=2*(1+4^9*b9 t) := by
    rw [show (4:Nat)^9=262144 by decide]
    dsimp [q,Shadow1175InverseNineV2.q,k9,b9]
    omega
  have phase : (3^9*b9 t)%256=37 := by
    rw [show (3:Nat)^9=19683 by decide]
    dsimp [b9]
    omega
  exact highCylinder (k9 t) 9 (b9 t) (by decide) eq phase

end Nine1175Fast
