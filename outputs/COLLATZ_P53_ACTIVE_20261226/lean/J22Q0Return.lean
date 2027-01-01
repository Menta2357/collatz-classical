import J22Rest28W354Union91429
import J22Q3Return
namespace J22Q0Return
open CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock Phase85Unweighted
def GoodQ (q : Nat) := ∃ s n d : Nat, q=104+256*s ∧ 3+9*s=4^n*d ∧ (3^n*d)%16=2
theorem bridge (q : Nat) (hq : GoodQ q) : Converges (9*q+2) → Converges q := by
  obtain ⟨s,n,d,rfl,e,ok⟩ := hq
  have f := Q167.descend n d ok
  rw [←e] at f
  have l := shift_meet ⟨938,2304⟩ 8 ⟨11,27⟩ 0 (by decide +kernel) s
  have r := shift_meet ⟨4,9⟩ 0 ⟨104,256⟩ 8 (by decide +kernel) s
  dsimp [Prog.at] at l r
  rw [show 2+3*(3+9*s)=11+27*s by omega,show 1+(3+9*s)=4+9*s by omega] at f
  rw [show 9*(104+256*s)+2=938+2304*s by omega]
  exact fun h => r (f (l h))

theorem adaptive (h u m q : Nat) (eq : u+1=2^h*m) (ok : 3^h*m=4*q+1) (hq : GoodQ q) :
    Converges (3*u+2) → Converges u :=
  J22Q3Return.adaptiveFromBridge h u m q eq ok (bridge q hq)
end J22Q0Return
