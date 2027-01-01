import Phase85UnweightedChains
namespace GapSmallTemplates
open Phase85Unweighted
open TerrasClock (orbit orbit_add)

theorem adjacent (t : Nat) : orbit (4+8*t) 3=orbit (5+8*t) 3 := by
  exact meet_sound ⟨4,8⟩ 3 ⟨5,8⟩ 3 (by decide +kernel) t

theorem gapFive32 (t : Nat) : orbit (16+32*t) 5=orbit (21+32*t) 5 := by
  exact meet_sound ⟨16,32⟩ 5 ⟨21,32⟩ 5 (by decide +kernel) t

theorem gapFive64 (t : Nat) : orbit (8+64*t) 6=orbit (13+64*t) 6 := by
  exact meet_sound ⟨8,64⟩ 6 ⟨13,64⟩ 6 (by decide +kernel) t

def smallBase (t : Nat) := 3322221047796413+7808611824626688*t
def five (t : Nat) := 2102343006808664+4941387170271576*t

theorem frontier (t : Nat) :
    orbit (9*smallBase t-52) 7=five t ∧ orbit (smallBase t) 7=five t+5 := by
  constructor
  · have h := meet_sound ⟨29899989430167665,70277506421640192⟩ 7
      ⟨2102343006808664,4941387170271576⟩ 0 (by decide +kernel) t
    change orbit (29899989430167665+70277506421640192*t) 7=five t at h
    have eq : 9*smallBase t-52=29899989430167665+70277506421640192*t := by unfold smallBase; omega
    rwa [eq]
  · have h := meet_sound ⟨3322221047796413,7808611824626688⟩ 7
      ⟨2102343006808669,4941387170271576⟩ 0 (by decide +kernel) t
    change orbit (smallBase t) 7=2102343006808669+4941387170271576*t at h
    rwa [show 2102343006808669+4941387170271576*t=five t+5 by unfold five; omega] at h

theorem secondExit (t : Nat) : orbit (9*smallBase (2+8*t)-52) 13=orbit (smallBase (2+8*t)) 13 := by
  rw [show (13:Nat)=7+6 by decide,orbit_add,orbit_add,(frontier _).1,(frontier _).2]
  let q : Nat := 187267458552372+617673396283947*t
  have e : five (2+8*t)=8+64*q := by unfold five q; omega
  rw [e,show 8+64*q+5=13+64*q by omega]
  exact gapFive64 q

#print axioms adjacent
#print axioms gapFive32
#print axioms gapFive64
#print axioms frontier
#print axioms secondExit
end GapSmallTemplates
