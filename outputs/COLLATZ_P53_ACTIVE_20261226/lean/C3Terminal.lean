import Q19All
namespace C3Terminal
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open QAutomaton
set_option maxHeartbeats 400000

def End (c : Nat) := ∃ a bs, 3*c=4*a+1 ∧ Tracks ⟨2,2⟩ a (9*a+2) bs ∧ run ⟨2,2⟩ bs=hit

theorem terminal {v : Nat} (e : End (v+1)) : Converges v → Converges (27*v+26) := by
  obtain ⟨a,bs,eq,track,hitword⟩ := e
  have p : v%4=2 := by omega
  let k := v/4
  have l := shift_meet ⟨2,4⟩ 2 ⟨2,3⟩ 0 (by decide +kernel) k
  have r := shift_meet ⟨20,27⟩ 0 ⟨80,108⟩ 2 (by decide +kernel) k
  dsimp only [Prog.at] at l r
  rw [show 2+4*k=v by unfold k;omega,show 2+3*k=a by unfold k;omega] at l
  rw [show 20+27*k=9*a+2 by unfold k;omega,show 80+108*k=27*v+26 by unfold k;omega] at r
  have rel : Rel ⟨2,2⟩ a (9*a+2) := by change ((9*a+2 : Nat):Int)=3^2*(a:Int)+2;omega
  have h := meet rel track hitword
  exact fun hv => r ((converges_shift (9*a+2) bs.length).mp (h ▸ (converges_shift a bs.length).mpr (l hv)))
end C3Terminal
