import Nine1175EvenCore
import OddK16

namespace Nine1175Odd1
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000

def k (n : Nat) := 17301958+33554432*n
def s (n : Nat) := 11686190094987686694854107+22663531051370805643444224*n
def t (n : Nat) := 1386593844278324153735131+2689081076896047739920384*n
def be (n : Nat) := 1848791792371098871646841+3585441435861396986560512*n
def bb (n : Nat) := 109681739635297125441939+212710514871660026302296*n
def ub (n : Nat) := 493567828358837064488727+957197316922470118360332*n

theorem edge (n : Nat) : VariableK16.Edge 1 (s n) (t n) := by
  refine ⟨by decide, ⟨be n, ?_, ?_, ?_⟩⟩
  · dsimp [be]; omega
  · rw [show (4:Nat)^1=4 by decide]; dsimp [s,be]; omega
  · rw [show (3:Nat)^1=3 by decide]; dsimp [t,be]; omega

theorem base (n : Nat) : OddK16.OddBase 1 0 (t n) := by
  refine ⟨by decide, ⟨bb n,ub n,?_,?_,?_,?_⟩⟩
  · dsimp [bb]; omega
  · rw [show (4:Nat)^1=4 by decide]; dsimp [t,bb]; omega
  · rw [show (3:Nat)^(1+1)=9 by decide,show (2:Nat)^(0+1)=2 by decide]
    dsimp [bb,ub]; omega
  · rw [show (3:Nat)^0=1 by decide]; dsimp [ub]; omega

theorem derives (n : Nat) : OddK16.Derives 1 0 [1] (s n) :=
  OddK16.Derives.next (edge n) (OddK16.Derives.base (base n))

theorem equation (n : Nat) : Nine1175Fast.q (k n)=2*s n := by
  dsimp [Nine1175Fast.q,Shadow1175InverseNineV2.q,k,s]
  omega

theorem oddS (n : Nat) : s n%2=1 := by dsimp [s]; omega

theorem pay (n : Nat) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w (k n))) := by
  have pos : 0<s n := by dsimp [s]; omega
  have H := Nine1175Even.terminalEven (s n) pos (OddK16.sound (derives n))
  apply Shadow1175InverseNineV2.transferOfTerminal (k n)
  change Converges (9*Nine1175Fast.q (k n)-1) → Converges (Nine1175Fast.q (k n))
  rw [equation]
  exact H

end Nine1175Odd1
