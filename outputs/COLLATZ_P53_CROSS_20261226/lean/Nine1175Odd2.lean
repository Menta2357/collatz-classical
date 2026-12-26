import Nine1175OddAll

namespace Nine1175OddAll
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock

def k2 (n : Nat) := 10382790+134217728*n
def s2 (n : Nat) := 7012805106153686031623131+90654124205483222573776896*n
def t2 (n : Nat) := 624064321580326796515291+8067243230688143219761152*n
def be (n : Nat) := 277361920702367465117907+3585441435861396986560512*n
def bb (n : Nat) := 49364462937506318864979+638131544614980078906888*n
def ub (n : Nat) := 222140083218778434892407+2871591950767410355080996*n

theorem edge (n : Nat) : VariableK16.Edge 2 (s2 n) (t2 n) := by
  refine ⟨by decide, ⟨be n,?_,?_,?_⟩⟩
  · dsimp [be]; omega
  · rw [show (4:Nat)^2=16 by decide]; dsimp [s2,be]; omega
  · rw [show (3:Nat)^2=9 by decide]; dsimp [t2,be]; omega

theorem base (n : Nat) : OddK16.OddBase 1 0 (t2 n) := by
  refine ⟨by decide, ⟨bb n,ub n,?_,?_,?_,?_⟩⟩
  · dsimp [bb]; omega
  · rw [show (4:Nat)^1=4 by decide]; dsimp [t2,bb]; omega
  · rw [show (3:Nat)^(1+1)=9 by decide,show (2:Nat)^(0+1)=2 by decide]
    dsimp [bb,ub]; omega
  · rw [show (3:Nat)^0=1 by decide]; dsimp [ub]; omega

theorem sampleGuard (n : Nat) : GuardOdd (k2 n) := by
  have d : OddK16.Derives 1 0 [2] (s2 n) :=
    OddK16.Derives.next (edge n) (OddK16.Derives.base (base n))
  refine ⟨s2 n,1,0,[2],?_,?_,d⟩
  · dsimp [Nine1175Fast.q,Shadow1175InverseNineV2.q,k2,s2]; omega
  · dsimp [s2]; omega

theorem samplePay (n : Nat) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w (k2 n))) :=
  pay (k2 n) (sampleGuard n)

end Nine1175OddAll
