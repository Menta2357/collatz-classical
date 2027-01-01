import Nine1175Merge

namespace Nine1175Merge
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock

def k (n : Nat) := 164294+1048576*n
def s (n : Nat) := 110968669336386546884059+708235345355337676357632*n
def t (n : Nat) := 13166692699581020943763+84033783653001491872512*n
def b (n : Nat) := 17555590266108027925017+112045044870668655830016*n
def u (n : Nat) := 51432393357738363061+328256967394537077627*n

theorem edge (n : Nat) : VariableK16.Edge 1 (s n) (t n) := by
  refine ⟨by decide, ⟨b n,?_,?_,?_⟩⟩
  · dsimp [b]; omega
  · rw [show (4:Nat)^1=4 by decide]; dsimp [s,b]; omega
  · rw [show (3:Nat)^1=3 by decide]; dsimp [t,b]; omega

theorem base (n : Nat) : MergeK16.Ends .merge (t n) := by
  refine ⟨u n,?_⟩
  dsimp [t,u]
  omega

theorem sampleGuard (n : Nat) : GuardMerge (k n) := by
  have d : MergeK16.Derives .merge [MixedK16.Move.even 1 (by decide)] (s n) :=
    MergeK16.Derives.next (edge n) (MergeK16.Derives.stop (base n))
  refine ⟨s n,[MixedK16.Move.even 1 (by decide)],?_,?_,d⟩
  · dsimp [Nine1175Fast.q,Shadow1175InverseNineV2.q,k,s]; omega
  · dsimp [s]; omega

theorem samplePay (n : Nat) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w (k n))) :=
  pay (k n) (sampleGuard n)

end Nine1175Merge
