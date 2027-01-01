import Nine1175Q4Port

namespace Nine1175Q4Port
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock

def k (n : Nat) := 147844+262144*n
def u (n : Nat) := 761855422657212730+1350851717672992089*n
def s (n : Nat) := 49928956979263093476017+88529418169417209544704*n

theorem sShape (n : Nat) : s n=2737+65536*u n := by dsimp [s,u]; omega

theorem physicalMeet (v : Nat) : Meet (2737+65536*v) := by
  have A := meet_sound ⟨73898,1769472⟩ 16 ⟨92,2187⟩ 0 (by decide +kernel) v
  have B := meet_sound ⟨2737,65536⟩ 16 ⟨92,2187⟩ 0 (by decide +kernel) v
  dsimp [Prog.at] at A B
  refine ⟨16,?_⟩
  rw [show 27*(2737+65536*v)-1=73898+1769472*v by omega]
  exact A.trans B.symm

theorem sampleGuard (n : Nat) : Guard (k n) := by
  refine ⟨s n,?_,?_,?_⟩
  · dsimp [Nine1175Fast.q,Shadow1175InverseNineV2.q,k,s]; omega
  · dsimp [s]; omega
  · rw [sShape]; exact physicalMeet (u n)

theorem samplePay (n : Nat) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w (k n))) :=
  pay (k n) (sampleGuard n)

end Nine1175Q4Port
