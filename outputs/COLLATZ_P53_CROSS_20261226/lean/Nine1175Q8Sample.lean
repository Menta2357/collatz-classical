import Nine1175Q8H3

namespace Nine1175Q8H3
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock

def k (n : Nat) := 156584+524288*n
def s (n : Nat) := 26440283991189290595241+88529418169417209544704*n
def v (n : Nat) := 1652517749449330662202+5533088635588575596544*n
def r (n : Nat) := 133853937705395783638407+448180179482674623320064*n
def u (n : Nat) := 403446716174152993+1350851717672992089*n

theorem physicalMeet (w : Nat) : Nine1175Q4Port.Meet (45993+65536*w) := by
  have A := meet_sound ⟨1241810,1769472⟩ 16 ⟨13814,19683⟩ 0 (by decide +kernel) w
  have B := meet_sound ⟨45993,65536⟩ 16 ⟨13814,19683⟩ 0 (by decide +kernel) w
  dsimp [Prog.at] at A B
  refine ⟨16,?_⟩
  rw [show 27*(45993+65536*w)-1=1241810+1769472*w by omega]
  exact A.trans B.symm

theorem sampleGuard (n : Nat) : IndexGuard (k n) := by
  have se : s n=9+16*v n := by dsimp [s,v]; omega
  have ue : s n=45993+65536*u n := by dsimp [s,u]; omega
  have rg : ReverseQ64.GoodQ (182+324*v n) := by
    refine ⟨r n,0,1+3*r n,?_,?_,?_⟩
    · dsimp [r,v]; omega
    · simp only [Nat.pow_zero,Nat.one_mul]
    · unfold ReverseQ64.Terminal
      have mod22 : (1+3*r n)%64=22 := by dsimp [r]; omega
      omega
  refine ⟨s n,?_,⟨v n,se,rg,?_⟩⟩
  · dsimp [Nine1175Fast.q,Shadow1175InverseNineV2.q,k,s]; omega
  · rw [ue]; exact physicalMeet (u n)

theorem samplePay (n : Nat) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w (k n))) :=
  pay (k n) (sampleGuard n)

end Nine1175Q8H3
