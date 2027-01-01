import Nine1175ChainFinish

namespace Nine1175Q32Gap4
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock

def k (n : Nat) := 4141516928+4294967296*n
def s (n : Nat) := 174830476764598215985471267+181308248410966445147553792*n
def center (n : Nat) := 46674103110861364545925984+48403459384128859318566912*n

theorem upperCut (n : Nat) :
    Converges (2187*s n-1) → Converges (center n) := by
  let src : Prog :=
    ⟨2187*174830476764598215985471267-1,2187*181308248410966445147553792⟩
  let dst : Prog := ⟨46674103110861364545925984,48403459384128859318566912⟩
  have H := shift_meet src 13 dst 0 (by decide +kernel) n
  change Converges (src.at n) → Converges (dst.at n) at H
  rw [show src.at n=2187*s n-1 by dsimp [src,Prog.at,s]; omega,
      show dst.at n=center n by rfl] at H
  exact H

theorem lowerCut (n : Nat) :
    Converges (center n+4) → Converges (s n) := by
  let src : Prog := ⟨46674103110861364545925988,48403459384128859318566912⟩
  let dst : Prog := ⟨174830476764598215985471267,181308248410966445147553792⟩
  have H := shift_meet src 0 dst 13 (by decide +kernel) n
  rw [show src.at n=center n+4 by dsimp [src,Prog.at,center]; omega,
      show dst.at n=s n by rfl] at H
  exact H

theorem gap (n : Nat) :
    Converges (center n) → Converges (center n+4) := by
  let src : Prog := ⟨46674103110861364545925984,48403459384128859318566912⟩
  let dst : Prog := ⟨46674103110861364545925988,48403459384128859318566912⟩
  have H := shift_meet src 14 dst 14 (by decide +kernel) n
  rw [show src.at n=center n by rfl,
      show dst.at n=center n+4 by dsimp [dst,Prog.at,center]; omega] at H
  exact H

theorem qShape (n : Nat) : Nine1175Fast.q (k n)=32*s n := by
  dsimp [Nine1175Fast.q,Shadow1175InverseNineV2.q,k,s]
  omega

theorem samplePay (n : Nat) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w (k n))) := by
  apply Shadow1175InverseNineV2.transferOfTerminal (k n)
  change Converges (9*Nine1175Fast.q (k n)-1) → Converges (Nine1175Fast.q (k n))
  rw [qShape]
  intro H
  have pos : 0<9*s n := by dsimp [s]; omega
  have norm := Nine1175Chain.normalize 5 (9*s n) pos
  change Converges (32*(9*s n)-1) → Converges (243*(9*s n)-1) at norm
  rw [show 32*(9*s n)-1=9*(32*s n)-1 by omega,
      show 243*(9*s n)-1=2187*s n-1 by omega] at norm
  exact Nine1175Chain.evenRun 5 (s n) (lowerCut n (gap n (upperCut n (norm H))))

theorem kResidue (n : Nat) : k n%65536=34944 := by dsimp [k]; omega

theorem wResidue (n : Nat) : Nine1175Fast.w (k n)%65536=34822 := by
  dsimp [Nine1175Fast.w,Shadow1175InverseNineV2.w,k]
  omega

theorem outsideNine16 (n : Nat) : ¬Shadow1175InverseNineV2.Guard (k n) := by
  unfold Shadow1175InverseNineV2.Guard
  rw [kResidue]
  decide +kernel

theorem outsideFour16 (n : Nat) :
    ¬Shadow1175DifferenceFourSelectorV2.Guard (Nine1175Fast.w (k n)) := by
  unfold Shadow1175DifferenceFourSelectorV2.Guard
  rw [wResidue]
  decide +kernel

theorem qPhase (n : Nat) : Nine1175Fast.q (k n)%64=32 := by
  rw [qShape]
  dsimp [s]
  omega

end Nine1175Q32Gap4
