import Nine1175Q64Gap4

namespace Nine1175Q128Gap3
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock

def k (n : Nat) := 3982143606432+4398046511104*n
def s (n : Nat) := 42025668209138259043290601675+46414911593207409957773770752*n
def center (n : Nat) := 12621936452643865245805189709+13940196302629111483747270656*n

theorem upperCut (n : Nat) :
    Converges (19683*s n-1) → Converges (center n) := by
  let src : Prog :=
    ⟨19683*42025668209138259043290601675-1,19683*46414911593207409957773770752⟩
  let dst : Prog := ⟨12621936452643865245805189709,13940196302629111483747270656⟩
  have H := shift_meet src 16 dst 0 (by decide +kernel) n
  change Converges (src.at n) → Converges (dst.at n) at H
  rw [show src.at n=19683*s n-1 by dsimp [src,Prog.at,s]; omega,
      show dst.at n=center n by rfl] at H
  exact H

theorem lowerCut (n : Nat) :
    Converges (center n+3) → Converges (s n) := by
  let src : Prog := ⟨12621936452643865245805189712,13940196302629111483747270656⟩
  let dst : Prog := ⟨42025668209138259043290601675,46414911593207409957773770752⟩
  have H := shift_meet src 0 dst 16 (by decide +kernel) n
  rw [show src.at n=center n+3 by dsimp [src,Prog.at,center]; omega,
      show dst.at n=s n by rfl] at H
  exact H

theorem gap (n : Nat) :
    Converges (center n) → Converges (center n+3) := by
  let src : Prog := ⟨12621936452643865245805189709,13940196302629111483747270656⟩
  let dst : Prog := ⟨12621936452643865245805189712,13940196302629111483747270656⟩
  have H := shift_meet src 17 dst 17 (by decide +kernel) n
  rw [show src.at n=center n by rfl,
      show dst.at n=center n+3 by dsimp [dst,Prog.at,center]; omega] at H
  exact H

theorem qShape (n : Nat) : Nine1175Fast.q (k n)=128*s n := by
  dsimp [Nine1175Fast.q,Shadow1175InverseNineV2.q,k,s]
  omega

theorem samplePay (n : Nat) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w (k n))) := by
  have pos : 0<s n := by dsimp [s]; omega
  apply Nine1175Q64Gap4.payFromCut (k n) 7 (s n) pos (qShape n)
  exact fun H => lowerCut n (gap n (upperCut n H))

theorem kResidue (n : Nat) : k n%65536=20128 := by dsimp [k]; omega

theorem wResidue (n : Nat) : Nine1175Fast.w (k n)%65536=59910 := by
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

theorem qPhase (n : Nat) : Nine1175Fast.q (k n)%256=128 := by
  rw [qShape]
  dsimp [s]
  omega

end Nine1175Q128Gap3
