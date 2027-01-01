import Nine1175ChainFinish

namespace Nine1175Q64Gap4
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock

def k (n : Nat) := 1583677280+8589934592*n
def s (n : Nat) := 33426768350535335117195873+181308248410966445147553792*n
def center (n : Nat) := 26771609759260538782217056+145210378152386577955700736*n

theorem upperCut (n : Nat) :
    Converges (6561*s n-1) → Converges (center n) := by
  let src : Prog :=
    ⟨6561*33426768350535335117195873-1,6561*181308248410966445147553792⟩
  let dst : Prog := ⟨26771609759260538782217056,145210378152386577955700736⟩
  have H := shift_meet src 13 dst 0 (by decide +kernel) n
  change Converges (src.at n) → Converges (dst.at n) at H
  rw [show src.at n=6561*s n-1 by dsimp [src,Prog.at,s]; omega,
      show dst.at n=center n by rfl] at H
  exact H

theorem lowerCut (n : Nat) :
    Converges (center n+4) → Converges (s n) := by
  let src : Prog := ⟨26771609759260538782217060,145210378152386577955700736⟩
  let dst : Prog := ⟨33426768350535335117195873,181308248410966445147553792⟩
  have H := shift_meet src 0 dst 13 (by decide +kernel) n
  rw [show src.at n=center n+4 by dsimp [src,Prog.at,center]; omega,
      show dst.at n=s n by rfl] at H
  exact H

theorem gap (n : Nat) :
    Converges (center n) → Converges (center n+4) := by
  let src : Prog := ⟨26771609759260538782217056,145210378152386577955700736⟩
  let dst : Prog := ⟨26771609759260538782217060,145210378152386577955700736⟩
  have H := shift_meet src 14 dst 14 (by decide +kernel) n
  rw [show src.at n=center n by rfl,
      show dst.at n=center n+4 by dsimp [dst,Prog.at,center]; omega] at H
  exact H

theorem qShape (n : Nat) : Nine1175Fast.q (k n)=64*s n := by
  dsimp [Nine1175Fast.q,Shadow1175InverseNineV2.q,k,s]
  omega

theorem payFromCut (k h s : Nat) (pos : 0<s)
    (eq : Nine1175Fast.q k=2^h*s)
    (cut : Converges (3^(h+2)*s-1) → Converges s) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w k)) := by
  apply Shadow1175InverseNineV2.transferOfTerminal k
  change Converges (9*Nine1175Fast.q k-1) → Converges (Nine1175Fast.q k)
  rw [eq]
  intro H
  have norm := Nine1175Chain.normalize h (9*s) (Nat.mul_pos (by decide) pos)
  have reduced : Converges (3^h*(9*s)-1) :=
    norm (by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using H)
  have entry : Converges (3^(h+2)*s-1) := by
    rw [Nat.pow_add,show (3:Nat)^2=9 by decide]
    simpa only [Nat.mul_assoc] using reduced
  exact Nine1175Chain.evenRun h s (cut entry)

theorem samplePay (n : Nat) :
    Transfer (Shadow1175DifferenceFourSelectorV2.index (Nine1175Fast.w (k n))) := by
  have pos : 0<s n := by dsimp [s]; omega
  apply payFromCut (k n) 6 (s n) pos (qShape n)
  exact fun H => lowerCut n (gap n (upperCut n H))

theorem kResidue (n : Nat) : k n%65536=65376 := by dsimp [k]; omega

theorem wResidue (n : Nat) : Nine1175Fast.w (k n)%65536=62982 := by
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

theorem qPhase (n : Nat) : Nine1175Fast.q (k n)%128=64 := by
  rw [qShape]
  dsimp [s]
  omega

end Nine1175Q64Gap4
