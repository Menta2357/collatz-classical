import Job62ThreeEvenDelta1021
import ThreeEvenOddMeet
namespace ThreeEvenOdd1021
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
open Rest28Triple (Get)
open ThreeEvenAdaptive1021 (s t v Jp vDiv vPositive JAt paidJ)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def GuardOdd (w : Nat) : Prop := ∃ r u : Nat, v w=2+2^(9+2*r)*u ∧ (243*3^r*u+1)%128=50
theorem bridgeOdd (w r u : Nat) (H:v w=2+2^(9+2*r)*u)
    (G:(243*3^r*u+1)%128=50) (get:Get (Q19Second.org (t w))) :
    Converges (Gap54Normalize1021.L.at (s w)) → Converges (Gap54Normalize1021.R.at (s w)) := by
  let a := v w/243
  have ha : 0<a := vPositive w
  have AV : 243*a=v w := by have := vDiv w; change 243*(v w/243)=v w;omega
  have AL : Gap54Normalize1021.L.at (s w)=27*(243*a)-1 := by
    rw [AV]
    dsimp [v,Gap54Normalize1021.L,Gap54Normalize1021.W,Prog.at];omega
  have AR : Gap54Normalize1021.R.at (s w)=27*(243*a)-55 := by
    rw [AV]
    dsimp [v,Gap54Normalize1021.R,Gap54Normalize1021.W,Prog.at];omega
  have JJ : Jp.at w=ThreeEvenSource.J a := JAt w
  have E := ThreeEvenOddMeet.adaptiveOddMeet a r u ha (AV.trans H) G
  intro hl
  have Lreach := (converges_shift _ (16+2*r)).mpr hl
  rw [AL,E] at Lreach
  have Xconv := (converges_shift _ (24+2*r)).mp Lreach
  have XJ : Converges (X (Jp.at w)) := by rw [JJ]; exact Xconv
  have YJ := paidJ w get XJ
  rw [JJ] at YJ
  have Yreach := (converges_shift _ 8).mpr YJ
  rw [AR,←ThreeEvenSource.rightV a ha]
  exact Yreach
theorem paidOdd (w : Nat) (guard:GuardOdd w) (get:Get (Q19Second.org (t w))) : Transfer (Q19Second.org (t w)) := by
  obtain ⟨r,u,H,G⟩:=guard
  apply Gap54Normalize1021.paid (s w) _ get
  rw [←Gap54Normalize1021.diff54]
  exact bridgeOdd w r u H G get
#print axioms paidOdd
end ThreeEvenOdd1021
