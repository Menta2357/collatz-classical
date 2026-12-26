import TailWallReverseNineRouterV2
import Rec167
import WallRec167CRT
namespace TailWallReverseNineRec167V3
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open TailWallReverseNineRouterV2 (Port Reverse9)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem terminal (w : Nat) : Q19Rec.Ended 7 (5263+8192*w) := by
  have H : Q19Rec.Ended 7 (7+8*(657+1024*w)) := by
    apply Q19Rec.Ended.seven
    right
    refine ⟨740+1152*w,by omega,?_⟩
    right
    refine ⟨3330+5184*w,by omega,?_⟩
    refine ⟨0,3330+5184*w,by simp;omega,?_⟩
    unfold ReverseQ64.Terminal
    simp only [Nat.pow_zero,Nat.one_mul]
    exact Or.inl (by omega)
  rw [show 7+8*(657+1024*w)=5263+8192*w by omega] at H
  exact H

private theorem liftStep (p z : Nat) (eq : 17*p=1+9*z) :
    ∃ k,p=8+9*k ∧ 17*(113+128*k)=1+128*z := by
  have pm : p%9=8 := by omega
  let k := p/9
  have e : p=8+9*k := by unfold k;omega
  exact ⟨k,e,by omega⟩
theorem liftChain (n D s : Nat) (eq : 17*s=1+9^n*D)
    (base : Q19Rec.Ended 7 s) :
    ∃ p, Q19Rec.Derives 7 n p ∧ 17*p=1+128^n*D := by
  induction n generalizing D with
  | zero =>
    exact ⟨s,Q19Rec.Derives.base base,by simpa using eq⟩
  | succ n ih =>
    have H : 17*s=1+9^n*(9*D) := by rwa [Nat.pow_succ,Nat.mul_assoc] at eq
    obtain ⟨p,hp,E⟩ := ih (9*D) H
    have E' : 17*p=1+9*(128^n*D) := by rwa [show 128^n*(9*D)=9*(128^n*D) by ac_rfl] at E
    obtain ⟨k,ep,K⟩ := liftStep p (128^n*D) E'
    rw [ep] at hp
    refine ⟨113+128*k,Q19Rec.Derives.step k hp,?_⟩
    rwa [Nat.pow_succ,show 128^n*128*D=128*(128^n*D) by ac_rfl]
theorem allHeights (n extra : Nat) :
    ∃ v, extra≤v ∧ Q19Rec.Derives 7 n (1+9*v) ∧ Reverse9 (6+64*v) := by
  obtain ⟨w,eq⟩ := WallRec167CRT.terminalWitness n extra
  obtain ⟨p,der,pe⟩ := liftChain n (WallRec167CRT.D n extra) _ eq (terminal w)
  obtain ⟨v,ep,ge⟩ := WallRec167CRT.startWitness n extra p pe
  rw [ep] at der
  refine ⟨v,ge,der,?_⟩
  apply (TailWallReverseNineRouterV2.row6 v).mpr
  have q := Rec167.sound der
  unfold Rec167.Backward at q
  rw [show 27*(1+9*v)-1=26+243*v by omega] at q
  exact q
end TailWallReverseNineRec167V3
