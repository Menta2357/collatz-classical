import TailWallReverseNineRec167V3
import WallRec167RealCRT
namespace TailWallReverseNineRec167Real
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank)
open TailWallReverseNineRouterV2 (Port Reverse9)
open TailWallMod3GapR0 (a i s)
open WallRec167RealCRT (stride chosen)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem affine (n : Nat) :
    ∃ v0,∀ e, Q19Rec.Derives 7 n (1+9*(v0+stride n*e)) ∧
      Reverse9 (6+64*(v0+stride n*e)) := by
  obtain ⟨w0,H0⟩ := WallRec167CRT.terminalWitness n 0
  obtain ⟨p0,_,pe0⟩ := TailWallReverseNineRec167V3.liftChain n _ _ H0 (TailWallReverseNineRec167V3.terminal w0)
  obtain ⟨v0,ep0,_⟩ := WallRec167CRT.startWitness n 0 p0 pe0
  refine ⟨v0,?_⟩
  intro e
  obtain ⟨w,H⟩ := WallRec167CRT.terminalWitness n e
  obtain ⟨p,der,pe⟩ := TailWallReverseNineRec167V3.liftChain n _ _ H (TailWallReverseNineRec167V3.terminal w)
  have E := WallRec167RealCRT.centerShift n e p0 p pe0 pe
  have E' : p=1+9*(v0+stride n*e) := by rw [E,ep0];omega
  rw [E'] at der
  refine ⟨der,?_⟩
  apply (TailWallReverseNineRouterV2.row6 _).mpr
  have B := Rec167.sound der
  unfold Rec167.Backward at B
  rw [show 27*(1+9*(v0+stride n*e))-1=26+243*(v0+stride n*e) by omega] at B
  exact B
def t (r : Nat) := 1594+4096*r
def v (r : Nat) := 851+2187*r
theorem rootEq (r : Nat) : a (t r)=4896770+12582912*r := by unfold a t;omega
theorem before (r : Nat) : orbit (s (t r)) 6=9*(6+64*v r)+2 ∧
    orbit (3*s (t r)-4) 6=6+64*v r := by
  constructor
  · have H := meet_sound ⟨1162028,2985984⟩ 6 ⟨490232,1259712⟩ 0 (by decide +kernel) r
    dsimp only [Prog.at] at H
    rw [show s (t r)=1162028+2985984*r by unfold s t;omega,
      show 9*(6+64*v r)+2=490232+1259712*r by unfold v;omega]
    exact H
  · have H := meet_sound ⟨3486080,8957952⟩ 6 ⟨54470,139968⟩ 0 (by decide +kernel) r
    dsimp only [Prog.at] at H
    rw [show 3*s (t r)-4=3486080+8957952*r by unfold s t;omega,
      show 6+64*v r=54470+139968*r by unfold v;omega]
    exact H
theorem close (r : Nat) (rev : Reverse9 (6+64*v r))
    (all : ∀ j,newRank j<newRank (a (t r))→Transfer j) : Transfer (a (t r)) := by
  have he : t r%2=0 := by unfold t;omega
  apply TailWallMod3GapR0.bridge _ (all _ (TailWallMod3GapR0.lowerRank _ he))
  intro c
  obtain ⟨L,R⟩ := before r
  have h := (converges_shift (s (t r)) 6).mpr c
  rw [L] at h
  have B := rev h
  exact (converges_shift _ 6).mp (by rwa [R])
theorem realAll (n extra : Nat) :
    ∃ r, extra≤r ∧ Q19Rec.Derives 7 n (1+9*v r) ∧
      ((∀ j,newRank j<newRank (a (t r))→Transfer j)→Transfer (a (t r))) := by
  obtain ⟨v0,H⟩ := affine n
  obtain ⟨r,ge,eq⟩ := WallRec167RealCRT.realParam n v0 extra
  obtain ⟨der,rev⟩ := H (chosen n v0 extra)
  change v0+stride n*chosen n v0 extra=v r at eq
  rw [eq] at der rev
  exact ⟨r,ge,der,close r rev⟩
end TailWallReverseNineRec167Real
