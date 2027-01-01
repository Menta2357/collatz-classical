import ShadowDirectScoreBarrier
namespace ShadowReverse15Charge
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

def a : Prog := ⟨15,295147905179352825856⟩
def b : Prog := ⟨2,40479843698864750592⟩
def c : Prog := ⟨2,37907050706572935168⟩
def z : Prog := ⟨0,11231718727873462272⟩
def parent : Prog := ⟨111937575890243442102720,151115727451828646838272⟩

private theorem eqConv {p q : Prog} {k l : Nat} (h : Phase85Unweighted.meet p k q l=true) (t : Nat) :
    Converges (p.at t) ↔ Converges (q.at t) := by
  have E := meet_sound p k q l h t
  have H := converges_shift (p.at t) k
  rw [E] at H
  exact H.symm.trans (converges_shift (q.at t) l)

theorem downB (t : Nat) : NewDown (a.at t) (b.at t) :=
  AutoRank.sound weights522 ⟨15,295147905179352825856,2,40479843698864750592⟩ (by decide +kernel) t
theorem downC (t : Nat) : NewDown (a.at t) (c.at t) :=
  AutoRank.sound weights522 ⟨15,295147905179352825856,2,37907050706572935168⟩ (by decide +kernel) t
theorem downZ (t : Nat) : NewDown (a.at t) (z.at t) :=
  AutoRank.sound weights522 ⟨15,295147905179352825856,0,11231718727873462272⟩ (by decide +kernel) t

theorem reverse (t : Nat) (pay : ∀ i, NewDown (a.at t) i → Transfer i) :
    Converges (Y (a.at t)) → Converges (X (a.at t)) := by
  have r1 := eqConv (p:=xp a) (q:=yp b) (k:=68) (l:=16) (by decide +kernel) t
  have r2 := eqConv (p:=xp b) (q:=yp c) (k:=5) (l:=16) (by decide +kernel) t
  have r3 := eqConv (p:=xp c) (q:=yp z) (k:=3) (l:=6) (by decide +kernel) t
  have r4 := eqConv (p:=xp z) (q:=yp a) (k:=1) (l:=39) (by decide +kernel) t
  rw [xp_at,yp_at] at r1 r2 r3 r4
  intro hy
  have hz := pay _ (downZ t) (r4.mpr hy)
  have hc := pay _ (downC t) (r3.mpr hz)
  have hb := pay _ (downB t) (r2.mpr hc)
  exact r1.mpr hb

theorem childDown (t : Nat) : NewDown (parent.at t) (a.at (20+27*t)) := by
  have h := AutoRank.sound weights522
    ⟨111937575890243442102720,151115727451828646838272,5902958103587056517135,7968993439842526298112⟩ (by decide +kernel) t
  have e : a.at (20+27*t)=5902958103587056517135+7968993439842526298112*t := by
    change 15+295147905179352825856*(20+27*t)=_
    omega
  rw [e]
  exact h

theorem swappedForward (t : Nat) (pay : ∀ i, NewDown (parent.at t) i → Transfer i) :
    Transfer (parent.at t) := by
  let m := 218628077910631722856+295147905179352825856*t
  have ep : parent.at t=448+512*m := by
    change 111937575890243442102720+151115727451828646838272*t=_
    dsimp [m]
    omega
  have ec : 23+27*m=a.at (20+27*t) := by
    change _=15+295147905179352825856*(20+27*t)
    dsimp [m]
    omega
  rw [ep]
  apply (single_direction m).mpr
  rw [ec]
  apply reverse
  intro i down
  apply pay
  have middle := childDown t
  unfold NewDown at *
  omega

end ShadowReverse15Charge
