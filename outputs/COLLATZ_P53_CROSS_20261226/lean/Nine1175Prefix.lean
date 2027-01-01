import Nine1175Core

namespace Nine1175Fast
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def nineN (u : Nat) := 52490+157464*u
def fourN (u : Nat) := 93314+279936*u

theorem prefixNine (k u : Nat) (qu : q k=174763+524288*u) :
    orbit (9*q k-1) 16=3*nineN u-4 ∧
    orbit (q k) 16=nineN u := by
  have L := meet_sound ⟨1572866,4718592⟩ 16 ⟨157466,472392⟩ 0
    (by decide +kernel) u
  have R := meet_sound ⟨174763,524288⟩ 16 ⟨52490,157464⟩ 0
    (by decide +kernel) u
  change orbit (1572866+4718592*u) 16=157466+472392*u at L
  change orbit (174763+524288*u) 16=52490+157464*u at R
  rw [qu]
  constructor
  · rw [show 9*(174763+524288*u)-1=1572866+4718592*u by omega,L]
    dsimp [nineN]
    omega
  · simpa [nineN] using R

theorem prefixFour (k u : Nat) (qu : q k=174763+524288*u) :
    orbit (27*Shadow1175DifferenceFourSelectorV2.param (w k)+22) 16=3*fourN u-4 ∧
    orbit (27*Shadow1175DifferenceFourSelectorV2.param (w k)+26) 16=fourN u := by
  have L := meet_sound ⟨2796204,8388608⟩ 16 ⟨279938,839808⟩ 0
    (by decide +kernel) u
  have R := meet_sound ⟨2796208,8388608⟩ 16 ⟨93314,279936⟩ 0
    (by decide +kernel) u
  change orbit (2796204+8388608*u) 16=279938+839808*u at L
  change orbit (2796208+8388608*u) 16=93314+279936*u at R
  have shape := Shadow1175InverseNineV2.shape k
  have eR : 27*Shadow1175DifferenceFourSelectorV2.param (w k)+26=16*q k := by
    simpa [q,w] using shape
  have eL : 27*Shadow1175DifferenceFourSelectorV2.param (w k)+22=16*q k-4 := by
    omega
  rw [eL,eR,qu]
  constructor
  · rw [show 16*(174763+524288*u)-4=2796204+8388608*u by omega,L]
    dsimp [fourN]
    omega
  · rw [show 16*(174763+524288*u)=2796208+8388608*u by omega]
    exact R

private def leftAlt (v : Nat) : Prog :=
  ⟨9*q v-1,9*1350851717672992089*65536⟩
private def rightAlt (v : Nat) : Prog :=
  ⟨q v,1350851717672992089*65536⟩

private theorem leftAt (v t : Nat) :
    (leftAlt v).at t=9*q (v+65536*t)-1 := by
  dsimp [leftAlt,Prog.at,q,Shadow1175InverseNineV2.q]
  omega
private theorem rightAt (v t : Nat) :
    (rightAlt v).at t=q (v+65536*t) := by
  dsimp [rightAlt,Prog.at,q,Shadow1175InverseNineV2.q]
  omega

theorem nineGuardCut (k : Nat) (old : Shadow1175InverseNineV2.Guard k) :
    orbit (9*q k-1) 16=orbit (q k) 16 := by
  change meet (leftAlt (k%65536)) 16 (rightAlt (k%65536)) 16=true at old
  have H := meet_sound (leftAlt (k%65536)) 16 (rightAlt (k%65536)) 16 old (k/65536)
  rw [leftAt,rightAt,Nat.mod_add_div] at H
  exact H

theorem outsideNine16 (k h b : Nat) (hh : 9≤h)
    (eq : 3*q k+1=2*(1+4^h*b)) :
    ¬Shadow1175InverseNineV2.Guard k := by
  obtain ⟨u,qu⟩ := normalIndex k h b hh eq
  intro old
  have H := nineGuardCut k old
  obtain ⟨L,R⟩ := prefixNine k u qu
  rw [L,R] at H
  dsimp [nineN] at H
  omega

theorem outsideFour16 (k h b : Nat) (hh : 9≤h)
    (eq : 3*q k+1=2*(1+4^h*b)) :
    ¬Shadow1175DifferenceFourSelectorV2.Guard (w k) := by
  obtain ⟨u,qu⟩ := normalIndex k h b hh eq
  intro old
  have H := Shadow1175DifferenceFourSelectorV2.cutMeet (w k) old
  obtain ⟨L,R⟩ := prefixFour k u qu
  rw [L,R] at H
  dsimp [fourN] at H
  omega

end Nine1175Fast
