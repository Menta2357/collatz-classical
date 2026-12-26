import ShadowOrientedModerateReverse
namespace ShadowOrientedTernaryExternalPrice
open ShadowOrientedTernaryDeepCut ShadowOrientedMinimum CollatzCharacterBridge.CoberturaInverted
open TerrasClock P53Balance Phase85Unweighted
set_option maxHeartbeats 1500000

/-- Explicit paid source, independent of the index of the minimal discrepancy. -/
theorem onePaySource {a q c : Nat} (hq : 1≤q) (hc : 0<c)
    (eq : 3^q*c=4*a+3) (phase : (2^q*c)%3=2) :
    ∃ j, X j=8*(2^q*c)-2 ∧ Y j=72*(2^q*c)-16 ∧
      (Converges (X j) ↔ Converges (Y a)) ∧
      (Converges (Y j) ↔ Converges (X a)) := by
  let z := 2^(q-1)*c
  have W : 2^q*c=2*z := by
    unfold z
    have E : 2^q=2*2^(q-1) := by
      calc
        _ = 2^(q-1+1) := congrArg (fun k : Nat => 2^k) (by omega)
        _ = _ := by rw [Nat.pow_succ,Nat.mul_comm]
    rw [E,Nat.mul_assoc]
  have zp : 0<z := Nat.mul_pos (Nat.pow_pos (by decide)) hc
  let t:=z-1
  have T : z=1+t := by unfold t; omega
  let v:=8*(2^q*c)-2
  have vp : v%3=2 := by unfold v; omega
  let j:=(v-2)/3
  have V : X j=v := by unfold X j; omega
  have YJ : Y j=72*(2^q*c)-16 := by unfold Y X at *; unfold v at *; omega
  have A : Converges v ↔ Converges (2^q*(9*c)-1) := by
    have E := meet_sound ⟨14,16⟩ 3 ⟨17,18⟩ 0 (by decide +kernel) t
    dsimp only [Prog.at] at E
    have V0 : v=14+16*t := by unfold v; omega
    have R0 : 2^q*(9*c)-1=17+18*t := by
      rw [show 2^q*(9*c)=9*(2^q*c) by ac_rfl,W,T]; omega
    rw [←V0,←R0] at E
    have h := converges_shift v 3
    rw [E] at h
    exact h.symm
  have B : Converges (Y j) ↔ Converges (X a) := by
    have E : Y j=2^4*(9*z-1) := by rw [YJ,W]; omega
    have L : orbit (Y j) 4=9*z-1 := by rw [E,Shadow17Suffix.evenPeel]
    have P := (Base0Direct27.oddPrefix (q-1) (9*c) (by omega)).1
    have P0 : 2^(q-1)*(9*c)-1=9*z-1 := by unfold z; rw [show 2^(q-1)*(9*c)=9*(2^(q-1)*c) by ac_rfl]
    have P1 : 3^(q-1)*(9*c)-1=2^2*X a := by
      have E : 3^(q-1)*(9*c)=3*(3^q*c) := by
        have E0 : 3^q=3^(q-1)*3 := by
          calc
            _ = 3^(q-1+1) := congrArg (fun k : Nat => 3^k) (by omega)
            _ = _ := Nat.pow_succ 3 (q-1)
        rw [E0,show (9:Nat)=3*3 by decide]
        ac_rfl
      rw [E,eq]; unfold X; omega
    rw [P0,P1] at P
    have b0 := converges_shift (Y j) 4
    have b1 := converges_shift (9*z-1) (q-1)
    have b2 := converges_shift (2^2*X a) 2
    rw [L] at b0
    rw [P] at b1
    rw [Shadow17Suffix.evenPeel] at b2
    exact b0.symm.trans (b1.symm.trans b2.symm)
  obtain ⟨_,H⟩ := smallPair hc eq
  rw [←V] at A
  exact ⟨j,V,YJ,A.trans H,B⟩

theorem forward {a o q c : Nat} {r : Bool} (LM : Minimal o r)
    (hq : 1≤q) (hc : 0<c) (eq : 3^q*c=4*a+3)
    (phase : (2^q*c)%3=2) (price : 8*(2^q*c)-2<value o r) :
    Converges (X a) → Converges (Y a) := by
  obtain ⟨j,XJ,_,A,B⟩ := onePaySource hq hc eq phase
  intro good
  exact A.mp (payReverse LM (by rw [XJ]; exact price) (B.mpr good))

theorem reverse {a o q c : Nat} {r : Bool} (LM : Minimal o r)
    (hq : 1≤q) (hc : 0<c) (eq : 3^q*c=4*a+3)
    (phase : (2^q*c)%3=2) (price : 72*(2^q*c)-16<value o r) :
    Converges (Y a) → Converges (X a) := by
  obtain ⟨j,_,YJ,A,B⟩ := onePaySource hq hc eq phase
  intro good
  exact B.mp (payForward LM (by rw [YJ]; exact price) (A.mpr good))
end ShadowOrientedTernaryExternalPrice
