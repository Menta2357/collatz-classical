import ShadowOrientedPositivePowerPair
namespace ShadowOrientedPositiveGeneralShiftV2
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted Phase85Unweighted TerrasClock P53Balance
set_option maxHeartbeats 1500000

structure GeneralRow where
  r : Nat
  h : Nat
  ex : Nat
  ey : Nat
  kx : Nat
  ky : Nat
  tx : Bool
  ty : Bool

def root (s : GeneralRow) : Prog := ⟨s.r,2^s.h⟩
def px (s : GeneralRow) : Prog := ⟨1, if s.tx then 2*3^s.ex else 3^s.ex⟩
def py (s : GeneralRow) : Prog := ⟨1, if s.ty then 2*3^s.ey else 3^s.ey⟩
def valid (s : GeneralRow) : Bool :=
  meet (xp (root s)) s.kx (px s) 0 && meet (yp (root s)) s.ky (py s) 0 &&
  decide (3≤s.ex ∧ 3≤s.ey ∧ 136*3^(max s.ex s.ey)≤9*2^s.h)

private theorem scale3 {e n c : Nat} (he : 3≤e) :
    3^e*(3^n*c)=27*(3^(e-3+n)*c) := by
  have E : 3^e=27*3^(e-3) := by
    calc
      _ = 3^(3+(e-3)) := congrArg (fun x : Nat => 3^x) (by omega)
      _ = _ := by rw [Nat.pow_add,show (3:Nat)^3=27 by decide]
  rw [E,Nat.pow_add]; ac_rfl

theorem lower (a : Nat) (rev : Bool) : 9*a≤ShadowOrientedPrice43NarrowDual.score a rev := by
  cases rev
  · unfold ShadowOrientedPrice43NarrowDual.score Y
    simp only [Bool.false_eq_true,if_false]
    split <;> omega
  · unfold ShadowOrientedPrice43NarrowDual.score X
    simp only [if_true]
    split <;> omega

/-- Arbitrary positive-constant normal forms with differing exponents,
under the same narrow minimum, including discounted origins. -/
theorem exclude (s : GeneralRow) (ok : valid s=true) (n c : Nat) (hc : c%2=1)
    (rev : Bool) : ¬WMin ((root s).at (4^n*c)) rev := by
  intro LM
  simp only [valid,Bool.and_eq_true] at ok
  have P := of_decide_eq_true ok.2
  have NX : Converges (X ((root s).at (4^n*c))) ↔
      Converges (if s.tx then 2*(27*(3^(s.ex-3+n)*c))+1 else 27*(3^(s.ex-3+n)*c)+1) := by
    cases H : s.tx
    · have O : meet (xp (root s)) s.kx ⟨1,3^s.ex⟩ 0=true := by simpa [px,H] using ok.1.1
      have N:=ShadowOrientedPositiveShiftV2.normal O n c
      rw [xp_at,scale3 P.1] at N
      exact N
    · have O : meet (xp (root s)) s.kx ⟨1,2*3^s.ex⟩ 0=true := by simpa [px,H] using ok.1.1
      have N:=ShadowOrientedPositiveShiftV2.normal O n c
      rw [xp_at,show (2*3^s.ex)*(3^n*c)=2*(3^s.ex*(3^n*c)) by ac_rfl,scale3 P.1] at N
      exact N
  have NY : Converges (Y ((root s).at (4^n*c))) ↔
      Converges (if s.ty then 2*(27*(3^(s.ey-3+n)*c))+1 else 27*(3^(s.ey-3+n)*c)+1) := by
    cases H : s.ty
    · have O : meet (yp (root s)) s.ky ⟨1,3^s.ey⟩ 0=true := by simpa [py,H] using ok.1.2
      have N:=ShadowOrientedPositiveShiftV2.normal O n c
      rw [yp_at,scale3 P.2.1] at N
      exact N
    · have O : meet (yp (root s)) s.ky ⟨1,2*3^s.ey⟩ 0=true := by simpa [py,H] using ok.1.2
      have N:=ShadowOrientedPositiveShiftV2.normal O n c
      rw [yp_at,show (2*3^s.ey)*(3^n*c)=2*(3^s.ey*(3^n*c)) by ac_rfl,scale3 P.2.1] at N
      exact N
  have H := Nat.mul_le_mul P.2.2 (Nat.mul_le_mul_right c (ShadowOrientedPositiveCompleteV2.powerLE n))
  rw [Nat.mul_assoc 136,Nat.mul_assoc 9,scale3 (show 3≤max s.ex s.ey by omega)] at H
  have B : max (s.ex-3+n) (s.ey-3+n)=max s.ex s.ey-3+n := by omega
  have L := lower ((root s).at (4^n*c)) rev
  have bound : 4*(34*(27*(3^(max (s.ex-3+n) (s.ey-3+n))*c)))≤ShadowOrientedPrice43NarrowDual.score ((root s).at (4^n*c)) rev := by
    rw [B]
    change 9*(s.r+2^s.h*(4^n*c))≤ShadowOrientedPrice43NarrowDual.score ((root s).at (4^n*c)) rev at L
    omega
  have E := NX.trans ((ShadowOrientedPositivePowerPair.twoPowers LM c (s.ex-3+n) (s.ey-3+n) hc s.tx s.ty bound).trans NY.symm)
  cases rev
  · exact LM.1.2 (E.mp LM.1.1)
  · exact LM.1.2 (E.mpr LM.1.1)
end ShadowOrientedPositiveGeneralShiftV2
