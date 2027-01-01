import ShadowOrientedPositiveCompleteV2
namespace ShadowOrientedPositiveShiftV2
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance Phase85Unweighted
open ShadowOrientedExternalChecker
set_option maxHeartbeats 1500000

structure ShiftRow where
  r : Nat
  h : Nat
  e : Nat
  kx : Nat
  ky : Nat
  phase : Bool

def root (s : ShiftRow) : Prog := ⟨s.r,2^s.h⟩
def base (s : ShiftRow) : Prog := ⟨0,3^s.e⟩
def valid (s : ShiftRow) : Bool :=
  Phase85Unweighted.meet (xp (root s)) s.kx (x (base s) s.phase) 0 &&
  Phase85Unweighted.meet (yp (root s)) s.ky (y (base s) s.phase) 0 &&
  decide (3≤s.e ∧ 34*3^s.e<3*2^s.h)

/-- A certified affine prefix to +1 followed by arbitrary many cycles
4z+1→3z+1. No increase in catalogue clocks. -/
theorem normal {p : Prog} {k M : Nat}
    (ok : Phase85Unweighted.meet p k ⟨1,M⟩ 0=true) (n c : Nat) :
    Converges (p.at (4^n*c)) ↔ Converges (M*(3^n*c)+1) := by
  have E := meet_sound p k ⟨1,M⟩ 0 ok (4^n*c)
  change orbit (p.at (4^n*c)) k=1+M*(4^n*c) at E
  have H := converges_shift (p.at (4^n*c)) k
  rw [E,show 1+M*(4^n*c)=4^n*(M*c)+1 by ac_rfl] at H
  have K := converges_shift (4^n*(M*c)+1) (2*n)
  rw [ShadowOrientedPositiveNormalizeV2.cycle,
    show 3^n*(M*c)=M*(3^n*c) by ac_rfl] at K
  exact H.symm.trans K.symm

private theorem scale3 {e n c : Nat} (he : 3≤e) :
    3^e*(3^n*c)=27*(3^(e-3+n)*c) := by
  have E : 3^e=27*3^(e-3) := by
    calc
      _ = 3^(3+(e-3)) := congrArg (fun x : Nat => 3^x) (by omega)
      _ = _ := by rw [Nat.pow_add,show (3:Nat)^3=27 by decide]
  rw [E,Nat.pow_add]; ac_rfl

/-- All shifts of an exactly certified base cylinder, for the same
positive-shift atlas and same narrow order. Odd c consumes no extra bits. -/
theorem exclude (s : ShiftRow) (ok : valid s=true) (n c : Nat) (hc : c%2=1)
    (rev : Bool)
    (full : ShadowOrientedPrice43NarrowDual.score ((root s).at (4^n*c)) rev=
        4*value ((root s).at (4^n*c)) rev) : ¬WMin ((root s).at (4^n*c)) rev := by
  intro LM
  have min:=physical LM full
  simp only [valid,Bool.and_eq_true] at ok
  have P := of_decide_eq_true ok.2
  let d:=3^(s.e-3+n)*c
  have hd : d%2=1 := by unfold d; rw [Nat.mul_mod,ShadowOrientedPositiveCompleteV2.powerOdd,hc]
  have V : 3^s.e*(3^n*c)=27*d := scale3 P.1
  have X0 : Converges (X ((root s).at (4^n*c))) ↔
      Converges (if s.phase then 27*d+1 else 2*(27*d)+1) := by
    cases H : s.phase
    · have O : Phase85Unweighted.meet (xp (root s)) s.kx ⟨1,2*3^s.e⟩ 0=true := by
        simpa [H,x,base] using ok.1.1
      have N:=normal O n c
      rw [xp_at,show (2*3^s.e)*(3^n*c)=2*(3^s.e*(3^n*c)) by ac_rfl,V] at N
      exact N
    · have O : Phase85Unweighted.meet (xp (root s)) s.kx ⟨1,3^s.e⟩ 0=true := by
        simpa [H,x,base] using ok.1.1
      have N:=normal O n c
      rw [xp_at,V] at N
      exact N
  have Y0 : Converges (Y ((root s).at (4^n*c))) ↔
      Converges (if s.phase then 2*(27*d)+1 else 3*(27*d)+1) := by
    cases H : s.phase
    · have O : Phase85Unweighted.meet (yp (root s)) s.ky ⟨1,3*3^s.e⟩ 0=true := by
        simpa [H,y,base] using ok.1.2
      have N:=normal O n c
      rw [yp_at,show (3*3^s.e)*(3^n*c)=3*(3^s.e*(3^n*c)) by ac_rfl,V] at N
      exact N
    · have O : Phase85Unweighted.meet (yp (root s)) s.ky ⟨1,2*3^s.e⟩ 0=true := by
        simpa [H,y,base] using ok.1.2
      have N:=normal O n c
      rw [yp_at,show (2*3^s.e)*(3^n*c)=2*(3^s.e*(3^n*c)) by ac_rfl,V] at N
      exact N
  have S := Nat.mul_le_mul (Nat.le_of_lt P.2) (Nat.mul_le_mul_right c (ShadowOrientedPositiveCompleteV2.powerLE n))
  rw [Nat.mul_assoc 34,Nat.mul_assoc 3,V] at S
  have B : 34*(27*d)≤value ((root s).at (4^n*c)) rev := by
    cases rev <;> simp [root,Prog.at,value,X,Y,Nat.mul_assoc,Nat.mul_add] at * <;> omega
  apply ShadowOrientedPositiveCompleteV2.cover (phase:=s.phase) d hd min
  · cases rev <;> cases s.phase <;> simp <;> omega
  · exact X0
  · exact Y0
end ShadowOrientedPositiveShiftV2
