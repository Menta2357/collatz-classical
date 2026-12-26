import ShadowOrientedNarrowCycleCorridor
namespace ShadowOrientedPositiveNormalizeV2
open CollatzCharacterBridge.CoberturaInverted TerrasClock P53Balance Phase85Unweighted
set_option maxHeartbeats 1500000

theorem cycleStep (z : Nat) : orbit (4*z+1) 2=3*z+1 := by
  have E := meet_sound ⟨1,4⟩ 2 ⟨1,3⟩ 0 (by decide +kernel) z
  dsimp only [Prog.at] at E
  rw [show 4*z+1=1+4*z by omega,show 3*z+1=1+3*z by omega,E]
  rfl

theorem cycle (c k : Nat) : orbit (4^k*c+1) (2*k)=3^k*c+1 := by
  induction k generalizing c with
  | zero => simp [orbit]
  | succ k ih =>
    have P : 4^(k+1)*c=4*(4^k*c) := by rw [Nat.pow_succ]; ac_rfl
    have Q : 3*(4^k*c)=4^k*(3*c) := by ac_rfl
    rw [P,show 2*(k+1)=2+2*k by omega,orbit_add,cycleStep,Q,ih,Nat.pow_succ,Nat.mul_assoc]

theorem firstX (z : Nat) : orbit (2*z*3+2) 1=3*z+1 := by
  have H := meet_sound ⟨2,6⟩ 1 ⟨1,3⟩ 0 (by decide +kernel) z
  dsimp only [Prog.at] at H
  rw [show 2*z*3+2=2+6*z by omega,show 3*z+1=1+3*z by omega,H]
  rfl

theorem firstY (z : Nat) : orbit (27*(64*z)+20) 6=81*z+1 := by
  have H := meet_sound ⟨20,1728⟩ 6 ⟨1,81⟩ 0 (by decide +kernel) z
  dsimp only [Prog.at] at H
  rw [show 27*(64*z)+20=20+1728*z by omega,show 81*z+1=1+81*z by omega,H]
  rfl

/-- All even dyadic heights h=2k+6, V=3^(k+3)c. -/
theorem even {a k c : Nat} (eq : a=2^(2*k+6)*c) :
    (Converges (X a) ↔ Converges (2*(3^(k+3)*c)+1)) ∧
    (Converges (Y a) ↔ Converges (3*(3^(k+3)*c)+1)) := by
  have H : a=64*(4^k*c) := by
    rw [eq,show 2*k+6=6+2*k by omega,Nat.pow_add,Nat.pow_mul,show (2:Nat)^6=64 by decide,show (2:Nat)^2=4 by decide,Nat.mul_assoc]
  have AX : X a=2*(32*(4^k*c))*3+2 := by rw [H]; unfold X; omega
  have AY : Y a=27*(64*(4^k*c))+20 := by rw [H]; rfl
  have PX : orbit (X a) 1=96*(4^k*c)+1 := by rw [AX,firstX]; omega
  have PY : orbit (Y a) 6=81*(4^k*c)+1 := by rw [AY,firstY]
  have CX := cycle (6*c) (k+2)
  have CX0 : 4^(k+2)*(6*c)=96*(4^k*c) := by
    rw [Nat.pow_add,show (4:Nat)^2=16 by decide,show (96:Nat)=16*6 by decide]; ac_rfl
  have CX1 : 3^(k+2)*(6*c)=2*(3^(k+3)*c) := by
    have E : 3^(k+3)=3^(k+2)*3 := by
      exact (congrArg (fun x : Nat => 3^x) (show k+3=k+2+1 by omega)).trans (Nat.pow_succ 3 (k+2))
    rw [E,show (6:Nat)=3*2 by decide]; ac_rfl
  rw [CX0,CX1] at CX
  have CY := cycle (81*c) k
  rw [show 4^k*(81*c)=81*(4^k*c) by ac_rfl,
    show 3^k*(81*c)=3*(3^(k+3)*c) by rw [Nat.pow_add,show (3:Nat)^3=27 by decide,show (81:Nat)=3*27 by decide]; ac_rfl] at CY
  have PX0:=converges_shift (X a) 1
  have PY0:=converges_shift (Y a) 6
  rw [PX] at PX0
  rw [PY] at PY0
  have PX1:=converges_shift (96*(4^k*c)+1) (2*(k+2))
  have PY1:=converges_shift (81*(4^k*c)+1) (2*k)
  rw [CX] at PX1
  rw [CY] at PY1
  exact ⟨PX0.symm.trans PX1.symm,PY0.symm.trans PY1.symm⟩

/-- Odd dyadic heights 2k+7. -/
theorem odd {a k c : Nat} (eq : a=2^(2*k+7)*c) :
    (Converges (X a) ↔ Converges (3^(k+4)*c+1)) ∧
    (Converges (Y a) ↔ Converges (2*(3^(k+4)*c)+1)) := by
  have H : a=128*(4^k*c) := by
    rw [eq,show 2*k+7=7+2*k by omega,Nat.pow_add,Nat.pow_mul,show (2:Nat)^7=128 by decide,show (2:Nat)^2=4 by decide,Nat.mul_assoc]
  have AX : X a=2*(64*(4^k*c))*3+2 := by rw [H]; unfold X; omega
  have AY : Y a=27*(64*(2*(4^k*c)))+20 := by rw [H]; unfold Y; omega
  have PX : orbit (X a) 1=192*(4^k*c)+1 := by rw [AX,firstX]; omega
  have PY : orbit (Y a) 6=162*(4^k*c)+1 := by rw [AY,firstY]; omega
  have CX := cycle (3*c) (k+3)
  have CX0 : 4^(k+3)*(3*c)=192*(4^k*c) := by
    rw [Nat.pow_add,show (4:Nat)^3=64 by decide,show (192:Nat)=64*3 by decide]; ac_rfl
  have CX1 : 3^(k+3)*(3*c)=3^(k+4)*c := by
    have E : 3^(k+4)=3^(k+3)*3 := by
      exact (congrArg (fun x : Nat => 3^x) (show k+4=k+3+1 by omega)).trans (Nat.pow_succ 3 (k+3))
    rw [E,Nat.mul_assoc]
  rw [CX0,CX1] at CX
  have CY := cycle (162*c) k
  rw [show 4^k*(162*c)=162*(4^k*c) by ac_rfl,
    show 3^k*(162*c)=2*(3^(k+4)*c) by rw [Nat.pow_add,show (3:Nat)^4=81 by decide,show (162:Nat)=2*81 by decide]; ac_rfl] at CY
  have PX0:=converges_shift (X a) 1
  have PY0:=converges_shift (Y a) 6
  rw [PX] at PX0
  rw [PY] at PY0
  have PX1:=converges_shift (192*(4^k*c)+1) (2*(k+3))
  have PY1:=converges_shift (162*(4^k*c)+1) (2*k)
  rw [CX] at PX1
  rw [CY] at PY1
  exact ⟨PX0.symm.trans PX1.symm,PY0.symm.trans PY1.symm⟩
end ShadowOrientedPositiveNormalizeV2
