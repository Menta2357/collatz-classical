import ShadowOrientedRankSectors
namespace ShadowOrientedD2Merge
open TerrasClock CollatzCharacterBridge.CoberturaInverted ShadowOrientedMinimum
set_option maxHeartbeats 1500000

/-- D2's coalescing branch, unbounded odd-run height. n=b-3.
    This is a genuine physical meeting, independent of either minimum. -/
theorem merge {a n V : Nat} (pos : 0<V)
    (ha : X a+2=2^(n+4)*V)
    (phase : (3^(n+2)*V)%4=3) :
    orbit (X a) (n+6)=orbit (Y a) (n+6) := by
  let Q := 3^(n+2)*V
  let S := 2^(n+3)*V-1
  let T := 9*(2^n*V)-1
  have P : 0<2^n*V := Nat.mul_pos (Nat.pow_pos (by decide)) pos
  have H : X a+2=16*(2^n*V) := by
    calc
      _ = 2^(n+4)*V := ha
      _ = 16*(2^n*V) := by rw [Nat.pow_add,show (2:Nat)^4=16 by decide]; ac_rfl
  have F : 2^(n+3)*V=8*(2^n*V) := by rw [Nat.pow_add,show (2:Nat)^3=8 by decide]; ac_rfl
  have ax : X a=2*S := by unfold S; omega
  have by' : Y a=16*T := by
    have eq : Y a=9*X a+2 := by unfold X Y; omega
    unfold T
    omega
  have L := (cylinder 0 1 S).1
  have R := (cylinder 0 4 T).1
  have l0 : orbit (X a) 1=S := by
    rw [ax]
    simpa only [Nat.zero_add,Nat.pow_one,Nat.zero_mul,Nat.one_mul,
      show orbit 0 1=0 by decide,show oddCount 0 1=0 by decide,Nat.pow_zero] using L
  have r0 : orbit (Y a) 4=T := by
    rw [by']
    simpa only [Nat.zero_add,show (2:Nat)^4=16 by decide,Nat.zero_mul,Nat.one_mul,
      show orbit 0 4=0 by decide,show oddCount 0 4=0 by decide,Nat.pow_zero] using R
  have l1 := (Base0Direct27.oddPrefix (n+3) V pos).1
  have r1 := (Base0Direct27.oddPrefix n (9*V) (by omega)).1
  have A : 3^(n+3)*V=3*Q := by unfold Q; rw [show n+3=(n+2)+1 by omega,Nat.pow_succ]; ac_rfl
  have B : 3^n*(9*V)=Q := by unfold Q; rw [Nat.pow_add,show (3:Nat)^2=9 by decide]; ac_rfl
  have l1' : orbit S (n+3)=3*Q-1 := by rw [← A]; exact l1
  have r1' : orbit T n=Q-1 := by
    unfold T
    rw [show 9*(2^n*V)=2^n*(9*V) by ac_rfl]
    rw [← B]
    exact r1
  let m := Q/4
  have Qform : Q=4*m+3 := by unfold m Q; omega
  have C : 3*Q-1=8+2^2*(3*m) := by omega
  have D : Q-1=2+2^2*m := by omega
  have ltail : orbit (3*Q-1) 2=2+3*m := by
    rw [C,(cylinder 8 2 (3*m)).1]
    simp only [show orbit 8 2=2 by decide,show oddCount 8 2=0 by decide,Nat.pow_zero,Nat.one_mul]
  have rtail : orbit (Q-1) 2=2+3*m := by
    rw [D,(cylinder 2 2 m).1]
    simp only [show orbit 2 2=2 by decide,show oddCount 2 2=1 by decide,Nat.pow_one]
  calc
    orbit (X a) (n+6) = orbit (orbit (orbit (X a) 1) (n+3)) 2 := by
      rw [← orbit_add,← orbit_add,show 1+(n+3+2)=n+6 by omega]
    _ = 2+3*m := by rw [l0,l1',ltail]
    _ = orbit (orbit (orbit (Y a) 4) n) 2 := by rw [r0,r1',rtail]
    _ = orbit (Y a) (n+6) := by rw [← orbit_add,← orbit_add,show 4+(n+2)=n+6 by omega]

theorem both {a n V : Nat} (pos : 0<V) (ha : X a+2=2^(n+4)*V)
    (phase : (3^(n+2)*V)%4=3) : Converges (X a) ↔ Converges (Y a) := by
  have E := merge pos ha phase
  have H := converges_shift (X a) (n+6)
  rw [E] at H
  exact H.symm.trans (converges_shift (Y a) (n+6))

theorem exclude {a n V : Nat} (pos : 0<V) (ha : X a+2=2^(n+4)*V)
    (phase : (3^(n+2)*V)%4=3) (rev : Bool) : ¬Minimal a rev := by
  intro h
  have e := both pos ha phase
  have B := h.1
  cases rev <;> simp [Bad] at B
  · exact B.2 (e.mp B.1)
  · exact B.2 (e.mpr B.1)
end ShadowOrientedD2Merge
