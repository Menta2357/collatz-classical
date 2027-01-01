import ShadowOrientedNegativeCycleAllTails
namespace ShadowOrientedNegativePowerSharp
open ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 1500000

theorem chainTwo {a d : Nat} {rev : Bool} (LM : WMin a rev)
    (hd : 0<d) (k : Nat)
    (bound : 20*(27*(2^k*d))≤ShadowOrientedPrice43NarrowDual.score a rev) :
    Converges (27*d-1) ↔ Converges (27*(2^k*d)-1) := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    have H : 40*(27*d)≤ShadowOrientedPrice43NarrowDual.score a rev := by
      have P : 2≤2^(k+1) := by
        rw [Nat.pow_succ]
        have R : 1≤2^k := Nat.pow_pos (by decide)
        omega
      have L := Nat.mul_le_mul_right d P
      omega
    have E : 2^k*(2*d)=2^(k+1)*d := by rw [Nat.pow_succ,Nat.mul_assoc]
    have T := ShadowOrientedNegativePairV2.pair LM d hd H
    rw [←E] at bound ⊢
    have T0 : 2*(27*d)-1=27*(2*d)-1 := by omega
    rw [T0] at T
    exact T.trans (ih (by omega) bound)

theorem chainThree {a d : Nat} {rev : Bool} (LM : WMin a rev)
    (hd : 0<d) (k : Nat)
    (bound : 20*(27*(3^k*d))≤ShadowOrientedPrice43NarrowDual.score a rev) :
    Converges (27*d-1) ↔ Converges (27*(3^k*d)-1) := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    have H : 40*(27*d)≤ShadowOrientedPrice43NarrowDual.score a rev := by
      have P : 2≤3^(k+1) := by
        rw [Nat.pow_succ]
        have R : 1≤3^k := Nat.pow_pos (by decide)
        omega
      have L := Nat.mul_le_mul_right d P
      omega
    have E : 3^k*(3*d)=3^(k+1)*d := by rw [Nat.pow_succ,Nat.mul_assoc]
    have T := ShadowOrientedNegativePairV2.triple LM d hd H
    rw [←E] at bound ⊢
    have T0 : 3*(27*d)-1=27*(3*d)-1 := by omega
    rw [T0] at T
    exact T.trans (ih (by omega) bound)

/-- All independent exponents of 2 and 3, with cost bounded by the
larger endpoint; no parity restriction on the positive base d. -/
theorem chain {a d : Nat} {rev : Bool} (LM : WMin a rev)
    (hd : 0<d) (i j : Nat)
    (bound : 20*(27*(2^i*3^j*d))≤ShadowOrientedPrice43NarrowDual.score a rev) :
    Converges (27*d-1) ↔ Converges (27*(2^i*3^j*d)-1) := by
  have P : 1≤3^j := Nat.pow_pos (by decide)
  have L := Nat.mul_le_mul_right (2^i*d) P
  simp only [Nat.one_mul] at L
  rw [show 3^j*(2^i*d)=2^i*3^j*d by ac_rfl] at L
  have B : 20*(27*(2^i*d))≤ShadowOrientedPrice43NarrowDual.score a rev := by omega
  have x := chainTwo LM hd i B
  have E : 3^j*(2^i*d)=2^i*3^j*d := by ac_rfl
  rw [←E] at bound ⊢
  exact x.trans (chainThree LM (Nat.mul_pos (Nat.pow_pos (by decide)) hd) j bound)

theorem twoPowers {a d : Nat} {rev : Bool} (LM : WMin a rev)
    (hd : 0<d) (i j k l : Nat)
    (bound : 20*max (27*(2^i*3^j*d)) (27*(2^k*3^l*d))≤ShadowOrientedPrice43NarrowDual.score a rev) :
    Converges (27*(2^i*3^j*d)-1) ↔ Converges (27*(2^k*3^l*d)-1) := by
  have L : 20*(27*(2^i*3^j*d))≤ShadowOrientedPrice43NarrowDual.score a rev := by omega
  have R : 20*(27*(2^k*3^l*d))≤ShadowOrientedPrice43NarrowDual.score a rev := by omega
  exact (chain LM hd i j L).symm.trans (chain LM hd k l R)

end ShadowOrientedNegativePowerSharp
