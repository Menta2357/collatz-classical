import Lean
namespace TailTerminalReverseBudgetSharp
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem kbound (k : Nat) (hk : k≤7) : 128*3^k≤2187*2^k := by
  have E : k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6∨k=7 := by omega
  rcases E with H|H|H|H|H|H|H|H <;> subst k <;> decide

private theorem hbound (h : Nat) (hh : 2≤h) : 64*3^(h+1)≤27*4^(h+1) := by
  let k := h-2
  have E : h+1=k+3 := by unfold k; omega
  rw [E,Nat.pow_add,Nat.pow_add,show (3:Nat)^3=27 by decide,show (4:Nat)^3=64 by decide]
  have L : (3:Nat)^k≤4^k := Nat.pow_le_pow_left (by decide) _
  calc
    64*(3^k*27)=(64*27)*3^k := by ac_rfl
    _≤(64*27)*4^k := Nat.mul_le_mul_left _ L
    _=27*(4^k*64) := by ac_rfl

-- Sharp numerical budget, conditional on the stronger physical router bound.
theorem numeric (h D A S j u k e i : Nat)
    (hh : 2≤h) (hk : k≤7) (hs : 260≤S) (sj : S<j)
    (es : S=2+4^(h+1)*D) (ea : A=2+3^(h+1)*D)
    (sharp : 32*u≤9*A+5) (eu : u+1=2^k*e) (eq : 3^k*e=12*i+9) :
    96*(2*i+1)<17*(2*j+1) ∧ 4096*(2*i+1)<729*(2*j+1) := by
  have K := Nat.mul_le_mul_right e (kbound k hk)
  rw [Nat.mul_assoc,Nat.mul_assoc,←eu,eq] at K
  have H := Nat.mul_le_mul_right D (hbound h hh)
  rw [Nat.mul_assoc,Nat.mul_assoc] at H
  have H' : 64*(A-2)≤27*(S-2) := by omega
  have L : 262144*(12*i+9) ≤ 531441*S+6635358 := by omega
  have B : 531441*S+6635358≤557056*S := by omega
  have C := Nat.le_trans L B
  constructor <;> omega

theorem weightedOne (h D A S j u k e i w : Nat)
    (hh : 2≤h) (hk : k≤7) (hs : 260≤S) (sj : S<j)
    (es : S=2+4^(h+1)*D) (ea : A=2+3^(h+1)*D)
    (sharp : 32*u≤9*A+5) (eu : u+1=2^k*e) (eq : 3^k*e=12*i+9)
    (weight : 1≤w) : 4096*(2*i+1)<729*(w*(2*j+1)) := by
  have H := (numeric h D A S j u k e i hh hk hs sj es ea sharp eu eq).2
  have L := Nat.mul_le_mul_right (2*j+1) weight
  rw [Nat.one_mul] at L
  exact Nat.lt_of_lt_of_le H (Nat.mul_le_mul_left _ L)

theorem spikeGuard (i T : Nat) (eq : T=12*i+9) :
    i%32=3 ↔ T%384=45 := by omega
#print axioms numeric
#print axioms weightedOne
#print axioms spikeGuard
end TailTerminalReverseBudgetSharp
