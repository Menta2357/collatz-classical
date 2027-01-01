import ShadowOrientedPositiveShiftV2
namespace ShadowOrientedPositiveShiftSafeV2
open ShadowOrientedPositiveShiftV2 ShadowOrientedMinimum ShadowOrientedPrice43NarrowDual
open CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
set_option maxHeartbeats 1500000

def safe (s : ShiftRow) : Bool :=
  decide (13≤s.h ∧ s.r<8192 ∧ s.r≠8191 ∧ s.r≠5460)

theorem safeFull (s : ShiftRow) (ok : safe s=true) (t : Nat) (rev : Bool) :
    ShadowOrientedPrice43NarrowDual.score ((root s).at t) rev=4*value ((root s).at t) rev := by
  have P := of_decide_eq_true ok
  have E : 2^s.h=8192*2^(s.h-13) := by
    calc
      _ = 2^(13+(s.h-13)) := congrArg (fun x : Nat => 2^x) (by omega)
      _ = _ := by rw [Nat.pow_add,show (2:Nat)^13=8192 by decide]
  have R : ((root s).at t)%8192=s.r := by
    change (s.r+2^s.h*t)%8192=s.r
    rw [E,Nat.mul_assoc]
    omega
  cases rev
  · have N : ((root s).at t)%8192≠8191 := by rw [R]; exact P.2.2.1
    simp [ShadowOrientedPrice43NarrowDual.score,value,N]
  · have N : ((root s).at t)%8192≠5460 := by rw [R]; exact P.2.2.2
    simp [ShadowOrientedPrice43NarrowDual.score,value,N]

theorem excludeRow (s : ShiftRow) (ok : valid s=true) (guard : safe s=true)
    (n c : Nat) (hc : c%2=1) (rev : Bool) : ¬WMin ((root s).at (4^n*c)) rev :=
  ShadowOrientedPositiveShiftV2.exclude s ok n c hc rev (safeFull s guard _ rev)
end ShadowOrientedPositiveShiftSafeV2
