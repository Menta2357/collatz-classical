import Q81RechargeAfterThree
import Q81OverflowStrong
import Q81RunTwoFrontier

namespace CollatzCharacterBridge.Q81RechargeDoseClosure

open StagedCylinder (Segment compose)
open TwosCompression (Twos)
open A2FirstCrossingFusion (Paid)
open A2CertifiedLanding (Landing PaidMeeting)
open Q81PureHighThree (Hop)

set_option maxHeartbeats 1300000
set_option maxRecDepth 15000

/-- Either a payment or a certified landing strictly below the high
checkpoint at which the whole connector started. -/
def Settled (N H : Nat) : Prop :=
  Paid N ∨ ∃ Y j S B, Segment N Y j S B ∧ Y<H ∧
    (Front4bB8Debt.Admitted N Y ∨ Landing N Y)

private theorem doseMono {T d k : Nat} (run : Twos T d) (before : k≤d) :
    orbit T d≤orbit T k := by
  induction d with
  | zero =>
    have e : k=0 := by omega
    exact e.symm ▸ Nat.le_refl _
  | succ d ih =>
    by_cases atEnd : k=d+1
    · exact atEnd.symm ▸ Nat.le_refl _
    · have edge := run d (by omega)
      have reduced : orbit T (d+1)≤orbit T d := by omega
      exact Nat.le_trans reduced (ih (fun i hi => run i (by omega)) (by omega))

private theorem dosePhase {T d : Nat} (initial : T%3=1) (run : Twos T d) :
    (orbit T d)%3=1 := by
  cases d with
  | zero => exact initial
  | succ d =>
    have e := run d (by omega)
    omega

/-- Consume the whole finite dose bank after the weak interruption.
The last rank is compared to H even when the last one raises height. -/
theorem finish_bank {N H T j S B : Nat} (big : 32≤N) (high : 27*N+23≤4*H)
    (phase : T%9=4) (cap : 2*T<9*N) (origin : Segment N T j S B)
    (tp : 0<T) (to : T%2=1) : Settled N H := by
  by_cases low : T<N
  · exact Or.inl (Or.inl ⟨T,_,_,_,tp,to,low,origin⟩)
  obtain ⟨d,a,run,live,other,edge⟩ := Q81RunTwoFrontier.firstOther T (by omega) to
  let V := orbit T d
  let Y := step V
  have vPhase : V%3=1 := dosePhase (by omega) run
  have vLe : V≤T := doseMono (k:=0) run (by omega)
  have interim := A2LongDosePhysicalWordBridge.twos_segment_of_word tp to run
  have fromV : Segment N V (j+d) (S+2*d) (3^d*B+2^S*(4^d-3^d)) :=
    compose origin interim
  have full := compose fromV edge
  by_cases one : a=1
  · have book : 2*Y=3*V+1 := by simpa only [one,Nat.pow_one] using edge.book
    have below : Y<H := by omega
    by_cases cheap : Y<N
    · exact Or.inl (Or.inl ⟨Y,_,_,_,step_pos V,step_odd V,cheap,full⟩)
    exact Or.inr ⟨Y,_,_,_,full,below,Or.inl ⟨by omega,by omega,step_odd V,by omega⟩⟩
  have strong : 3≤a := by omega
  by_cases affordable : V<4*N+1
  · exact Or.inl (Or.inr (Q81HighConsumers.pay_quarter fromV edge strong affordable))
  by_cases fourth : 4≤a
  · have bound : 16*Y≤3*V+1 := by
      rw [←edge.book]
      exact Nat.mul_le_mul_right Y (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) fourth)
    exact Or.inl (Or.inl ⟨Y,_,_,_,step_pos V,step_odd V,by omega,full⟩)
  have eq : a=3 := by omega
  have book : 8*Y=3*V+1 := by simpa only [eq,Nat.reducePow] using edge.book
  have below : Y<H := by omega
  exact Or.inr ⟨Y,_,_,_,full,below,Or.inr
    (A2CertifiedLanding.reduce_window_certified (by omega) full (step_pos V) (step_odd V)
      (by omega))⟩

/-- After a pure high hop, an actual three followed by at most two
ones and a dose before the next six-N cut settles after the full bank.
The expensive eighth-source case is included. -/
theorem after_impure_three {N P H Q W T j S B jH SH BH r : Nat}
    (big : 32≤N) (origin : Segment N P j S B) (hop : Hop N P H)
    (fromH : Segment N H jH SH BH) (first : Segment H Q 1 3 1)
    (ones : Segment Q W r r (3^r-2^r)) (last : Segment W T 1 2 1)
    (short : r≤2) (still : W<6*N) : Settled N H := by
  by_cases paid : PaidMeeting N
  · exact Or.inl (Or.inr paid)
  obtain ⟨_,floor,cap,_,_,_⟩ := Q81RechargeAfterThree.unpaid_next_three origin hop first paid
  obtain ⟨phase,tCap,_,_,whole⟩ :=
    Q81RechargeAfterThree.break_dose_window fromH floor cap first ones last short still
  have terminal := A2Header.physical_endpoint last.physical
  exact finish_bank big floor phase tCap whole
    (terminal ▸ step_pos W) (terminal ▸ step_odd W)

end CollatzCharacterBridge.Q81RechargeDoseClosure
