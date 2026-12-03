import Front4bBReentry

namespace CollatzCharacterBridge.Front4bBReentry

open StagedCylinder (Segment compose)
open A2CertifiedLanding (PaidMeeting)
open A2FirstCrossingFusion (Paid)
open FixedSourceRun (Ones)

set_option maxHeartbeats 420000
set_option maxRecDepth 18000

private theorem lowWBook (t : Nat) :
    128*lift (87+162*t)=243*(137+256*t)+373 := by
  unfold lift
  omega

private theorem lowWPhase {W : Nat} (guard : W%1024=393) :
    (87+162*(W/256))%8=1 := by
  have split := Nat.mod_add_div W 1024
  rw [guard] at split
  omega

private theorem lowWMargin {N : Nat} (lower : 33≤N) :
    129140163*N+163377542<134217728*N := by omega

private theorem lowWPrice {N q v : Nat} (lower : 33≤N) (price : q<N)
    (book : 33554432*v=43046721*q+86321091) : 3*v+1<4*N := by
  apply Nat.lt_of_mul_lt_mul_left (a:=33554432)
  have affine : 33554432*(3*v+1)=129140163*q+292517705 := by
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm 33554432 3 v, book,
      ←Nat.mul_assoc, Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd]
  have rebased : 129140163*(q+1)+163377542=129140163*q+292517705 := by
    simp only [Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.reduceAdd]
  calc
    _ = _ := affine.trans rebased.symm
    _ ≤ 129140163*N+163377542 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt price)) _
    _ < 134217728*N := lowWMargin lower
    _ = _ := by simp only [←Nat.mul_assoc,Nat.reduceMul]

/-- The weak W branch really returns with a larger cofactor. The whole
connector is (2,1,1,2,1), even when the next cut can be paid. -/
theorem lowWReentryGrowth {N q W j S B : Nat} (guard : W%256=137)
    (wBook : 262144*W=531441*q+939475) (history : Segment N W j S B) :
    let v := 87+162*(W/256)
    q<v ∧ 33554432*v=43046721*q+86321091 ∧
      Segment N (lift v) (j+5) (S+7) (243*B+2^S*373) := by
  dsimp only
  let v := 87+162*(W/256)
  change q<v ∧ 33554432*v=43046721*q+86321091 ∧
    Segment N (lift v) (j+5) (S+7) (243*B+2^S*373)
  have split := Nat.mod_add_div W 256
  rw [guard] at split
  have wo : W%2=1 := by
    have parity := Nat.mod_mod_of_dvd W (by decide : 2 ∣ 256)
    rw [guard] at parity
    exact parity.symm
  have wp : 0<W := by
    clear wBook history
    omega
  have lo : (lift v)%2=1 := by
    clear wBook history split guard wo wp
    dsimp [lift,v]
    omega
  have wordBook : 128*lift v=243*W+373 :=
    (lowWBook (W/256)).trans (congrArg (fun x => 243*x+373) split)
  have tail : Segment W (lift v) 5 7 373 :=
    A2SecondSwitchWordCompiler.compile_word [2,1,1,2,1] wp wo
      (by unfold lift; exact Nat.zero_lt_succ _) lo (by intro a ha; simp at ha; omega) wordBook
  have shifted : 33554432*v=43046721*q+86321091 := by
    have scaled : 33554432*lift v=129140163*q+326072137 := calc
      _ = 262144*(128*lift v) := by rw [←Nat.mul_assoc]
      _ = 243*(262144*W)+97779712 := by
        rw [wordBook,Nat.mul_add]
        have rot : 262144*(243*W)=243*(262144*W) := by ac_rfl
        rw [rot]
      _ = _ := by rw [wBook,Nat.mul_add,Nat.add_assoc,←Nat.mul_assoc]
    have cancel : 3*(33554432*v)+67108864=3*(43046721*q+86321091)+67108864 := calc
      _ = 33554432*lift v := by
        unfold lift
        simp only [Nat.mul_add,Nat.mul_left_comm 33554432 3 v,Nat.reduceMul]
      _ = _ := scaled
      _ = _ := by rw [Nat.mul_add,Nat.add_assoc,←Nat.mul_assoc]
    exact Nat.mul_left_cancel (by decide) (Nat.add_right_cancel cancel)
  have growth : q<v := by
    apply Nat.lt_of_mul_lt_mul_left (a:=33554432)
    rw [shifted]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right q (by decide : 33554432≤43046721))
      (Nat.lt_add_of_pos_right (by decide))
  exact ⟨growth,shifted,compose history tail⟩

/-- A refinement of the increasing W branch pays by a quarter source.
The bound is derived from the old cofactor and the fixed N, even if the
new cofactor is no longer below N. -/
theorem lowWQuarter {N q W j S B : Nat} (large : 32≤N) (nodd : N%2=1)
    (price : q<N) (guard : W%1024=393)
    (wBook : 262144*W=531441*q+939475) (history : Segment N W j S B) :
    PaidMeeting N := by
  let v := 87+162*(W/256)
  have first : W%256=137 := by
    have residue := Nat.mod_mod_of_dvd W (by decide : 256 ∣ 1024)
    rw [guard] at residue
    exact residue.symm
  obtain ⟨_,nextBook,origin⟩ :=
    lowWReentryGrowth first wBook history
  change 33554432*v=43046721*q+86321091 at nextBook
  have phase : v%8=1 := lowWPhase guard
  have lower : 33≤N := by
    clear wBook history guard first phase nextBook origin
    omega
  have height : 3*v+1<4*N := lowWPrice lower price nextBook
  exact quarterLift phase height origin

/-- A smaller cofactor in the original B domain, together with both
reconstructed histories, ready to begin the next B block. -/
def ShadowBelow (N q : Nat) : Prop :=
  ∃ v Z Y W j S B, v<q ∧ v<N ∧ W%32=25 ∧ Y+4=3*Z ∧
    Segment v Z 7 11 6049 ∧ Segment (lift v) Y 7 11 5581 ∧
    Segment Y W 4 7 65 ∧ Segment N W j S B

/-- Joint consumer of the charged B reentry. The two residuals inherit
the strict bound of the old pivot; only ShadowBelow restores the B domain. -/
theorem routeAfterDrop {N q q' j S B : Nat} (large : 4831≤N)
    (old : 54≤q) (nodd : N%2=1) (price : q<N) (odd : q'%2=1)
    (margin : 16777216*q'≤14348907*q+24579393)
    (history : Segment N (lift q') j S B) :
    Paid N ∨ ShadowBelow N q ∨
      A2BoundedReducer.RemainingBelow N (lift q) ∨ Front4bB8Weak.FrontierBelow N (lift q) := by
  have drop : q'<q := by omega
  have low : q'<N := by omega
  by_cases nr : q'%1267650600228229401496703205376=1200938254910416386837907556691
  · have size : (2:Nat)^100=1267650600228229401496703205376 := by decide
    have nrGuard : q'%2^100=1200938254910416386837907556691 := by rw [size]; exact nr
    exact Or.inl (Or.inl (nr65Reentry (q:=q') large low nrGuard history))
  clear nr
  by_cases q81 : q'%32768=26901
  · exact Or.inl (Or.inr (q81Reentry (q:=q') low q81 history))
  clear q81
  by_cases quarter : q'%8=1 ∨ q'%64=29 ∨ q'%512=253
  · exact Or.inl (Or.inr (captureQuarterClasses odd nodd low history quarter))
  by_cases restart : q'%67108864=50556925
  · obtain ⟨v,Z,Y,W,lower,credit,phase,relation,aux,first,second,origin⟩ :=
      recoverShadow old price restart margin history
    exact Or.inr (Or.inl ⟨v,Z,Y,W,_,_,_,lower,credit,phase,relation,aux,first,second,origin⟩)
  clear quarter restart
  rcases captureOrRuptureTwo (q:=q') (by omega) odd low history with paid | _
  · exact Or.inl (Or.inr paid)
  rcases handoffUnderThree (Nat.le_trans (by decide : 32≤4831) large) odd low drop history with paid | residual
  · exact Or.inl paid
  · exact Or.inr (Or.inr residual)

/-- Compose the physical odd bank of B with the joint consumer. The
original book enters at V and its origin stays N in every alternative. -/
theorem oddReserveRoute {N q V j S B m D : Nat} (large : 4831≤N)
    (old : 54≤q) (nodd : N%2=1) (price : q<N) (count : 1≤m)
    (odd : D%2=1) (shape : V=1+2^(2*m+1)*D)
    (vBook : 2097152*V=4782969*q+10290283) (history : Segment N V j S B) :
    Paid N ∨ ShadowBelow N q ∨
      A2BoundedReducer.RemainingBelow N (lift q) ∨ Front4bB8Weak.FrontierBelow N (lift q) := by
  obtain ⟨oddQ,margin,cut⟩ := oddReserveReentry count odd shape vBook history
  exact routeAfterDrop large old nodd price oddQ margin cut

end CollatzCharacterBridge.Front4bBReentry
