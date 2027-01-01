import Q81RechargeDoseClosure

namespace CollatzCharacterBridge.Q81RechargeThreeDecision

open StagedCylinder (Segment compose)
open FixedSourceRun (Ones)
open Q81PureHighThree (Band Hop)
open Q81RechargeDoseClosure (Settled after_impure_three)

set_option maxHeartbeats 850000
set_option maxRecDepth 15000

/-- The immediate next pure hop retains its exact absolute book from N. -/
def NextPure (N H j S B : Nat) : Prop :=
  ∃ Z, Hop N H Z ∧
    (Segment N Z (j+3) (S+5) (27*B+2^S*49) ∨
     Segment N Z (j+4) (S+6) (81*B+2^S*179))

private theorem parts {x y a : Nat} (edge : Segment x y 1 a 1) :
    0<y ∧ y%2=1 := by
  rw [←A2Header.physical_endpoint edge.physical]
  exact ⟨step_pos _,step_odd _⟩

private theorem scale {x y a s : Nat} (edge : Segment x y 1 a 1) (more : s≤a) :
    2^s*y≤3*x+1 :=
  edge.book ▸ Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) more)

/-- Stop the ones run at the first next high pivot, when it has one. -/
private theorem before_break {N H V r j S B : Nat} (large : 32≤N) (high : Band N H)
    (origin : Segment N H j S B) (first : Segment H V 1 3 1)
    (ones : Ones V r) :
    NextPure N H j S B ∨ (r≤2 ∧ orbit V r<6*N) := by
  obtain ⟨vlo,vo⟩ := parts first
  obtain ⟨hlo,hcap⟩ := high
  have bookV : 8*V=3*H+1 := first.book
  by_cases plenty : 2≤r
  · have two : Segment V (orbit V 2) 2 2 5 :=
      A2HalfAdaptive.ones_segment V 2 vlo vo (fun i hi => ones i (by omega))
    have physicalTwo : Segment H (orbit V 2) 3 5 49 := compose first two
    have bookTwo : 32*orbit V 2=27*H+49 := physicalTwo.book
    by_cases atHeight : 6*N≤orbit V 2
    · have bounded : orbit V 2<9*N := by omega
      exact Or.inl ⟨_,⟨⟨hlo,hcap⟩,⟨atHeight,bounded⟩,V,first,Or.inl two⟩,
        Or.inl (compose origin physicalTwo)⟩
    by_cases enough : 3≤r
    · have three : Segment V (orbit V 3) 3 3 19 :=
        A2HalfAdaptive.ones_segment V 3 vlo vo (fun i hi => ones i (by omega))
      have physicalThree : Segment H (orbit V 3) 4 6 179 := compose first three
      have bookThree : 64*orbit V 3=81*H+179 := physicalThree.book
      have rises : 2*orbit V 3=3*orbit V 2+1 := (ones 2 (by omega)).symm
      have newHigh : 6*N≤orbit V 3 := by omega
      have bounded : orbit V 3<9*N := by omega
      exact Or.inl ⟨_,⟨⟨hlo,hcap⟩,⟨newHigh,bounded⟩,V,first,Or.inr three⟩,
        Or.inr (compose origin physicalThree)⟩
    have exactR : r=2 := by omega
    exact Or.inr ⟨by omega,by rw [exactR]; omega⟩
  have short : r=0 ∨ r=1 := by omega
  rcases short with zero|one
  · subst r
    change NextPure N H j S B ∨ (0≤2 ∧ V<6*N)
    exact Or.inr ⟨by decide,by omega⟩
  · subst r
    have bookOne : 2*orbit V 1=3*V+1 := (ones 0 (by decide)).symm
    exact Or.inr ⟨by decide,by omega⟩

private theorem settle_strong {N H W Q j S B a : Nat} (large : 32≤N)
    (high : 6*N≤H) (cap : W<6*N) (ready : W<4*N+1 ∨ W%3=2)
    (fromW : Segment N W j S B) (last : Segment W Q 1 a 1) (strong : 3≤a) :
    Settled N H := by
  have full := compose fromW last
  obtain ⟨qp,qo⟩ := parts last
  by_cases big : 5≤a
  · have below : 32*Q≤3*W+1 := scale last big
    exact Or.inl (Or.inl ⟨Q,_,_,_,qp,qo,by omega,full⟩)
  by_cases four : 4≤a
  · have bound : 16*Q≤3*W+1 := scale last four
    exact Or.inr ⟨Q,_,_,_,full,by omega,Or.inr
      (A2CertifiedLanding.reduce_window_certified (by omega) full qp qo (by omega))⟩
  have aEq : a=3 := by omega
  have balance : 8*Q=3*W+1 := by simpa only [aEq,Nat.reducePow] using last.book
  rcases ready with window|phase
  · exact Or.inl (Or.inr (Q81HighConsumers.pay_quarter fromW last strong window))
  by_cases bottom : Q<N
  · exact Or.inl (Or.inl ⟨Q,_,_,_,qp,qo,bottom,full⟩)
  exact Or.inr ⟨Q,_,_,_,full,by omega,Or.inl ⟨by omega,by omega,qo,by omega⟩⟩

/-- The real finite ones run after a three on a continued high chain either
reaches the next high pure hop, or its first rupture is already settled. -/
theorem decide_after_three {N P H V jP SP BP jH SH BH : Nat} (large : 32≤N)
    (fromP : Segment N P jP SP BP) (prev : Hop N P H)
    (fromH : Segment N H jH SH BH) (first : Segment H V 1 3 1) :
    Settled N H ∨ NextPure N H jH SH BH := by
  obtain ⟨vp,vo⟩ := parts first
  obtain ⟨r,a,ones,live,factor⟩ := A2HalfAdaptive.first_break V vo
  rcases before_break large prev.2.1 fromH first ones with pure|⟨short,below⟩
  · exact Or.inr pure
  let W := orbit V r
  let Q := orbit V (r+1)
  have last : Segment W Q 1 a 1 := ⟨
    A2Header.Physical.edge (orbit_pos _ vp _) (orbit_odd _ vo _)
      (orbit_pos _ vp _) (orbit_odd _ vo _) (by omega) factor,factor.symm⟩
  have onesBook := A2HalfAdaptive.ones_segment V r vp vo ones
  by_cases two : a=2
  · rw [two] at last
    exact Or.inl (after_impure_three large fromP prev fromH first onesBook last short below)
  have strong : 3≤a := by omega
  have wReady : W<4*N+1 ∨ W%3=2 := by
    by_cases none : r=0
    · left
      have wEq : W=V := by dsimp only [W]; rw [none]; rfl
      have vBook : 8*V=3*H+1 := first.book
      have upper := prev.2.1.2
      omega
    · right
      have lastOne := ones (r-1) (by omega)
      rw [show r-1+1=r by omega] at lastOne
      change 3*orbit V (r-1)+1=2*W at lastOne
      omega
  exact Or.inl (settle_strong large prev.2.1.1 below wReady
    (compose (compose fromH first) onesBook) last strong)

end CollatzCharacterBridge.Q81RechargeThreeDecision
