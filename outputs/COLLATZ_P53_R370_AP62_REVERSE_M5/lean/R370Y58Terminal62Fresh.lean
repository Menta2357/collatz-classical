import R370ReserveXVeto62
import R370ReserveShiftedSeedActive

namespace R370Y58Terminal62Fresh
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted R370Y58Height
open R370Y58Terminal62 (A)
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem phaseA : A=a.at (4*386) := by decide +kernel
private theorem phaseJ : R370Y58Terminal62.J=j.at (4*386) := by decide +kernel

private theorem previousCutOff (h r z : Nat) (positive : 1 ≤ h) (good : R370Y58Residue6.Guard h r z) :
    ¬ R370Y58232.Cut (a.at (4*r)) := by
  rintro ⟨u,eq⟩
  have rep : r = 64*u := by
    dsimp only [a,R370Y58232.a,Prog.at] at eq
    omega
  have oldMod : center r % 4 = 2 := by
    rw [rep]
    unfold center
    omega
  obtain ⟨b,he,_⟩ := good
  cases h with
  | zero => omega
  | succ k =>
    have div : 4 ∣ center r := by
      refine ⟨4^k*b, ?_⟩
      rw [he, Nat.pow_succ]
      ac_rfl
    have H := Nat.mod_eq_zero_of_dvd div
    omega

private theorem previousRowOff (w : Nat) : ¬R370Y58.Cut (a.at w) := by
  rintro ⟨u,eq⟩
  have p : a.at w % 2187 = 1890 := by
    dsimp [a,Prog.at]; omega
  have q : R370Y58.a.at u % 2187 = 459 := by
    dsimp [R370Y58.a,Prog.at]; omega
  rw [eq,q] at p
  contradiction

private theorem priorFresh (h r z : Nat) (positive : 1 ≤ h) (good : R370Y58Residue6.Guard h r z) :
    LiveNow (a.at (4*r)) ∧ ¬R370Y58HeightActive.Prior (a.at (4*r)) := by
  have old := R370Y58HeightJob106.originFresh (4*r)
  refine ⟨old.1, ?_⟩
  intro hit
  change (Job106Phase1021Gap3HeightDelta.Updated (a.at (4*r)) ∨
    R370Y58.Cut (a.at (4*r))) ∨ R370Y58232.Cut (a.at (4*r)) at hit
  rcases hit with (hit | row) | zero
  · exact old.2 hit
  · exact previousRowOff (4*r) row
  · exact previousCutOff h r z positive good zero

private theorem gA : R370Y58Complement.Guard 1 386 30 :=
  ⟨47761606091152665034,by decide +kernel,by decide +kernel⟩

private theorem distinct (k z : Nat) (g : R370Y58Complement.Guard k 386 z)
    (hz : z%4=2) : z=30 := by
  have H := R370Y58Complement.heightUnique 1 386 30 k z gA g (by decide) hz
  subst k
  obtain ⟨b,eb,pb⟩ := gA
  obtain ⟨c,ec,pc⟩ := g
  have same := Nat.eq_of_mul_eq_mul_left (by decide : 0<4^1) (eb.symm.trans ec)
  rw [same,pc] at pb
  exact pb

private theorem reduceMod (h r M z : Nat) (div : 64 ∣ M)
    (g : ∃ b, center r=4^h*b ∧ (3^h*b)%M=z) :
    R370Y58Complement.Guard h r (z%64) := by
  obtain ⟨b,eq,p⟩ := g
  refine ⟨b,eq,?_⟩
  have H := congrArg (fun x : Nat => x%64) p
  change (3^h*b%M)%64=z%64 at H
  rwa [Nat.mod_mod_of_dvd _ div] at H

private theorem parameter {r : Nat} (eq : A=a.at (4*r)) : r=386 := by
  dsimp [A,a,Prog.at] at eq
  omega

private theorem before7046 : LiveNow A ∧ ¬R370Y58_7046.Updated A := by
  have old := priorFresh 1 386 1374 (by decide)
    ⟨47761606091152665034,by decide +kernel,by decide +kernel⟩
  refine ⟨by rw [phaseA]; exact old.1,?_⟩
  intro hit
  change (((((R370Y58HeightActive.Prior A ∨ R370Y58HeightActive.Cut A) ∨
    Gap3PrincipalAfterHeight.Added A) ∨ R370Y58Complement.Cut A) ∨ R370Y58Residue6.Cut A) ∨
    R370Y58Return1414.Cut A) ∨ R370Y58_7046.Cut A at hit
  rcases hit with ((((((p|height)|gap)|comp)|six)|ret)|last)
  · rw [phaseA] at p
    exact old.2 p
  · obtain ⟨k,s,_,g,eq⟩ := height
    have H := parameter eq
    subst s
    have E := distinct k 2 g (by decide)
    contradiction
  · have H := R370Y58ComplementRebase.supportResidue A gap.1
    change 261117=29693 at H
    contradiction
  · obtain ⟨k,s,z,_,hz,g,eq⟩ := comp
    have H := parameter eq
    subst s
    have zmod : z%4=2 := by unfold R370Y58Complement.Terminal at hz; omega
    have E := distinct k z g zmod
    unfold R370Y58Complement.Terminal at hz
    omega
  · obtain ⟨k,s,_,g,eq⟩ := six
    have H := parameter eq
    subst s
    have E := distinct k 6 (R370Y58Residue6.guard64 k 386 g) (by decide)
    contradiction
  · obtain ⟨k,l,s,z,_,_,g,eq⟩ := ret
    have H := parameter eq
    subst s
    have E := distinct k 6
      (R370Y58Return1414.guard64 k 386 (R370Y58Return1414.outerGuard k l 386 z g)) (by decide)
    contradiction
  · obtain ⟨k,s,_,g,eq⟩ := last
    have H := parameter eq
    subst s
    have E := distinct k 6
      (R370Y58_7046.guard64 k 386 (R370Y58_7046.outerGuard k 386 g)) (by decide)
    contradiction

private theorem sourceBefore7046 : LiveNow R370Y58Terminal62.J ∧ ¬R370Y58_7046.Updated R370Y58Terminal62.J := by
  rw [phaseJ]
  exact R370Y58_7046.sourceRetained (4*386)

private theorem offScaleA : ¬R370Scale2RouterActive.Cut A := by
  rintro ⟨p,hp,r,_,_,v,eq⟩
  have data : NexoR370Scale2Router.routes.all
      (fun p => decide ((A/27)%p.d ≠ p.a%p.d))=true := by decide +kernel
  have avoid := of_decide_eq_true (List.all_eq_true.mp data p hp)
  have E := congrArg (fun n : Nat => n/27%p.d) eq
  change A/27%p.d=(27*(p.a+p.d*r)+27*p.d*27*v)/27%p.d at E
  have X : 27*(p.a+p.d*r)+27*p.d*27*v=27*(p.a+p.d*(r+27*v)) := by
    simp only [Nat.mul_add]
    ac_rfl
  rw [X,Nat.mul_comm 27,Nat.mul_div_cancel _ (by decide : 0<27),
    Nat.add_mul_mod_self_left] at E
  exact avoid E

private theorem offScaleJ : ¬R370Scale2RouterActive.Cut R370Y58Terminal62.J := by
  rintro ⟨p,_,r,_,_,v,eq⟩
  have H := congrArg (fun n : Nat => n%27) eq
  simp [R370Y58Terminal62.J,NexoR370Scale2Router.O,Prog.at,Nat.add_mod,Nat.mul_mod] at H


private theorem offH94A : ¬R370Anchor7H94.Updated A := by
  rintro (old|⟨w,E⟩)
  · exact before7046.2 old
  · dsimp [A,NexoAnchor7H94.O94,Prog.at] at E
    omega
private theorem offH69A : ¬R370Anchor7Height69.Updated A := by
  rintro (old|⟨v,z,E,_,_⟩)
  · exact offH94A old
  · dsimp [A,NexoAnchor7Height.O,NexoPhase1021Gap15Direct.O,Prog.at] at E
    omega
private theorem fresh997BeforeA : LiveNow A ∧ ¬R370Anchor7Height63.Updated A := by
  refine ⟨before7046.1,?_⟩
  rintro (old|⟨v,z,E,_,_⟩)
  · exact offH69A old
  · dsimp [A,NexoAnchor7Height.O,NexoPhase1021Gap15Direct.O,Prog.at] at E
    omega
private theorem notStrictLowA : ¬ShadowBurdaRational13StrictLowNet.Guard A := by
  rintro ⟨_,_,f,fm,s,p,v,x,eq,hp,_,_,EE,RR⟩
  have cert : ShadowBurdaRational13.entries.all
      (fun e => decide ((A%2048)%Nat.gcd e.root.d 2048 ≠ e.root.a%Nat.gcd e.root.d 2048))=true :=
    by decide +kernel
  exact P53Three.affineAvoid (t:=s) (Ne.symm (of_decide_eq_true (List.all_eq_true.mp cert f fm)))
    (congrArg (fun k : Nat => k%2048) eq.symm)
private theorem notStrict127A : ¬BurdaStrict127Delta.Added A := by
  rintro ⟨⟨_,_,t,u,w,E,_,_⟩,_,_⟩
  dsimp [A,ShadowBurdaRational13Strict.row127,Prog.at] at E
  omega
private theorem fresh997A : LiveNow A ∧ ¬R370BurdaStrictJoint.Updated A := by
  refine ⟨fresh997BeforeA.1,?_⟩
  rintro (old|low|high)
  · exact fresh997BeforeA.2 old
  · exact notStrictLowA low
  · exact notStrict127A high
private theorem notQ5A : ¬NexoBurdaQ5.Guard A := by
  rintro ⟨f,fm,s,u,w,l,eq,_,E,_,_,_⟩
  have cert : ShadowBurdaRational13.entries.all
      (fun e => decide ((A%2048)%Nat.gcd e.root.d 2048 ≠ e.root.a%Nat.gcd e.root.d 2048))=true :=
    by decide +kernel
  exact P53Three.affineAvoid (t:=s) (Ne.symm (of_decide_eq_true (List.all_eq_true.mp cert f fm)))
    (congrArg (fun k : Nat => k%2048) eq.symm)
private theorem freshQ5A : LiveNow A ∧ ¬R370BurdaQ5.Updated A := by
  refine ⟨fresh997A.1,?_⟩
  rintro (old|q5)
  · exact fresh997A.2 old
  · exact notQ5A q5
private theorem freshDirect33A : LiveNow A ∧ ¬R370232Direct33Active.Updated A := by
  refine ⟨freshQ5A.1,?_⟩
  rintro (old|⟨v,E⟩)
  · exact freshQ5A.2 old
  · dsimp [A,NexoR370232Direct33.O,Prog.at] at E
    omega
theorem freshScaleA : LiveNow A ∧ ¬R370Scale2RouterActive.Updated A :=
  ⟨freshDirect33A.1,fun H => H.elim freshDirect33A.2 offScaleA⟩

theorem freshA : LiveNow A ∧ ¬R370ReserveShiftedSeedActive.Updated A := by
  refine ⟨freshScaleA.1,?_⟩
  rintro (((old|odd)|mid)|res)
  · exact freshScaleA.2 old
  · exact R370Y58Terminal62.pointOddA odd
  · exact R370Y58Terminal62.pointMiddleA mid
  · exact R370ReserveXVeto62.noCutA res

private theorem offH94J : ¬R370Anchor7H94.Updated R370Y58Terminal62.J := by
  rintro (old|⟨w,E⟩)
  · exact sourceBefore7046.2 old
  · dsimp [R370Y58Terminal62.J,NexoAnchor7H94.O94,Prog.at] at E
    omega
private theorem offH69J : ¬R370Anchor7Height69.Updated R370Y58Terminal62.J := by
  rintro (old|⟨v,z,E,_,_⟩)
  · exact offH94J old
  · dsimp [R370Y58Terminal62.J,NexoAnchor7Height.O,NexoPhase1021Gap15Direct.O,Prog.at] at E
    omega
private theorem fresh997BeforeJ : LiveNow R370Y58Terminal62.J ∧ ¬R370Anchor7Height63.Updated R370Y58Terminal62.J := by
  refine ⟨sourceBefore7046.1,?_⟩
  rintro (old|⟨v,z,E,_,_⟩)
  · exact offH69J old
  · dsimp [R370Y58Terminal62.J,NexoAnchor7Height.O,NexoPhase1021Gap15Direct.O,Prog.at] at E
    omega
private theorem notStrictLowJ : ¬ShadowBurdaRational13StrictLowNet.Guard R370Y58Terminal62.J := by
  rintro ⟨_,_,f,fm,s,p,v,x,eq,hp,_,_,EE,RR⟩
  have cert : ShadowBurdaRational13.entries.all
      (fun e => decide ((R370Y58Terminal62.J%2048)%Nat.gcd e.root.d 2048 ≠ e.root.a%Nat.gcd e.root.d 2048))=true :=
    by decide +kernel
  exact P53Three.affineAvoid (t:=s) (Ne.symm (of_decide_eq_true (List.all_eq_true.mp cert f fm)))
    (congrArg (fun k : Nat => k%2048) eq.symm)
private theorem notStrict127J : ¬BurdaStrict127Delta.Added R370Y58Terminal62.J := by
  rintro ⟨⟨_,_,t,u,w,E,_,_⟩,_,_⟩
  dsimp [R370Y58Terminal62.J,ShadowBurdaRational13Strict.row127,Prog.at] at E
  omega
private theorem fresh997J : LiveNow R370Y58Terminal62.J ∧ ¬R370BurdaStrictJoint.Updated R370Y58Terminal62.J := by
  refine ⟨fresh997BeforeJ.1,?_⟩
  rintro (old|low|high)
  · exact fresh997BeforeJ.2 old
  · exact notStrictLowJ low
  · exact notStrict127J high
private theorem notQ5J : ¬NexoBurdaQ5.Guard R370Y58Terminal62.J := by
  rintro ⟨f,fm,s,u,w,l,eq,_,E,_,_,_⟩
  have cert : ShadowBurdaRational13.entries.all
      (fun e => decide ((R370Y58Terminal62.J%2048)%Nat.gcd e.root.d 2048 ≠ e.root.a%Nat.gcd e.root.d 2048))=true :=
    by decide +kernel
  exact P53Three.affineAvoid (t:=s) (Ne.symm (of_decide_eq_true (List.all_eq_true.mp cert f fm)))
    (congrArg (fun k : Nat => k%2048) eq.symm)
private theorem freshQ5J : LiveNow R370Y58Terminal62.J ∧ ¬R370BurdaQ5.Updated R370Y58Terminal62.J := by
  refine ⟨fresh997J.1,?_⟩
  rintro (old|q5)
  · exact fresh997J.2 old
  · exact notQ5J q5
private theorem freshDirect33J : LiveNow R370Y58Terminal62.J ∧ ¬R370232Direct33Active.Updated R370Y58Terminal62.J := by
  refine ⟨freshQ5J.1,?_⟩
  rintro (old|⟨v,E⟩)
  · exact freshQ5J.2 old
  · dsimp [R370Y58Terminal62.J,NexoR370232Direct33.O,Prog.at] at E
    omega
theorem freshScaleJ : LiveNow R370Y58Terminal62.J ∧ ¬R370Scale2RouterActive.Updated R370Y58Terminal62.J :=
  ⟨freshDirect33J.1,fun H => H.elim freshDirect33J.2 offScaleJ⟩

theorem freshJ : LiveNow R370Y58Terminal62.J ∧ ¬R370ReserveShiftedSeedActive.Updated R370Y58Terminal62.J := by
  refine ⟨freshScaleJ.1,?_⟩
  rintro (((old|odd)|mid)|res)
  · exact freshScaleJ.2 old
  · exact R370Y58Terminal62.pointOddJ odd
  · exact R370Y58Terminal62.pointMiddleJ mid
  · exact R370ReserveXVeto62.noCutJ res

theorem remaining_iff :
    R370ReserveShiftedSeedActive.Remaining ↔ Rest R370Y58Terminal62.PointUpdated :=
  R370Y58Terminal62.pointRemaining freshJ.1 freshJ.2

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ Rest R370Y58Terminal62.PointUpdated :=
  R370ReserveShiftedSeedActive.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬R370ReserveShiftedSeedActive.Updated i ∧ R370Y58Terminal62.PointUpdated i)
      ↔ i=A :=
  R370Y58Terminal62.pointExactDelta freshA.1 freshA.2 i

theorem witness :
    LiveNow A ∧ ¬R370ReserveShiftedSeedActive.Updated A ∧ R370Y58Terminal62.PointUpdated A :=
  (exact_delta A).mpr rfl

end R370Y58Terminal62Fresh
