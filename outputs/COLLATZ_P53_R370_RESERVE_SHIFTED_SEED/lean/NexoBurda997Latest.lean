import R370232Direct33Active
import R370BurdaQ5
import NexoBurda997Fresh
namespace NexoBurda997Latest
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open NexoBurda997Fresh (i ratPos)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem noO (v : Nat) (E : i=NexoPhase1021Gap15Direct.O.at v) : False := by
  dsimp [i,NexoPhase1021Gap15Direct.O,Prog.at] at E
  omega
theorem after103 : LiveNow i ∧ ¬Job103Phase1021Gap15Delta.Updated i := by
  refine ⟨NexoBurda997Fresh.after102.1,?_⟩
  rintro (old|hit)
  · exact NexoBurda997Fresh.after102.2 old
  · obtain ⟨v,a,z,q,E,F,G⟩ := hit.1
    exact noO v E
theorem after104 : LiveNow i ∧ ¬Job104Phase1021Gap15EvenDelta.Updated i := by
  refine ⟨after103.1,?_⟩
  rintro (old|hit)
  · exact after103.2 old
  · obtain ⟨v,a,z,q,E,F,G⟩ := hit.1
    exact noO v E
theorem after105 : LiveNow i ∧ ¬Job105Phase1021Gap3ProjectionDelta.Updated i := by
  refine ⟨after104.1,?_⟩
  rintro (old|hit)
  · exact after104.2 old
  · obtain ⟨v,k,h,m,b,E,F,hh,hm,G,C,T,ec⟩ := hit.1
    exact noO v E
theorem after106 : LiveNow i ∧ ¬Job106Phase1021Gap3HeightDelta.Updated i := by
  refine ⟨after105.1,?_⟩
  rintro (old|hit)
  · exact after105.2 old
  · obtain ⟨v,a,z,k,h,m,b,E,ha,F,G,hh,hm,E2,C,T,ec⟩ := hit.1
    exact noO v E
theorem notHeight (w : Nat) : i ≠ R370Y58Height.a.at w := by
  intro E
  have P := congrArg (fun x : Nat => x%262144) E
  dsimp [i,R370Y58Height.a,Prog.at] at P
  omega
theorem priorHeight : ¬R370Y58HeightActive.Prior i := by
  change ¬((Job106Phase1021Gap3HeightDelta.Updated i ∨ R370Y58.Cut i) ∨ R370Y58232.Cut i)
  rintro ((old|⟨t,E⟩)|⟨t,E⟩)
  · exact after106.2 old
  · have P := congrArg (fun x : Nat => x%262144) E
    dsimp [i,R370Y58.a,Prog.at] at P
    omega
  · have P := congrArg (fun x : Nat => x%262144) E
    dsimp [i,R370Y58232.a,Prog.at] at P
    omega
theorem offHeight : ¬R370Y58HeightActive.Updated i := by
  rintro (old|⟨h,r,_,_,E⟩)
  · exact priorHeight old
  · exact notHeight _ E
theorem offGapPrincipal : ¬Gap3PrincipalAfterHeight.Updated i := by
  rintro (old|hit)
  · exact offHeight old
  · obtain ⟨v,a,z,t,E,F,G⟩ := hit.1
    exact noO v E
theorem offComplement : ¬R370Y58ComplementRebase.Updated i := by
  rintro (old|⟨h,r,z,_,_,_,E⟩)
  · exact offGapPrincipal old
  · exact notHeight _ E
theorem offResidue6 : ¬R370Y58Residue6.Updated i := by
  rintro (old|⟨h,r,_,_,E⟩)
  · exact offComplement old
  · exact notHeight _ E
theorem offReturn1414 : ¬R370Y58Return1414.Updated i := by
  rintro (old|⟨h,l,r,z,_,_,_,E⟩)
  · exact offResidue6 old
  · exact notHeight _ E
theorem fresh : LiveNow i ∧ ¬R370Y58_7046.Updated i := by
  refine ⟨after106.1,?_⟩
  rintro (old|⟨h,r,_,_,E⟩)
  · exact offReturn1414 old
  · exact notHeight _ E
theorem offH94 : ¬R370Anchor7H94.Updated i := by
  rintro (old|⟨w,E⟩)
  · exact fresh.2 old
  · dsimp [i,NexoAnchor7H94.O94,Prog.at] at E
    omega
theorem offH69 : ¬R370Anchor7Height69.Updated i := by
  rintro (old|⟨v,z,E,_,_⟩)
  · exact offH94 old
  · exact noO v E
theorem fresh997Before : LiveNow i ∧ ¬R370Anchor7Height63.Updated i := by
  refine ⟨fresh.1,?_⟩
  rintro (old|⟨v,z,E,_,_⟩)
  · exact offH69 old
  · exact noO v E
theorem notStrictLow : ¬ShadowBurdaRational13StrictLowNet.Guard i := by
  rintro ⟨_,_,f,fm,s,p,v,x,eq,hp,_,_,EE,RR⟩
  exact ratPos f fm s p v eq (by omega) EE
theorem notStrict127 : ¬BurdaStrict127Delta.Added i := by
  rintro ⟨⟨_,_,t,u,w,E,_,_⟩,_,_⟩
  dsimp [i,ShadowBurdaRational13Strict.row127,Prog.at] at E
  omega
theorem fresh997 : LiveNow i ∧ ¬R370BurdaStrictJoint.Updated i := by
  refine ⟨fresh997Before.1,?_⟩
  rintro (old|low|high)
  · exact fresh997Before.2 old
  · exact notStrictLow low
  · exact notStrict127 high
theorem notQ5 : ¬NexoBurdaQ5.Guard i := by
  rintro ⟨f,fm,s,u,w,l,eq,_,E,_,_,_⟩
  exact ratPos f fm s 5 u eq (by decide) E
theorem freshQ5 : LiveNow i ∧ ¬R370BurdaQ5.Updated i := by
  refine ⟨fresh997.1,?_⟩
  rintro (old|q5)
  · exact fresh997.2 old
  · exact notQ5 q5
#print axioms freshQ5
theorem freshDirect33 : LiveNow i ∧ ¬R370232Direct33Active.Updated i := by
  refine ⟨freshQ5.1,?_⟩
  rintro (old|⟨v,E⟩)
  · exact freshQ5.2 old
  · dsimp [i,NexoR370232Direct33.O,Prog.at] at E
    omega
#print axioms freshDirect33
end NexoBurda997Latest
#print axioms NexoBurda997Latest.fresh997
