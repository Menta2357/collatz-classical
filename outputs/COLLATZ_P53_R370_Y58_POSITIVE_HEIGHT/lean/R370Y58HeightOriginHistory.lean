import Job100Phase1021Gap6Delta
import R370Y58HeightBase

namespace R370Y58HeightOriginBase
open CentralBridge Phase85Unweighted
open RebaseJointLast22GuardNo1873 (Delta)

set_option maxHeartbeats 0

private def a : Nat := 1131099875562376657917
private def ad : Nat := 7387029288794456064

private theorem sep (t b d s : Nat) (lt : b<d)
    (diff : a%Nat.gcd ad d ≠ b%Nat.gcd ad d) (eq : a+ad*t=b+d*s) : False := by
  apply P53Three.affineAvoid (t:=t) diff
  rw [eq, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
  exact Nat.mod_eq_of_lt lt

private theorem outsideV7 (t : Nat) : ¬PortV7TerminalWideUnion.Candidate (a+ad*t) := by
  rintro (terminal|⟨r,m,s,_,e⟩)
  · rcases terminal with ((((⟨s,e⟩|⟨s,e⟩)|⟨s,_,e⟩)|⟨s,e⟩)|⟨s,e⟩|⟨s,e⟩|⟨s,e⟩)
    · exact sep t _ _ s (by decide) (by decide +kernel) e
    · exact sep t _ _ s (by decide) (by decide +kernel) e
    · exact sep t _ _ s (by decide) (by decide +kernel) e
    · exact sep t _ _ s (by decide) (by decide +kernel) e
    · exact sep t _ _ s (by decide) (by decide +kernel) e
    · exact sep t _ _ s (by decide) (by decide +kernel) e
    · exact sep t _ _ s (by decide) (by decide +kernel) e
  · exact sep t _ _ (r+m*s) (by decide) (by decide +kernel) e

private theorem outsideDelta (t : Nat) : ¬Delta (a+ad*t) := by
  rintro ((v7|six|rank)|recent)
  · exact outsideV7 t v7
  · obtain ⟨p,s,e⟩ := six
    have phase := congrArg (fun i : Nat => i%2048) e
    cases p <;> simp only [a,ad,SixGate.origin] at phase <;> omega
  · obtain ⟨p,s,e⟩ := rank
    have phase := congrArg (fun i : Nat => i%2048) e
    cases p <;> simp only [a,ad,RankGate.origin] at phase <;> omega
  · rcases recent with ((⟨s,_,e⟩|⟨s,e⟩)|⟨s,e⟩|⟨s,e⟩|⟨s,e⟩|⟨s,e⟩)|⟨s,g,e⟩
    · exact sep t _ _ s (by decide) (by decide +kernel) e
    · exact sep t _ _ s (by decide) (by decide +kernel) e
    · exact sep t _ _ s (by decide) (by decide +kernel) e
    · exact sep t _ _ s (by decide) (by decide +kernel) e
    · exact sep t _ _ s (by decide) (by decide +kernel) e
    · exact sep t _ _ s (by decide) (by decide +kernel) e
    · unfold a ad JointGate92V7Last22Guard.edge22 at e
      omega

private theorem phase167 {i : Nat} (h : K17FirstTwo.Extra i) : i%2048=167 := by
  rcases h with (h|h|h|h)|⟨n,rfl⟩
  · exact V16K17.phase h
  · exact XHK17.phase h
  · exact PortXHK17.phase h
  · exact FiveXHK17.phase h
  · unfold PartitionK17.org InputK17.org
    omega

private theorem rest20 (t : Nat) : ¬J22Rest20Phase33FiveLeaf.Proposed (a+ad*t) := by
  rintro ⟨w,e⟩
  unfold a ad J22Rest20Phase33FiveLeaf.a J22Rest20Phase33FiveLeaf.ad at e
  omega


theorem fresh (t : Nat) : LiveNow (R370Y58Height.a.at t) ∧ ¬K17FirstTwo.Candidate (R370Y58Height.a.at t) := by
  change LiveNow (a+ad*t) ∧ ¬K17FirstTwo.Candidate (a+ad*t)
  have hist := NexoPhase1021Live.livePhase R370Y58Height.a t (by decide +kernel)
    (by decide +kernel) (R370Y58Height.aPhase t)
  change LiveNow (a+ad*t) ∧ ¬Joint1001.Candidate (a+ad*t) at hist
  have ph : (a+ad*t)%2048≠167 := by
    change (R370Y58Height.a.at t)%2048≠167
    rw [R370Y58Height.aPhase]
    decide
  refine ⟨hist.1,?_⟩
  rintro (((((old|bridge)|p20|p28)|delta)|joint)|first)
  · exact hist.2 ((LTwoK17.oldIff _).mp old |>.resolve_right (fun h => ph (LTwoK17.phaseAll h)))
  · exact rest20 t (J22Rest20Phase33FiveLeaf.bridge_subset _ bridge)
  · exact rest20 t p20
  · obtain ⟨w,_,e⟩ := p28
    unfold a ad J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad at e
    omega
  · exact outsideDelta t delta
  · exact ph (JointK17.phase joint)
  · exact ph (phase167 first)
#print axioms fresh
end R370Y58HeightOriginBase

namespace R370Y58HeightOriginHistory
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open P53Balance (NewDown newRank)
open Rest28Shadow34 (a ad m)
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
abbrev idx (u0 : Nat) := R370Y58Height.a.at u0
variable (u0 : Nat)
theorem phase : (idx u0)%2048=1021 := R370Y58Height.aPhase u0
theorem early : LiveNow (idx u0) ∧ ¬K17FirstTwo.Candidate (idx u0) := by
  exact R370Y58HeightOriginBase.fresh u0
theorem offRest (v : Nat) (E : (idx u0)=a+ad*v) : False := by
  dsimp only [idx,R370Y58Height.a,Prog.at,a,ad] at E
  omega
private theorem k16_phase {i : Nat} (h : K16Rest28Union.K16 i) : i%2048=167 := by
  rcases h with (⟨u,h,a,b,t,rfl,dom⟩|⟨u,h,a,b,t,l,rfl,hl,dom⟩)|⟨u,h,a,b,t,rfl,dom⟩ <;>
    dsimp [K16Q64.A,Prog.at] <;> omega



theorem outsideChange : ¬K16Rest28ChangeUnion.Candidate (idx u0) := by
  rintro (((((((((((((((old|kk|triple)|recursive)|varCut)|oddCut)|mixedCut)|mergeCut)|autoCut)|shadow)|heightCut)|sisterCut)|oddQ)|evenQ)|low)|val3)|changeCut)
  · exact (early u0).2 old
  · have h := k16_phase kk
    rw [(phase u0)] at h
    contradiction
  · obtain ⟨v,g,eq⟩ := triple
    exact (offRest u0) _ eq
  · obtain ⟨v,g,eq⟩ := recursive
    exact (offRest u0) _ eq
  · obtain ⟨v,g,eq⟩ := varCut
    exact (offRest u0) _ eq
  · obtain ⟨v,g,eq⟩ := oddCut
    exact (offRest u0) _ eq
  · obtain ⟨v,g,eq⟩ := mixedCut
    exact (offRest u0) _ eq
  · obtain ⟨v,g,eq⟩ := mergeCut
    exact (offRest u0) _ eq
  · obtain ⟨v,g,eq⟩ := autoCut
    exact (offRest u0) _ eq
  · obtain ⟨u,eq⟩ := shadow
    exact (offRest u0) _ eq
  · obtain ⟨v,g,eq⟩ := heightCut
    exact (offRest u0) _ eq
  · obtain ⟨v,g,eq⟩ := sisterCut
    exact (offRest u0) _ eq
  · obtain ⟨v,g,eq⟩ := oddQ
    exact (offRest u0) _ eq
  · obtain ⟨v,g,eq⟩ := evenQ
    exact (offRest u0) _ eq
  · obtain ⟨v,g,eq⟩ := low
    exact (offRest u0) _ eq
  · obtain ⟨v,g,eq⟩ := val3
    exact (offRest u0) _ eq
  · obtain ⟨v,g,eq⟩ := changeCut
    exact (offRest u0) _ eq
theorem outsideQ19 : ¬K16Rest28Q19Z1Union.Candidate (idx u0) := by
  rintro ((((((((change|⟨v,g,eq⟩|⟨v,g',eq'⟩)|⟨v,pr,eq⟩)|⟨u,pt,eq⟩)|⟨v,good,eq⟩)|⟨v,eq⟩)|⟨v,second,eq⟩)|⟨v,evenCut,eq⟩)|⟨v,z1,eq⟩)
  · exact (outsideChange u0) change
  · exact (offRest u0) _ eq
  · exact (offRest u0) _ eq'
  · exact (offRest u0) _ eq
  · exact (offRest u0) _ eq
  · exact (offRest u0) _ eq
  · have h := congrArg (fun z : Nat => z%2048) eq
    change (idx u0)%2048=K16PivotUnion.index v%2048 at h
    rw [(phase u0)] at h
    dsimp only [K16PivotUnion.index,K16Q64.A,Prog.at] at h
    omega
  · exact (offRest u0) _ eq
  · exact (offRest u0) _ eq
  · exact (offRest u0) _ eq
theorem same (t : Nat) (E : (idx u0)=Q19Second.org t) : False := by
  dsimp only [idx,R370Y58Height.a,Prog.at,Q19Second.org,Q19Second.u,Q19Mask.org,Q19Mask.w,a,ad] at E
  omega
theorem off167 (u : Nat) (E : (idx u0)=K16Q64.A.at u) : False := by
  have P := (phase u0)
  rw [E] at P
  simp only [K16Q64.A,Prog.at] at P
  omega
theorem offRepair : ¬RepairDelta.Updated (idx u0) := by
  intro h
  rcases h with (old|⟨t,g,eq⟩|⟨u,_,_,_,_,_,_,_,eq⟩)
  · rcases RepairNet.later old with ((prev|⟨t,g,eq⟩)|⟨u,_,_,_,_,eq,_⟩)|⟨t,eq,_⟩
    · exact (outsideQ19 u0) prev
    · exact (same u0) t eq
    · exact (off167 u0) u eq
    · exact (same u0) t eq
  · exact (same u0) t eq
  · exact (off167 u0) u eq
theorem offCompression : ¬CompressionDelta.Updated (idx u0) := by
  rintro (old|⟨s,G,E⟩)
  · exact (offRepair u0) old
  · exact (same u0) s E
theorem offIndependent : ¬Independent469Delta.Updated (idx u0) := by
  intro h
  have NP : (idx u0)%2048≠1175 := by rw [(phase u0)]; decide
  exact (offCompression u0) (MinYRecCommonMiddleFresh.beforeMiddle (idx u0) (.inr (phase u0)) ((MinYRecCommonLateFresh.beforeLate (idx u0) NP).mp h))
theorem witness : LiveNow (idx u0) ∧ ¬Job37CrossCycleChain229Delta.Updated (idx u0) := by
  refine ⟨(early u0).1,?_⟩
  intro h
  rcases h with (((((((((((((((old|h20)|h21)|h22)|h24)|h25)|h26)|h27)|h28)|h29)|h30)|h31)|h32)|h33)|h36)|h37)
  · exact (offIndependent u0) old
  · obtain ⟨⟨u,E⟩,_,_⟩:=h20
    exact (off167 u0) _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h21
    exact (same u0) _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h22
    exact (off167 u0) _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h24
    exact (off167 u0) _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h25
    exact (same u0) _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h26
    exact (off167 u0) _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h27
    exact (off167 u0) _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h28
    exact (off167 u0) _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h29
    exact (off167 u0) _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h30
    exact (off167 u0) _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h31
    exact (off167 u0) _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h32
    exact (off167 u0) _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h33
    exact (off167 u0) _ E
  · obtain ⟨⟨g,u,E⟩,_,_⟩:=h36
    exact (off167 u0) _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h37
    exact (off167 u0) _ E
theorem after38 : LiveNow (idx u0) ∧ ¬Job38Positive2Delta.Updated (idx u0) := by
  refine ⟨(witness u0).1,?_⟩
  rintro (old|hit)
  · exact (witness u0).2 old
  · rcases hit.1 with ⟨v,E⟩|⟨v,E⟩
    · exact (off167 u0) _ E
    · exact (same u0) _ E
theorem after39 : LiveNow (idx u0) ∧ ¬Job39HighShadowDelta.Updated (idx u0) := by
  refine ⟨(after38 u0).1,?_⟩
  rintro (old|hit)
  · exact (after38 u0).2 old
  · rcases hit.1 with ⟨v,E⟩|⟨v,E⟩
    · exact (off167 u0) _ E
    · exact (same u0) _ E
theorem after40 : LiveNow (idx u0) ∧ ¬Job40HighShadow13Delta.Updated (idx u0) := by
  refine ⟨(after39 u0).1,?_⟩
  rintro (old|hit)
  · exact (after39 u0).2 old
  · obtain ⟨v,_,E⟩ := hit.1
    exact (off167 u0) _ E
theorem after51 : LiveNow (idx u0) ∧ ¬Job51AllDelta.Updated (idx u0) := by
  refine ⟨(after40 u0).1,?_⟩
  intro h
  rcases h with (((((((((((old|h41)|h42)|h43)|h44)|h45)|h46)|h47)|h48)|h49)|h50)|h51)
  · exact (after40 u0).2 old
  · obtain ⟨⟨w,E⟩,_,_⟩ := h41
    exact (same u0) _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h42
    exact (off167 u0) _ E
  · obtain ⟨⟨w,E⟩,_,_⟩ := h43
    exact (off167 u0) _ E
  · obtain ⟨⟨w,E⟩,_,_⟩ := h44
    exact (off167 u0) _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h45
    exact (off167 u0) _ E
  · obtain ⟨⟨w,E⟩,_,_⟩ := h46
    exact (off167 u0) _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h47
    exact (off167 u0) _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h48
    exact (off167 u0) _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h49
    exact (off167 u0) _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h50
    exact (off167 u0) _ E
  · obtain ⟨⟨w,E⟩,_,_⟩ := h51
    exact (off167 u0) _ E
theorem after53 : LiveNow (idx u0) ∧ ¬Job53T45Delta1021.Updated (idx u0) := by
  refine ⟨(after51 u0).1,?_⟩
  rintro (old|hit)
  · exact (after51 u0).2 old
  · obtain ⟨⟨w,E⟩,_,_⟩ := hit
    exact (same u0) _ E
theorem after54 : LiveNow (idx u0) ∧ ¬Job54Offset17Delta1021.Updated (idx u0) := by
  refine ⟨(after53 u0).1,?_⟩
  rintro (old|hit)
  · exact (after53 u0).2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    exact (same u0) _ E
theorem after55 : LiveNow (idx u0) ∧ ¬Job55Gap54Delta1021.Updated (idx u0) := by
  refine ⟨(after54 u0).1,?_⟩
  rintro (old|hit)
  · exact (after54 u0).2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after56 : LiveNow (idx u0) ∧ ¬Job56Gap47Delta1021.Updated (idx u0) := by
  refine ⟨(after55 u0).1,?_⟩
  rintro (old|hit)
  · exact (after55 u0).2 old
  · obtain ⟨⟨e,he,c,hc,w,E⟩,_,_⟩ := hit
    exact (same u0) _ E
theorem after57 : LiveNow (idx u0) ∧ ¬Job57Gap14Delta1021.Updated (idx u0) := by
  refine ⟨(after56 u0).1,?_⟩
  rintro (old|hit)
  · exact (after56 u0).2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    exact (same u0) _ E
theorem after58 : LiveNow (idx u0) ∧ ¬Job58Gap8Delta1021.Updated (idx u0) := by
  refine ⟨(after57 u0).1,?_⟩
  rintro (old|hit)
  · exact (after57 u0).2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    exact (same u0) _ E
theorem after59 : LiveNow (idx u0) ∧ ¬Job59Run2Delta1021.Updated (idx u0) := by
  refine ⟨(after58 u0).1,?_⟩
  rintro (old|hit)
  · exact (after58 u0).2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    exact (same u0) _ E
theorem after60 : LiveNow (idx u0) ∧ ¬Job60ExtraEvenDelta1021.Updated (idx u0) := by
  refine ⟨(after59 u0).1,?_⟩
  rintro (old|hit)
  · exact (after59 u0).2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    exact (same u0) _ E
theorem after61 : LiveNow (idx u0) ∧ ¬Job61RedV41Delta1021.Updated (idx u0) := by
  refine ⟨(after60 u0).1,?_⟩
  rintro (old|hit)
  · exact (after60 u0).2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after62 : LiveNow (idx u0) ∧ ¬Job62ThreeEvenDelta1021.Updated (idx u0) := by
  refine ⟨(after61 u0).1,?_⟩
  rintro (old|hit)
  · exact (after61 u0).2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after63 : LiveNow (idx u0) ∧ ¬Job63ThreeEvenOddDelta1021.Updated (idx u0) := by
  refine ⟨(after62 u0).1,?_⟩
  rintro (old|hit)
  · exact (after62 u0).2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after64 : LiveNow (idx u0) ∧ ¬Job64RedV43Delta1021.Updated (idx u0) := by
  refine ⟨(after63 u0).1,?_⟩
  rintro (old|hit)
  · exact (after63 u0).2 old
  · obtain ⟨⟨row,mem,w,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after65 : LiveNow (idx u0) ∧ ¬Job65H9RationalDelta.Updated (idx u0) := by
  refine ⟨(after64 u0).1,?_⟩
  rintro (old|hit)
  · exact (after64 u0).2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after66 : LiveNow (idx u0) ∧ ¬Job66RedV44Delta1021.Updated (idx u0) := by
  refine ⟨(after65 u0).1,?_⟩
  rintro (old|hit)
  · exact (after65 u0).2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after67 : LiveNow (idx u0) ∧ ¬Job67RationalHeightDelta.Updated (idx u0) := by
  refine ⟨(after66 u0).1,?_⟩
  rintro (old|hit)
  · exact (after66 u0).2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after68 : LiveNow (idx u0) ∧ ¬Job68RedV45Delta1021.Updated (idx u0) := by
  refine ⟨(after67 u0).1,?_⟩
  rintro (old|hit)
  · exact (after67 u0).2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after69 : LiveNow (idx u0) ∧ ¬Job69RedRecutDelta1021.Updated (idx u0) := by
  refine ⟨(after68 u0).1,?_⟩
  rintro (old|hit)
  · exact (after68 u0).2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after70 : LiveNow (idx u0) ∧ ¬Job70RedV47Delta1021.Updated (idx u0) := by
  refine ⟨(after69 u0).1,?_⟩
  rintro (old|hit)
  · exact (after69 u0).2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after71 : LiveNow (idx u0) ∧ ¬Job71RedV47JointDelta1021.Updated (idx u0) := by
  refine ⟨(after70 u0).1,?_⟩
  rintro (old|hit)
  · exact (after70 u0).2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after72 : LiveNow (idx u0) ∧ ¬Job72RedV48Delta1021.Updated (idx u0) := by
  refine ⟨(after71 u0).1,?_⟩
  rintro (old|hit)
  · exact (after71 u0).2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after73 : LiveNow (idx u0) ∧ ¬Job73RedV49Delta1021.Updated (idx u0) := by
  refine ⟨(after72 u0).1,?_⟩
  rintro (old|hit)
  · exact (after72 u0).2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after74 : LiveNow (idx u0) ∧ ¬Job74RedV50Delta1021.Updated (idx u0) := by
  refine ⟨(after73 u0).1,?_⟩
  rintro (old|hit)
  · exact (after73 u0).2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after75 : LiveNow (idx u0) ∧ ¬Job75RedV51Delta1021.Updated (idx u0) := by
  refine ⟨(after74 u0).1,?_⟩
  rintro (old|hit)
  · exact (after74 u0).2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after76 : LiveNow (idx u0) ∧ ¬Job76RedV52Delta1021.Updated (idx u0) := by
  refine ⟨(after75 u0).1,?_⟩
  rintro (old|hit)
  · exact (after75 u0).2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after77 : LiveNow (idx u0) ∧ ¬Job77V73DirectDelta1021.Updated (idx u0) := by
  refine ⟨(after76 u0).1,?_⟩
  rintro (old|hit)
  · exact (after76 u0).2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after78 : LiveNow (idx u0) ∧ ¬Job78V75DirectDelta1021.Updated (idx u0) := by
  refine ⟨(after77 u0).1,?_⟩
  rintro (old|hit)
  · exact (after77 u0).2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after79 : LiveNow (idx u0) ∧ ¬Job79V76WideDelta1021.Updated (idx u0) := by
  refine ⟨(after78 u0).1,?_⟩
  rintro (old|hit)
  · exact (after78 u0).2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after80 : LiveNow (idx u0) ∧ ¬Job80V77UnionDelta1021.Updated (idx u0) := by
  refine ⟨(after79 u0).1,?_⟩
  rintro (old|hit)
  · exact (after79 u0).2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after81 : LiveNow (idx u0) ∧ ¬Job81V78GapTwoDelta1021.Updated (idx u0) := by
  refine ⟨(after80 u0).1,?_⟩
  rintro (old|hit)
  · exact (after80 u0).2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after82 : LiveNow (idx u0) ∧ ¬Job82V79HeightDelta1021.Updated (idx u0) := by
  refine ⟨(after81 u0).1,?_⟩
  rintro (old|hit)
  · exact (after81 u0).2 old
  · obtain ⟨⟨w,⟨h,u,hp,hu,G,_⟩,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after83 : LiveNow (idx u0) ∧ ¬Job83V80MinusDelta1021.Updated (idx u0) := by
  refine ⟨(after82 u0).1,?_⟩
  rintro (old|hit)
  · exact (after82 u0).2 old
  · obtain ⟨⟨w,⟨G,_⟩,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after84 : LiveNow (idx u0) ∧ ¬Job84V81ReverseDelta1021.Updated (idx u0) := by
  refine ⟨(after83 u0).1,?_⟩
  rintro (old|hit)
  · exact (after83 u0).2 old
  · obtain ⟨⟨w,⟨G,_,_⟩,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after85 : LiveNow (idx u0) ∧ ¬Job85V82SevenDelta1021.Updated (idx u0) := by
  refine ⟨(after84 u0).1,?_⟩
  rintro (old|hit)
  · exact (after84 u0).2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after86 : LiveNow (idx u0) ∧ ¬Job86V83FiveDelta1021.Updated (idx u0) := by
  refine ⟨(after85 u0).1,?_⟩
  rintro (old|hit)
  · exact (after85 u0).2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact (same u0) _ E
theorem after87 : LiveNow (idx u0) ∧ ¬Job87EarlyAnchor75Delta1021.Updated (idx u0) := by
  refine ⟨(after86 u0).1,?_⟩
  rintro (old|hit)
  · exact (after86 u0).2 old
  · obtain ⟨⟨v,E⟩,_,_⟩:=hit
    change (idx u0)=NexoJob86EarlyAnchor75.O.at v at E
    rw [NexoJob86EarlyAnchor75.origin] at E
    exact (same u0) _ E

theorem after88 : LiveNow (idx u0) ∧ ¬Job88Early75MaxDelta1021.Updated (idx u0) := by
  refine ⟨(after87 u0).1,?_⟩
  rintro (old|hit)
  · exact (after87 u0).2 old
  · obtain ⟨⟨v,E⟩,_,_⟩:=hit
    change (idx u0)=NexoJob87Early75Max.O.at v at E
    rw [NexoJob87Early75Max.origin] at E
    dsimp only [idx,R370Y58Height.a,Prog.at,a,ad] at E
    omega

theorem after89 : LiveNow (idx u0) ∧ ¬Job89AnchorX50Inv3MaxDelta1021.Updated (idx u0) := by
  refine ⟨(after88 u0).1,?_⟩
  rintro (old|hit)
  · exact (after88 u0).2 old
  · obtain ⟨⟨v,E⟩,_,_⟩:=hit
    change (idx u0)=NexoAnchorX50Inv3Max.O.at v at E
    dsimp only [idx,R370Y58Height.a,Prog.at,NexoAnchorX50Inv3Max.O,Prog.at] at E
    omega
theorem after90 : LiveNow (idx u0) ∧ ¬Job90OddRest28Anchor33Delta1021.Updated (idx u0) := by
  refine ⟨(after89 u0).1,?_⟩
  rintro (old|hit)
  · exact (after89 u0).2 old
  · obtain ⟨⟨v,E⟩,_,_⟩:=hit
    change (idx u0)=NexoOddRest28Anchor33.O.at v at E
    dsimp only [idx,R370Y58Height.a,Prog.at,NexoOddRest28Anchor33.O,Prog.at] at E
    omega
theorem after91 : LiveNow (idx u0) ∧ ¬Job91OddRest28W23Delta1021.Updated (idx u0) := by
  refine ⟨(after90 u0).1,?_⟩
  rintro (old|hit)
  · exact (after90 u0).2 old
  · rcases hit.1 with ⟨v,E⟩|⟨v,E⟩
    · change (idx u0)=NexoOddRest28AnchorW2.O.at v at E
      dsimp only [idx,R370Y58Height.a,Prog.at,NexoOddRest28AnchorW2.O,Prog.at] at E
      omega
    · change (idx u0)=NexoOddRest28AnchorW3.O.at v at E
      dsimp only [idx,R370Y58Height.a,Prog.at,NexoOddRest28AnchorW3.O,Prog.at] at E
      omega
theorem after92 : LiveNow (idx u0) ∧ ¬Job92Shared14BankDelta1021.Updated (idx u0) := by
  refine ⟨(after91 u0).1,?_⟩
  rintro (old|hit)
  · exact (after91 u0).2 old
  · obtain ⟨g,hg,v,E⟩ := hit.1
    change (idx u0)=(NexoShared14Bank.lift NexoShared14Bank.O g).at v at E
    rw [NexoShared14Bank.lift_at] at E
    dsimp only [idx,R370Y58Height.a,Prog.at,NexoShared14Bank.O,Prog.at] at E
    try simp only [Nat.mul_assoc] at E
    omega
theorem after93 : LiveNow (idx u0) ∧ ¬Job93Shared29BankDelta1021.Updated (idx u0) := by
  refine ⟨(after92 u0).1,?_⟩
  rintro (old|hit)
  · exact (after92 u0).2 old
  · obtain ⟨g,hg,v,E⟩ := hit.1
    change (idx u0)=(NexoShared29Bank.lift NexoShared29Bank.O g).at v at E
    rw [NexoShared29Bank.lift_at] at E
    dsimp only [idx,R370Y58Height.a,Prog.at,NexoShared29Bank.O,Prog.at] at E
    try simp only [Nat.mul_assoc] at E
    omega
theorem after94 : LiveNow (idx u0) ∧ ¬Job94PaletteChainDelta1021.Updated (idx u0) := by
  refine ⟨(after93 u0).1,?_⟩
  rintro (old|hit)
  · exact (after93 u0).2 old
  · obtain ⟨g,hg,v,E⟩ := hit.1
    change (idx u0)=(NexoPaletteChainBank.lift NexoPaletteChainBank.O g).at v at E
    rw [NexoPaletteChainBank.lift_at] at E
    dsimp only [idx,R370Y58Height.a,Prog.at,NexoPaletteChainBank.O,NexoShared29Bank.O,Prog.at] at E
    try simp only [Nat.mul_assoc] at E
    omega
theorem after95 : LiveNow (idx u0) ∧ ¬Job95PaletteHistory63Delta1021.Updated (idx u0) := by
  refine ⟨(after94 u0).1,?_⟩
  rintro (old|hit)
  · exact (after94 u0).2 old
  · obtain ⟨g,hg,v,E⟩ := hit.1
    change (idx u0)=(NexoPaletteHistoricalBridge63Variable.O g).at v at E
    dsimp only [idx,R370Y58Height.a,Prog.at,NexoPaletteHistoricalBridge63Variable.O,Prog.at] at E
    try simp only [Nat.mul_assoc] at E
    omega
theorem after96 : LiveNow (idx u0) ∧ ¬Job96PaletteGuardedIx2Delta1021.Updated (idx u0) := by
  refine ⟨(after95 u0).1,?_⟩
  rintro (old|hit)
  · exact (after95 u0).2 old
  · rcases hit.1 with ⟨v,E⟩|⟨v,E⟩
    · change (idx u0)=(NexoPaletteGuardedIx2Bank.O 110).at v at E
      dsimp only [idx,R370Y58Height.a,Prog.at,NexoPaletteGuardedIx2Bank.O,Prog.at] at E
      omega
    · change (idx u0)=(NexoPaletteGuardedIx2Bank.O 113).at v at E
      dsimp only [idx,R370Y58Height.a,Prog.at,NexoPaletteGuardedIx2Bank.O,Prog.at] at E
      omega
theorem after97 : LiveNow (idx u0) ∧ ¬Job97UniformIx2TripleDelta1021.Updated (idx u0) := by
  refine ⟨(after96 u0).1,?_⟩
  rintro (old|hit)
  · exact (after96 u0).2 old
  · rcases hit.1 with ⟨g,hg,v,E⟩|⟨g,hg,v,E⟩
    · change (idx u0)=(NexoUniformIx2Bridge.O g).at v at E
      dsimp only [idx,R370Y58Height.a,Prog.at,NexoUniformIx2Bridge.O,NexoUniformIx2Bridge.lift,Prog.at] at E
      try simp only [Nat.mul_assoc] at E
      omega
    · change (idx u0)=(NexoPaletteTripleCommonBank.O g).at v at E
      dsimp only [idx,R370Y58Height.a,Prog.at,NexoPaletteTripleCommonBank.O,NexoPaletteTripleCommonBank.lift,Prog.at] at E
      try simp only [Nat.mul_assoc] at E
      omega
theorem after98 : LiveNow (idx u0) ∧ ¬Job98WholeOddRest28Delta1021.Updated (idx u0) := by
  refine ⟨(after97 u0).1,?_⟩
  rintro (old|hit)
  · exact (after97 u0).2 old
  · obtain ⟨w,E⟩:=hit.1
    change (idx u0)=NexoShared29Bank.O.at w at E
    dsimp [idx,R370Y58Height.a,Prog.at,NexoShared29Bank.O,Prog.at] at E
    try simp only [Nat.mul_assoc] at E
    omega
theorem after99 : LiveNow (idx u0) ∧ ¬Job99WholeEvenRest28Delta1021.Updated (idx u0) := by
  refine ⟨(after98 u0).1,?_⟩
  rintro (old|hit)
  · exact (after98 u0).2 old
  · obtain ⟨w,E⟩:=hit.1
    change (idx u0)=NexoEvenRest28Uniform.O.at w at E
    dsimp [idx,R370Y58Height.a,Prog.at,NexoEvenRest28Uniform.O,Prog.at] at E
    omega

end R370Y58HeightOriginHistory
