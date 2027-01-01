import Job106Phase1021Gap3HeightDelta
import NexoPhase1021Gap3PrincipalFreshBase
namespace NexoPhase1021Gap3PrincipalFresh106
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit orbit_add)
open P53Balance (NewDown newRank)
open Rest28Shadow34 (a ad m)
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
def i : Nat := 80207705085
theorem phase : i%2048=1021 := by decide
theorem early : LiveNow i ∧ ¬K17FirstTwo.Candidate i := by
  exact NexoPhase1021Gap3PrincipalFreshBase.fresh
theorem offRest (v : Nat) (E : i=a+ad*v) : False := by
  dsimp only [i,a,ad] at E
  omega
private theorem k16_phase {i : Nat} (h : K16Rest28Union.K16 i) : i%2048=167 := by
  rcases h with (⟨u,h,a,b,t,rfl,dom⟩|⟨u,h,a,b,t,l,rfl,hl,dom⟩)|⟨u,h,a,b,t,rfl,dom⟩ <;>
    dsimp [K16Q64.A,Prog.at] <;> omega


theorem outsideChange : ¬K16Rest28ChangeUnion.Candidate i := by
  rintro (((((((((((((((old|kk|triple)|recursive)|varCut)|oddCut)|mixedCut)|mergeCut)|autoCut)|shadow)|heightCut)|sisterCut)|oddQ)|evenQ)|low)|val3)|changeCut)
  · exact early.2 old
  · have h := k16_phase kk
    rw [phase] at h
    contradiction
  · obtain ⟨v,g,eq⟩ := triple
    exact offRest _ eq
  · obtain ⟨v,g,eq⟩ := recursive
    exact offRest _ eq
  · obtain ⟨v,g,eq⟩ := varCut
    exact offRest _ eq
  · obtain ⟨v,g,eq⟩ := oddCut
    exact offRest _ eq
  · obtain ⟨v,g,eq⟩ := mixedCut
    exact offRest _ eq
  · obtain ⟨v,g,eq⟩ := mergeCut
    exact offRest _ eq
  · obtain ⟨v,g,eq⟩ := autoCut
    exact offRest _ eq
  · obtain ⟨u,eq⟩ := shadow
    exact offRest _ eq
  · obtain ⟨v,g,eq⟩ := heightCut
    exact offRest _ eq
  · obtain ⟨v,g,eq⟩ := sisterCut
    exact offRest _ eq
  · obtain ⟨v,g,eq⟩ := oddQ
    exact offRest _ eq
  · obtain ⟨v,g,eq⟩ := evenQ
    exact offRest _ eq
  · obtain ⟨v,g,eq⟩ := low
    exact offRest _ eq
  · obtain ⟨v,g,eq⟩ := val3
    exact offRest _ eq
  · obtain ⟨v,g,eq⟩ := changeCut
    exact offRest _ eq
theorem outsideQ19 : ¬K16Rest28Q19Z1Union.Candidate i := by
  rintro ((((((((change|⟨v,g,eq⟩|⟨v,g',eq'⟩)|⟨v,pr,eq⟩)|⟨u,pt,eq⟩)|⟨v,good,eq⟩)|⟨v,eq⟩)|⟨v,second,eq⟩)|⟨v,evenCut,eq⟩)|⟨v,z1,eq⟩)
  · exact outsideChange change
  · exact offRest _ eq
  · exact offRest _ eq'
  · exact offRest _ eq
  · exact offRest _ eq
  · exact offRest _ eq
  · have h := congrArg (fun z : Nat => z%2048) eq
    change i%2048=K16PivotUnion.index v%2048 at h
    rw [phase] at h
    dsimp only [K16PivotUnion.index,K16Q64.A,Prog.at] at h
    omega
  · exact offRest _ eq
  · exact offRest _ eq
  · exact offRest _ eq
theorem same (t : Nat) (E : i=Q19Second.org t) : False := by
  dsimp only [i,Q19Second.org,Q19Second.u,Q19Mask.org,Q19Mask.w,a,ad] at E
  omega
theorem off167 (u : Nat) (E : i=K16Q64.A.at u) : False := by
  have P := phase
  rw [E] at P
  simp only [K16Q64.A,Prog.at] at P
  omega
theorem offRepair : ¬RepairDelta.Updated i := by
  intro h
  rcases h with (old|⟨t,g,eq⟩|⟨u,_,_,_,_,_,_,_,eq⟩)
  · rcases RepairNet.later old with ((prev|⟨t,g,eq⟩)|⟨u,_,_,_,_,eq,_⟩)|⟨t,eq,_⟩
    · exact outsideQ19 prev
    · exact same t eq
    · exact off167 u eq
    · exact same t eq
  · exact same t eq
  · exact off167 u eq
theorem offCompression : ¬CompressionDelta.Updated i := by
  rintro (old|⟨s,G,E⟩)
  · exact offRepair old
  · exact same s E
theorem offIndependent : ¬Independent469Delta.Updated i := by
  intro h
  have NP : i%2048≠1175 := by rw [phase]; decide
  exact offCompression (MinYRecCommonMiddleFresh.beforeMiddle i (.inr phase) ((MinYRecCommonLateFresh.beforeLate i NP).mp h))
theorem witness : LiveNow i ∧ ¬Job37CrossCycleChain229Delta.Updated i := by
  refine ⟨early.1,?_⟩
  intro h
  rcases h with (((((((((((((((old|h20)|h21)|h22)|h24)|h25)|h26)|h27)|h28)|h29)|h30)|h31)|h32)|h33)|h36)|h37)
  · exact offIndependent old
  · obtain ⟨⟨u,E⟩,_,_⟩:=h20
    exact off167 _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h21
    exact same _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h22
    exact off167 _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h24
    exact off167 _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h25
    exact same _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h26
    exact off167 _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h27
    exact off167 _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h28
    exact off167 _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h29
    exact off167 _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h30
    exact off167 _ E
  · obtain ⟨⟨g,_,u,E⟩,_,_⟩:=h31
    exact off167 _ E
  · obtain ⟨⟨u,E⟩,_,_⟩:=h32
    exact off167 _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h33
    exact off167 _ E
  · obtain ⟨⟨g,u,E⟩,_,_⟩:=h36
    exact off167 _ E
  · obtain ⟨⟨u,_,E⟩,_,_⟩:=h37
    exact off167 _ E
theorem after38 : LiveNow i ∧ ¬Job38Positive2Delta.Updated i := by
  refine ⟨witness.1,?_⟩
  rintro (old|hit)
  · exact witness.2 old
  · rcases hit.1 with ⟨v,E⟩|⟨v,E⟩
    · exact off167 _ E
    · exact same _ E
theorem after39 : LiveNow i ∧ ¬Job39HighShadowDelta.Updated i := by
  refine ⟨after38.1,?_⟩
  rintro (old|hit)
  · exact after38.2 old
  · rcases hit.1 with ⟨v,E⟩|⟨v,E⟩
    · exact off167 _ E
    · exact same _ E
theorem after40 : LiveNow i ∧ ¬Job40HighShadow13Delta.Updated i := by
  refine ⟨after39.1,?_⟩
  rintro (old|hit)
  · exact after39.2 old
  · obtain ⟨v,_,E⟩ := hit.1
    exact off167 _ E
theorem after51 : LiveNow i ∧ ¬Job51AllDelta.Updated i := by
  refine ⟨after40.1,?_⟩
  intro h
  rcases h with (((((((((((old|h41)|h42)|h43)|h44)|h45)|h46)|h47)|h48)|h49)|h50)|h51)
  · exact after40.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩ := h41
    exact same _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h42
    exact off167 _ E
  · obtain ⟨⟨w,E⟩,_,_⟩ := h43
    exact off167 _ E
  · obtain ⟨⟨w,E⟩,_,_⟩ := h44
    exact off167 _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h45
    exact off167 _ E
  · obtain ⟨⟨w,E⟩,_,_⟩ := h46
    exact off167 _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h47
    exact off167 _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h48
    exact off167 _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h49
    exact off167 _ E
  · obtain ⟨⟨w,_,E⟩,_,_⟩ := h50
    exact off167 _ E
  · obtain ⟨⟨w,E⟩,_,_⟩ := h51
    exact off167 _ E
theorem after53 : LiveNow i ∧ ¬Job53T45Delta1021.Updated i := by
  refine ⟨after51.1,?_⟩
  rintro (old|hit)
  · exact after51.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩ := hit
    exact same _ E
theorem after54 : LiveNow i ∧ ¬Job54Offset17Delta1021.Updated i := by
  refine ⟨after53.1,?_⟩
  rintro (old|hit)
  · exact after53.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    exact same _ E
theorem after55 : LiveNow i ∧ ¬Job55Gap54Delta1021.Updated i := by
  refine ⟨after54.1,?_⟩
  rintro (old|hit)
  · exact after54.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after56 : LiveNow i ∧ ¬Job56Gap47Delta1021.Updated i := by
  refine ⟨after55.1,?_⟩
  rintro (old|hit)
  · exact after55.2 old
  · obtain ⟨⟨e,he,c,hc,w,E⟩,_,_⟩ := hit
    exact same _ E
theorem after57 : LiveNow i ∧ ¬Job57Gap14Delta1021.Updated i := by
  refine ⟨after56.1,?_⟩
  rintro (old|hit)
  · exact after56.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    exact same _ E
theorem after58 : LiveNow i ∧ ¬Job58Gap8Delta1021.Updated i := by
  refine ⟨after57.1,?_⟩
  rintro (old|hit)
  · exact after57.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    exact same _ E
theorem after59 : LiveNow i ∧ ¬Job59Run2Delta1021.Updated i := by
  refine ⟨after58.1,?_⟩
  rintro (old|hit)
  · exact after58.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    exact same _ E
theorem after60 : LiveNow i ∧ ¬Job60ExtraEvenDelta1021.Updated i := by
  refine ⟨after59.1,?_⟩
  rintro (old|hit)
  · exact after59.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩ := hit
    exact same _ E
theorem after61 : LiveNow i ∧ ¬Job61RedV41Delta1021.Updated i := by
  refine ⟨after60.1,?_⟩
  rintro (old|hit)
  · exact after60.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after62 : LiveNow i ∧ ¬Job62ThreeEvenDelta1021.Updated i := by
  refine ⟨after61.1,?_⟩
  rintro (old|hit)
  · exact after61.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact same _ E
theorem after63 : LiveNow i ∧ ¬Job63ThreeEvenOddDelta1021.Updated i := by
  refine ⟨after62.1,?_⟩
  rintro (old|hit)
  · exact after62.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact same _ E
theorem after64 : LiveNow i ∧ ¬Job64RedV43Delta1021.Updated i := by
  refine ⟨after63.1,?_⟩
  rintro (old|hit)
  · exact after63.2 old
  · obtain ⟨⟨row,mem,w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after65 : LiveNow i ∧ ¬Job65H9RationalDelta.Updated i := by
  refine ⟨after64.1,?_⟩
  rintro (old|hit)
  · exact after64.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after66 : LiveNow i ∧ ¬Job66RedV44Delta1021.Updated i := by
  refine ⟨after65.1,?_⟩
  rintro (old|hit)
  · exact after65.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact same _ E
theorem after67 : LiveNow i ∧ ¬Job67RationalHeightDelta.Updated i := by
  refine ⟨after66.1,?_⟩
  rintro (old|hit)
  · exact after66.2 old
  · obtain ⟨⟨r,rr,w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after68 : LiveNow i ∧ ¬Job68RedV45Delta1021.Updated i := by
  refine ⟨after67.1,?_⟩
  rintro (old|hit)
  · exact after67.2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact same _ E
theorem after69 : LiveNow i ∧ ¬Job69RedRecutDelta1021.Updated i := by
  refine ⟨after68.1,?_⟩
  rintro (old|hit)
  · exact after68.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after70 : LiveNow i ∧ ¬Job70RedV47Delta1021.Updated i := by
  refine ⟨after69.1,?_⟩
  rintro (old|hit)
  · exact after69.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact same _ E
theorem after71 : LiveNow i ∧ ¬Job71RedV47JointDelta1021.Updated i := by
  refine ⟨after70.1,?_⟩
  rintro (old|hit)
  · exact after70.2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact same _ E
theorem after72 : LiveNow i ∧ ¬Job72RedV48Delta1021.Updated i := by
  refine ⟨after71.1,?_⟩
  rintro (old|hit)
  · exact after71.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact same _ E
theorem after73 : LiveNow i ∧ ¬Job73RedV49Delta1021.Updated i := by
  refine ⟨after72.1,?_⟩
  rintro (old|hit)
  · exact after72.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact same _ E
theorem after74 : LiveNow i ∧ ¬Job74RedV50Delta1021.Updated i := by
  refine ⟨after73.1,?_⟩
  rintro (old|hit)
  · exact after73.2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact same _ E
theorem after75 : LiveNow i ∧ ¬Job75RedV51Delta1021.Updated i := by
  refine ⟨after74.1,?_⟩
  rintro (old|hit)
  · exact after74.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact same _ E
theorem after76 : LiveNow i ∧ ¬Job76RedV52Delta1021.Updated i := by
  refine ⟨after75.1,?_⟩
  rintro (old|hit)
  · exact after75.2 old
  · obtain ⟨⟨w,_,E⟩,_,_⟩:=hit
    exact same _ E
theorem after77 : LiveNow i ∧ ¬Job77V73DirectDelta1021.Updated i := by
  refine ⟨after76.1,?_⟩
  rintro (old|hit)
  · exact after76.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after78 : LiveNow i ∧ ¬Job78V75DirectDelta1021.Updated i := by
  refine ⟨after77.1,?_⟩
  rintro (old|hit)
  · exact after77.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after79 : LiveNow i ∧ ¬Job79V76WideDelta1021.Updated i := by
  refine ⟨after78.1,?_⟩
  rintro (old|hit)
  · exact after78.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after80 : LiveNow i ∧ ¬Job80V77UnionDelta1021.Updated i := by
  refine ⟨after79.1,?_⟩
  rintro (old|hit)
  · exact after79.2 old
  · obtain ⟨⟨w,E⟩,_,_⟩:=hit
    exact same _ E
theorem after81 : LiveNow i ∧ ¬Job81V78GapTwoDelta1021.Updated i := by
  refine ⟨after80.1,?_⟩
  rintro (old|hit)
  · exact after80.2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact same _ E
theorem after82 : LiveNow i ∧ ¬Job82V79HeightDelta1021.Updated i := by
  refine ⟨after81.1,?_⟩
  rintro (old|hit)
  · exact after81.2 old
  · obtain ⟨⟨w,⟨h,u,hp,hu,G,_⟩,E⟩,_,_⟩:=hit
    exact same _ E
theorem after83 : LiveNow i ∧ ¬Job83V80MinusDelta1021.Updated i := by
  refine ⟨after82.1,?_⟩
  rintro (old|hit)
  · exact after82.2 old
  · obtain ⟨⟨w,⟨G,_⟩,E⟩,_,_⟩:=hit
    exact same _ E
theorem after84 : LiveNow i ∧ ¬Job84V81ReverseDelta1021.Updated i := by
  refine ⟨after83.1,?_⟩
  rintro (old|hit)
  · exact after83.2 old
  · obtain ⟨⟨w,⟨G,_,_⟩,E⟩,_,_⟩:=hit
    exact same _ E
theorem after85 : LiveNow i ∧ ¬Job85V82SevenDelta1021.Updated i := by
  refine ⟨after84.1,?_⟩
  rintro (old|hit)
  · exact after84.2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact same _ E
theorem after86 : LiveNow i ∧ ¬Job86V83FiveDelta1021.Updated i := by
  refine ⟨after85.1,?_⟩
  rintro (old|hit)
  · exact after85.2 old
  · obtain ⟨⟨w,G,E⟩,_,_⟩:=hit
    exact same _ E
theorem after87 : LiveNow i ∧ ¬Job87EarlyAnchor75Delta1021.Updated i := by
  refine ⟨after86.1,?_⟩
  rintro (old|hit)
  · exact after86.2 old
  · obtain ⟨⟨v,E⟩,_,_⟩:=hit
    change i=NexoJob86EarlyAnchor75.O.at v at E
    rw [NexoJob86EarlyAnchor75.origin] at E
    exact same _ E
#print axioms after87

theorem after88 : LiveNow i ∧ ¬Job88Early75MaxDelta1021.Updated i := by
  refine ⟨after87.1,?_⟩
  rintro (old|hit)
  · exact after87.2 old
  · obtain ⟨⟨v,E⟩,_,_⟩:=hit
    change i=NexoJob87Early75Max.O.at v at E
    rw [NexoJob87Early75Max.origin] at E
    dsimp only [i,a,ad] at E
    omega
#print axioms after88

theorem after89 : LiveNow i ∧ ¬Job89AnchorX50Inv3MaxDelta1021.Updated i := by
  refine ⟨after88.1,?_⟩
  rintro (old|hit)
  · exact after88.2 old
  · obtain ⟨⟨v,E⟩,_,_⟩:=hit
    change i=NexoAnchorX50Inv3Max.O.at v at E
    dsimp only [i,NexoAnchorX50Inv3Max.O,Prog.at] at E
    omega
#print axioms after89
theorem after90 : LiveNow i ∧ ¬Job90OddRest28Anchor33Delta1021.Updated i := by
  refine ⟨after89.1,?_⟩
  rintro (old|hit)
  · exact after89.2 old
  · obtain ⟨⟨v,E⟩,_,_⟩:=hit
    change i=NexoOddRest28Anchor33.O.at v at E
    dsimp only [i,NexoOddRest28Anchor33.O,Prog.at] at E
    omega
#print axioms after90
theorem after91 : LiveNow i ∧ ¬Job91OddRest28W23Delta1021.Updated i := by
  refine ⟨after90.1,?_⟩
  rintro (old|hit)
  · exact after90.2 old
  · rcases hit.1 with ⟨v,E⟩|⟨v,E⟩
    · change i=NexoOddRest28AnchorW2.O.at v at E
      dsimp only [i,NexoOddRest28AnchorW2.O,Prog.at] at E
      omega
    · change i=NexoOddRest28AnchorW3.O.at v at E
      dsimp only [i,NexoOddRest28AnchorW3.O,Prog.at] at E
      omega
#print axioms after91
theorem after92 : LiveNow i ∧ ¬Job92Shared14BankDelta1021.Updated i := by
  refine ⟨after91.1,?_⟩
  rintro (old|hit)
  · exact after91.2 old
  · obtain ⟨g,hg,v,E⟩ := hit.1
    change i=(NexoShared14Bank.lift NexoShared14Bank.O g).at v at E
    rw [NexoShared14Bank.lift_at] at E
    dsimp only [i,NexoShared14Bank.O,Prog.at] at E
    omega
#print axioms after92
theorem after93 : LiveNow i ∧ ¬Job93Shared29BankDelta1021.Updated i := by
  refine ⟨after92.1,?_⟩
  rintro (old|hit)
  · exact after92.2 old
  · obtain ⟨g,hg,v,E⟩ := hit.1
    change i=(NexoShared29Bank.lift NexoShared29Bank.O g).at v at E
    rw [NexoShared29Bank.lift_at] at E
    dsimp only [i,NexoShared29Bank.O,Prog.at] at E
    omega
#print axioms after93
theorem after94 : LiveNow i ∧ ¬Job94PaletteChainDelta1021.Updated i := by
  refine ⟨after93.1,?_⟩
  rintro (old|hit)
  · exact after93.2 old
  · obtain ⟨g,hg,v,E⟩ := hit.1
    change i=(NexoPaletteChainBank.lift NexoPaletteChainBank.O g).at v at E
    rw [NexoPaletteChainBank.lift_at] at E
    dsimp only [i,NexoPaletteChainBank.O,NexoShared29Bank.O,Prog.at] at E
    omega
#print axioms after94
theorem after95 : LiveNow i ∧ ¬Job95PaletteHistory63Delta1021.Updated i := by
  refine ⟨after94.1,?_⟩
  rintro (old|hit)
  · exact after94.2 old
  · obtain ⟨g,hg,v,E⟩ := hit.1
    change i=(NexoPaletteHistoricalBridge63Variable.O g).at v at E
    dsimp only [i,NexoPaletteHistoricalBridge63Variable.O,Prog.at] at E
    simp only [Nat.mul_assoc] at E
    omega
#print axioms after95
theorem after96 : LiveNow i ∧ ¬Job96PaletteGuardedIx2Delta1021.Updated i := by
  refine ⟨after95.1,?_⟩
  rintro (old|hit)
  · exact after95.2 old
  · rcases hit.1 with ⟨v,E⟩|⟨v,E⟩
    · change i=(NexoPaletteGuardedIx2Bank.O 110).at v at E
      dsimp only [i,NexoPaletteGuardedIx2Bank.O,Prog.at] at E
      omega
    · change i=(NexoPaletteGuardedIx2Bank.O 113).at v at E
      dsimp only [i,NexoPaletteGuardedIx2Bank.O,Prog.at] at E
      omega
#print axioms after96
theorem after97 : LiveNow i ∧ ¬Job97UniformIx2TripleDelta1021.Updated i := by
  refine ⟨after96.1,?_⟩
  rintro (old|hit)
  · exact after96.2 old
  · rcases hit.1 with ⟨g,hg,v,E⟩|⟨g,hg,v,E⟩
    · change i=(NexoUniformIx2Bridge.O g).at v at E
      dsimp only [i,NexoUniformIx2Bridge.O,NexoUniformIx2Bridge.lift,Prog.at] at E
      simp only [Nat.mul_assoc] at E
      omega
    · change i=(NexoPaletteTripleCommonBank.O g).at v at E
      dsimp only [i,NexoPaletteTripleCommonBank.O,NexoPaletteTripleCommonBank.lift,Prog.at] at E
      simp only [Nat.mul_assoc] at E
      omega
#print axioms after97
theorem after98 : LiveNow i ∧ ¬Job98WholeOddRest28Delta1021.Updated i := by
  refine ⟨after97.1,?_⟩
  rintro (old|hit)
  · exact after97.2 old
  · obtain ⟨w,E⟩:=hit.1
    change i=NexoShared29Bank.O.at w at E
    dsimp [i,NexoShared29Bank.O,Prog.at] at E
    omega
theorem after99 : LiveNow i ∧ ¬Job99WholeEvenRest28Delta1021.Updated i := by
  refine ⟨after98.1,?_⟩
  rintro (old|hit)
  · exact after98.2 old
  · obtain ⟨w,E⟩:=hit.1
    change i=NexoEvenRest28Uniform.O.at w at E
    dsimp [i,NexoEvenRest28Uniform.O,Prog.at] at E
    omega
#print axioms after99
theorem after100 : LiveNow i ∧ ¬Job100Phase1021Gap6Delta.Updated i := by
  refine ⟨after99.1,?_⟩
  rintro (old|hit)
  · exact after99.2 old
  · obtain ⟨g,hg,v,E⟩ := hit.1
    change i=(NexoPhase1021Gap6Direct.O g).at v at E
    have H : 39163918=g.r+2^g.b*v := by
      dsimp only [i,NexoPhase1021Gap6Direct.O,Prog.at] at E
      simp only [Nat.mul_assoc] at E
      omega
    have all : NexoPhase1021Gap6Direct.bank.all (fun g => decide (39163918 % 2^g.b ≠ g.r % 2^g.b)) = true := by decide +kernel
    have ne := of_decide_eq_true (List.all_eq_true.mp all g hg)
    apply ne
    rw [H,Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
#print axioms after100
theorem after101 : LiveNow i ∧ ¬Job101Phase1021Shadow39Delta.Updated i := by
  refine ⟨after100.1,?_⟩
  rintro (old|hit)
  · exact after100.2 old
  · obtain ⟨v,E⟩ := hit.1
    change i=NexoPhase1021Shadow39.Whole v at E
    dsimp [i,NexoPhase1021Shadow39.Whole] at E
    omega
#print axioms after101
theorem after102 : LiveNow i ∧ ¬Job102Phase1021SignedGap6Delta.Updated i := by
  refine ⟨after101.1,?_⟩
  rintro (old|hit)
  · exact after101.2 old
  · obtain ⟨v,E⟩ := hit.1
    change i=NexoPhase1021SignedGap6Direct.O.at v at E
    dsimp [i,NexoPhase1021SignedGap6Direct.O,Prog.at] at E
    omega
#print axioms after102
theorem after103 : LiveNow i ∧ ¬Job103Phase1021Gap15Delta.Updated i := by
  refine ⟨after102.1,?_⟩
  rintro (old|hit)
  · exact after102.2 old
  · obtain ⟨v,a,z,q,E,F,G⟩ := hit.1
    have V : v=305968 := by dsimp [i,NexoPhase1021Gap15Direct.O,Prog.at] at E; omega
    subst v
    change 54201333362=4^a*z at F
    cases a with
    | zero => simp at F G; omega
    | succ a =>
      rw [Nat.pow_succ] at F
      have H : 54201333362 = 4*(4^a*z) := F.trans (by ac_rfl)
      omega
#print axioms after103
theorem after104 : LiveNow i ∧ ¬Job104Phase1021Gap15EvenDelta.Updated i := by
  refine ⟨after103.1,?_⟩
  rintro (old|hit)
  · exact after103.2 old
  · obtain ⟨v,a,z,q,E,F,G⟩ := hit.1
    have V : v=305968 := by dsimp [i,NexoPhase1021Gap15Direct.O,Prog.at] at E; omega
    subst v
    change 54201333362=4^a*z at F
    cases a with
    | zero => simp at F G; omega
    | succ a =>
      rw [Nat.pow_succ] at F
      have H : 54201333362 = 4*(4^a*z) := F.trans (by ac_rfl)
      omega
#print axioms after104
theorem after105 : LiveNow i ∧ ¬Job105Phase1021Gap3ProjectionDelta.Updated i := by
  refine ⟨after104.1,?_⟩
  rintro (old|hit)
  · exact after104.2 old
  · obtain ⟨v,k,h,m,b,E,F,hh,hm,G,C,T,ec⟩ := hit.1
    have V : v=305968 := by dsimp [i,NexoPhase1021Gap15Direct.O,Prog.at] at E; omega
    subst v
    change 54201333362=626+1024*k at F
    have K : k=52930989 := by omega
    subst k
    have P := NexoGap3Offset4HeightHP.guarded h m b (49+81*52930989) hh hm G C T ec
    exact (by decide : (49+81*52930989)%256≠46) P.1
theorem after106 : LiveNow i ∧ ¬Job106Phase1021Gap3HeightDelta.Updated i := by
  refine ⟨after105.1,?_⟩
  rintro (old|hit)
  · exact after105.2 old
  · obtain ⟨v,a,z,k,h,m,b,E,ha,F,_,_,_,_,_,_,_⟩ := hit.1
    have V : v=305968 := by dsimp [i,NexoPhase1021Gap15Direct.O,Prog.at] at E; omega
    subst v
    change 54201333362=4^a*z at F
    cases a with
    | zero => omega
    | succ a =>
      rw [Nat.pow_succ] at F
      have H : 54201333362=4*(4^a*z) := F.trans (by ac_rfl)
      omega
#print axioms after105
#print axioms after106
end NexoPhase1021Gap3PrincipalFresh106
