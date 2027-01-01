-- Ternary branch 21 adapted from the pinned K2M52 and MER262 screens.
import Mer273Masks
namespace Mer272History
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
-- Only the phase and the ternary residue are shared by these screens.
structure Point where
  idx : Nat
  ph : idx%2048=1137
  tr : idx%27=21
def I (z : Point) := z.idx
theorem phase (z : Point) : I z%2048=1137 := z.ph
theorem mod27 (z : Point) : I z%27=21 := z.tr
namespace CofTernaryFinite
theorem noScale (z : Point) : ¬R370Scale2RouterActive.Cut (I z) := by
  rintro ⟨p,_,r,_,_,v,h⟩
  have E := mod27 z
  rw [h] at E
  unfold NexoR370Scale2Router.O Prog.at at E
  have eq : 27*(p.a+p.d*r)+27*p.d*27*v=27*(p.a+p.d*r+p.d*27*v) := by ring
  rw [eq] at E
  simp at E

theorem no232 (z : Point) : ¬R370232Direct33Active.Cut (I z) := by
  rintro ⟨v,h⟩
  have E := phase z
  rw [h] at E
  unfold NexoR370232Direct33.O Prog.at at E
  rw [Nat.add_mod,Nat.mul_mod] at E
  norm_num at E


theorem screen (z : Point) : R370Scale2RouterActive.Updated (I z) ↔ R370BurdaQ5.Updated (I z) := by
  unfold R370Scale2RouterActive.Updated R370Scale2RouterActive.Prior R370232Direct33Active.Updated R370232Direct33Active.Prior
  simp only [noScale,no232,or_false]
end CofTernaryFinite
namespace CofLegacyScreen
open CentralBridge Phase85Unweighted ShadowBurdaRational13


set_option maxHeartbeats 600000
set_option maxRecDepth 8192
theorem noRow (z : Point) (e : Row) (em : e∈entries) (t : Nat) : I z≠e.root.at t := by
  intro eq
  have P := phase z
  rw [eq, ShadowBurdaRational13NetV2.phase e em t] at P
  have B : entries.all (fun e => decide (e.phase≠1137))=true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp B e em)) P
theorem noQ5 (z : Point) : ¬R370BurdaQ5.Cut (I z) := by
  rintro ⟨e,em,t,u,w,l,eq,_⟩
  exact noRow z e em t eq
theorem noStrictLow (z : Point) : ¬ShadowBurdaRational13StrictLowNet.Guard (I z) := by
  rintro ⟨_,_,e,em,t,q,u,w,eq,_⟩
  exact noRow z e em t eq
theorem no127 (z : Point) : ¬BurdaStrict127Delta.Added (I z) := by
  rintro ⟨⟨_,_,t,u,w,eq,_⟩,_,_⟩
  have P := phase z
  rw [eq,ShadowBurdaRational13NetV2.phase _ ShadowBurdaRational13Strict.row127_mem t] at P
  contradiction
theorem no63 (z : Point) : ¬R370Anchor7Height63.Cut (I z) := by
  rintro ⟨v,k,eq,_⟩
  have P := phase z
  rw [eq] at P
  simp only [NexoAnchor7Height.O,NexoPhase1021Gap15Direct.O,Prog.at] at P
  omega
theorem no69 (z : Point) : ¬R370Anchor7Height69.Cut (I z) := by
  rintro ⟨v,k,eq,_⟩
  have P := phase z
  rw [eq] at P
  simp only [NexoAnchor7Height.O,NexoPhase1021Gap15Direct.O,Prog.at] at P
  omega
theorem no94 (z : Point) : ¬R370Anchor7H94.Cut (I z) := by
  rintro ⟨v,eq⟩
  have P := phase z
  rw [eq] at P
  simp only [NexoAnchor7H94.O94,Prog.at] at P
  omega
theorem no7046 (z : Point) : ¬R370Y58_7046.Cut (I z) := by
  rintro ⟨h,r,_,_,eq⟩
  have P := phase z
  rw [eq,R370Y58Height.aPhase] at P
  contradiction
theorem no1414 (z : Point) : ¬R370Y58Return1414.Cut (I z) := by
  rintro ⟨h,l,r,k,_,_,_,eq⟩
  have P := phase z
  rw [eq,R370Y58Height.aPhase] at P
  contradiction
theorem noResidue6 (z : Point) : ¬R370Y58Residue6.Cut (I z) := by
  rintro ⟨h,r,_,_,eq⟩
  have P := phase z
  rw [eq,R370Y58Height.aPhase] at P
  contradiction
theorem screen (z : Point) : R370Scale2RouterActive.Updated (I z) ↔
    R370Y58ComplementRebase.Updated (I z) := by
  rw [CofTernaryFinite.screen]
  unfold R370BurdaQ5.Updated R370BurdaQ5.Prior R370BurdaStrictJoint.Updated R370BurdaStrictJoint.Prior R370BurdaStrictJoint.Cut
    R370Anchor7Height63.Updated R370Anchor7Height63.Prior R370Anchor7Height69.Updated R370Anchor7Height69.Prior
    R370Anchor7H94.Updated R370Anchor7H94.Prior R370Y58_7046.Updated R370Y58Return1414.Updated R370Y58Residue6.Updated
  simp only [noQ5,noStrictLow,no127,no63,no69,no94,no7046,no1414,noResidue6,or_false,or_self]
theorem noComplement (z : Point) : ¬R370Y58ComplementRebase.Cut (I z) := by
  rintro ⟨h,r,k,_,_,_,eq⟩
  have P := phase z
  rw [eq,R370Y58Height.aPhase] at P
  contradiction
theorem noPrincipal (z : Point) : ¬Gap3PrincipalAfterHeight.Added (I z) := by
  intro hit
  have H := R370Y58ComplementRebase.supportResidue _ hit.1
  have P := phase z
  omega
theorem noHeight (z : Point) : ¬R370Y58HeightActive.Cut (I z) := by
  rintro ⟨h,r,_,_,eq⟩
  have P := phase z
  rw [eq,R370Y58Height.aPhase] at P
  contradiction
theorem no106 (z : Point) : ¬Job106Phase1021Gap3HeightDelta.Added (I z) := by
  intro hit
  obtain ⟨v,a,k,b,h,m,n,eq,_⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [NexoPhase1021Gap15Direct.O,Prog.at] at P
  omega
theorem no105 (z : Point) : ¬Job105Phase1021Gap3ProjectionDelta.Added (I z) := by
  intro hit
  obtain ⟨v,k,h,m,b,eq,_⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [NexoPhase1021Gap15Direct.O,Prog.at] at P
  omega
theorem no232 (z : Point) : ¬R370Y58232.Cut (I z) := by
  rintro ⟨t,eq⟩
  have P := mod27 z
  rw [eq,R370Y58232Active.row232] at P
  omega
theorem no58 (z : Point) : ¬R370Y58.Cut (I z) := by
  rintro ⟨t,eq⟩
  have P := mod27 z
  rw [eq] at P
  simp only [R370Y58.a,Prog.at] at P
  omega
theorem screen2 (z : Point) : R370Scale2RouterActive.Updated (I z) ↔
    Job104Phase1021Gap15EvenDelta.Updated (I z) := by
  rw [screen]
  unfold R370Y58ComplementRebase.Updated R370Y58ComplementRebase.Prior Gap3PrincipalAfterHeight.Updated Gap3PrincipalAfterHeight.Prior
    R370Y58HeightActive.Updated R370Y58HeightActive.Prior R370Y58232.Updated R370Y58232Active.Prior R370Y58.Updated R370Y58Job106.Prior Job106Phase1021Gap3HeightDelta.Updated Job105Phase1021Gap3ProjectionDelta.Updated
  simp only [noComplement,noPrincipal,noHeight,no232,no58,no106,no105,or_false]



end CofLegacyScreen


namespace CofLegacyJobs
open Phase85Unweighted


set_option maxHeartbeats 600000
set_option maxRecDepth 8192
theorem no104 (z : Point) : ¬Job104Phase1021Gap15EvenDelta.Added (I z) := by
  intro hit
  obtain ⟨v,a,b,q,eq,_⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [NexoPhase1021Gap15Direct.O,Prog.at,Nat.mul_assoc] at P
  omega
theorem no103 (z : Point) : ¬Job103Phase1021Gap15Delta.Added (I z) := by
  intro hit
  obtain ⟨v,a,b,q,eq,_⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [NexoPhase1021Gap15Direct.O,Prog.at,Nat.mul_assoc] at P
  omega
theorem no102 (z : Point) : ¬Job102Phase1021SignedGap6Delta.Added (I z) := by
  intro hit
  obtain ⟨v,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Job102Phase1021SignedGap6Delta.origin,NexoPhase1021SignedGap6Direct.O,Prog.at,Nat.mul_assoc] at P
  omega
theorem no101 (z : Point) : ¬Job101Phase1021Shadow39Delta.Added (I z) := by
  intro hit
  obtain ⟨v,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Job101Phase1021Shadow39Delta.origin,NexoPhase1021Shadow39.Whole,Nat.mul_assoc] at P
  omega
theorem no100 (z : Point) : ¬Job100Phase1021Gap6Delta.Added (I z) := by
  intro hit
  obtain ⟨g,gm,v,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Job100Phase1021Gap6Delta.origin,NexoPhase1021Gap6Direct.O,Prog.at,Nat.mul_assoc] at P
  omega
theorem no99 (z : Point) : ¬Job99WholeEvenRest28Delta1021.Added (I z) := by
  intro hit
  obtain ⟨v,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Job99WholeEvenRest28Delta1021.origin,NexoEvenRest28Uniform.O,Prog.at,Nat.mul_assoc] at P
  omega
theorem no98 (z : Point) : ¬Job98WholeOddRest28Delta1021.Added (I z) := by
  intro hit
  obtain ⟨v,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Job98WholeOddRest28Delta1021.origin,NexoWholeOddRest28.root,NexoShared29Bank.O,Prog.at,Nat.mul_assoc] at P
  omega
theorem no95 (z : Point) : ¬Job95PaletteHistory63Delta1021.Added (I z) := by
  intro hit
  obtain ⟨g,gm,v,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Job95PaletteHistory63Delta1021.origin,NexoPaletteHistoricalBridge63Variable.O,Prog.at,Nat.mul_assoc] at P
  omega
theorem no94 (z : Point) : ¬Job94PaletteChainDelta1021.Added (I z) := by
  intro hit
  obtain ⟨g,gm,v,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Job94PaletteChainDelta1021.origin,NexoPaletteChainBank.lift,NexoPaletteChainBank.O,NexoShared29Bank.O,Prog.at,Nat.mul_assoc] at P
  omega
theorem no93 (z : Point) : ¬Job93Shared29BankDelta1021.Added (I z) := by
  intro hit
  obtain ⟨g,gm,v,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Job93Shared29BankDelta1021.origin,NexoShared29Bank.lift,NexoShared29Bank.O,Prog.at,Nat.mul_assoc] at P
  omega
theorem no92 (z : Point) : ¬Job92Shared14BankDelta1021.Added (I z) := by
  intro hit
  obtain ⟨g,gm,v,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Job92Shared14BankDelta1021.origin,NexoShared14Bank.lift,NexoShared14Bank.O,Prog.at,Nat.mul_assoc] at P
  omega
theorem no90 (z : Point) : ¬Job90OddRest28Anchor33Delta1021.Added (I z) := by
  intro hit
  obtain ⟨v,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Job90OddRest28Anchor33Delta1021.origin,NexoOddRest28Anchor33.O,Prog.at,Nat.mul_assoc] at P
  omega
theorem no97 (z : Point) : ¬Job97UniformIx2TripleDelta1021.Added (I z) := by
  intro hit
  rcases hit.1 with ⟨g,gm,v,eq⟩ | ⟨g,gm,v,eq⟩
  · have P := phase z
    rw [eq] at P
    simp only [Job97UniformIx2TripleDelta1021.origin,NexoUniformIx2Bridge.O,NexoUniformIx2Bridge.lift,Prog.at,Nat.mul_assoc] at P
    omega
  · have P := phase z
    rw [eq] at P
    simp only [Job97UniformIx2TripleDelta1021.originT,NexoPaletteTripleCommonBank.O,NexoPaletteTripleCommonBank.lift,Prog.at,Nat.mul_assoc] at P
    omega
theorem no96 (z : Point) : ¬Job96PaletteGuardedIx2Delta1021.Added (I z) := by
  intro hit
  rcases hit.1 with ⟨v,eq⟩ | ⟨v,eq⟩ <;>
    have P := phase z <;> rw [eq] at P <;>
    simp only [Job96PaletteGuardedIx2Delta1021.origin,NexoPaletteGuardedIx2Bank.O,Prog.at,Nat.mul_assoc] at P <;> omega
theorem no91 (z : Point) : ¬Job91OddRest28W23Delta1021.Added (I z) := by
  intro hit
  rcases hit.1 with ⟨v,eq⟩ | ⟨v,eq⟩
  · have P := phase z
    rw [eq] at P
    simp only [Job91OddRest28W23Delta1021.origin2,NexoOddRest28AnchorW2.O,Prog.at] at P
    omega
  · have P := phase z
    rw [eq] at P
    simp only [Job91OddRest28W23Delta1021.origin3,NexoOddRest28AnchorW3.O,Prog.at] at P
    omega
theorem screen (z : Point) : R370Scale2RouterActive.Updated (I z) ↔ Job89AnchorX50Inv3MaxDelta1021.Updated (I z) := by
  rw [CofLegacyScreen.screen2]
  unfold Job104Phase1021Gap15EvenDelta.Updated Job103Phase1021Gap15Delta.Updated Job102Phase1021SignedGap6Delta.Updated Job101Phase1021Shadow39Delta.Updated Job100Phase1021Gap6Delta.Updated Job99WholeEvenRest28Delta1021.Updated Job98WholeOddRest28Delta1021.Updated Job97UniformIx2TripleDelta1021.Updated Job96PaletteGuardedIx2Delta1021.Updated Job95PaletteHistory63Delta1021.Updated Job94PaletteChainDelta1021.Updated Job93Shared29BankDelta1021.Updated Job92Shared14BankDelta1021.Updated Job91OddRest28W23Delta1021.Updated Job90OddRest28Anchor33Delta1021.Updated
  simp only [no104,no103,no102,no101,no100,no99,no98,no97,no96,no95,no94,no93,no92,no91,no90,or_false]
theorem noQ19 (z : Point)(t : Nat) : I z≠Q19Second.org t := by
  intro eq
  have P := phase z
  rw [eq] at P
  simp only [Q19Second.org,Q19Mask.org,Rest28Shadow34.a,Rest28Shadow34.ad] at P
  omega
theorem no167 (z : Point)(t : Nat) : I z≠K16Q64.A.at t := by
  intro eq
  have P := phase z
  rw [eq] at P
  simp only [K16Q64.A,Prog.at] at P
  omega
theorem no89 (z : Point) : ¬Job89AnchorX50Inv3MaxDelta1021.Added (I z) := by
  intro hit
  obtain ⟨v,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Job89AnchorX50Inv3MaxDelta1021.origin,NexoAnchorX50Inv3Max.O,Prog.at] at P
  omega
theorem no88 (z : Point) : ¬Job88Early75MaxDelta1021.Added (I z) := by
  intro hit
  obtain ⟨v,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Job88Early75MaxDelta1021.origin,NexoJob87Early75Max.O,Prog.at] at P
  omega
theorem no87 (z : Point) : ¬Job87EarlyAnchor75Delta1021.Added (I z) := by
  intro hit
  obtain ⟨v,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Job87EarlyAnchor75Delta1021.origin,NexoJob86EarlyAnchor75.O,Prog.at] at P
  omega
theorem no86 (z : Point) : ¬Job86V83FiveDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no85 (z : Point) : ¬Job85V82SevenDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no84 (z : Point) : ¬Job84V81ReverseDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no83 (z : Point) : ¬Job83V80MinusDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no82 (z : Point) : ¬Job82V79HeightDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no81 (z : Point) : ¬Job81V78GapTwoDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no80 (z : Point) : ¬Job80V77UnionDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no79 (z : Point) : ¬Job79V76WideDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no78 (z : Point) : ¬Job78V75DirectDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no77 (z : Point) : ¬Job77V73DirectDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no76 (z : Point) : ¬Job76RedV52Delta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no75 (z : Point) : ¬Job75RedV51Delta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no74 (z : Point) : ¬Job74RedV50Delta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no73 (z : Point) : ¬Job73RedV49Delta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no72 (z : Point) : ¬Job72RedV48Delta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no71 (z : Point) : ¬Job71RedV47JointDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no70 (z : Point) : ¬Job70RedV47Delta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no69 (z : Point) : ¬Job69RedRecutDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no68 (z : Point) : ¬Job68RedV45Delta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no67 (z : Point) : ¬Job67RationalHeightDelta.Added (I z) := by
  intro hit
  obtain ⟨g,gm,w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no66 (z : Point) : ¬Job66RedV44Delta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no65 (z : Point) : ¬Job65H9RationalDelta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no64 (z : Point) : ¬Job64RedV43Delta1021.Added (I z) := by
  intro hit
  obtain ⟨g,gm,w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no63 (z : Point) : ¬Job63ThreeEvenOddDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no62 (z : Point) : ¬Job62ThreeEvenDelta1021.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no61 (z : Point) : ¬Job61RedV41Delta1021.Added (I z) := by
  intro hit
  obtain ⟨g,gm,w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no60 (z : Point) : ¬Job60ExtraEvenDelta1021.Added (I z) := by
  intro hit
  obtain ⟨g,gm,w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no59 (z : Point) : ¬Job59Run2Delta1021.Added (I z) := by
  intro hit
  obtain ⟨g,gm,w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no58 (z : Point) : ¬Job58Gap8Delta1021.Added (I z) := by
  intro hit
  obtain ⟨g,gm,w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no57 (z : Point) : ¬Job57Gap14Delta1021.Added (I z) := by
  intro hit
  obtain ⟨g,gm,w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no56 (z : Point) : ¬Job56Gap47Delta1021.Added (I z) := by
  intro hit
  obtain ⟨g,gm,c,cm,w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no55 (z : Point) : ¬Job55Gap54Delta1021.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no54 (z : Point) : ¬Job54Offset17Delta1021.Added (I z) := by
  intro hit
  obtain ⟨g,gm,w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no53 (z : Point) : ¬Job53T45Delta1021.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no51 (z : Point) : ¬Job51AllDelta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact no167 z _ eq
theorem no50 (z : Point) : ¬Job50ExceptTwoDelta.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact no167 z _ eq
theorem no49 (z : Point) : ¬Job49CommonHistoricDelta.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact no167 z _ eq
theorem no48 (z : Point) : ¬Job48CommonDeepDelta.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact no167 z _ eq
theorem no47 (z : Point) : ¬Job47Common75Delta.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact no167 z _ eq
theorem no46 (z : Point) : ¬Job46Red19Delta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact no167 z _ eq
theorem no45 (z : Point) : ¬Job45CommonLow167Delta.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact no167 z _ eq
theorem no44 (z : Point) : ¬Job44Low43Delta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact no167 z _ eq
theorem no43 (z : Point) : ¬Job43MixedEven167Delta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact no167 z _ eq
theorem no42 (z : Point) : ¬Job42HighShadow167H9Delta.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact no167 z _ eq
theorem no41 (z : Point) : ¬Job41HighShadow9Delta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no40 (z : Point) : ¬Job40HighShadow13Delta.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact no167 z _ eq
theorem no39 (z : Point) : ¬Job39HighShadowDelta.Added (I z) := by
  intro hit
  rcases hit.1 with ⟨w,eq⟩ | ⟨w,eq⟩
  · exact no167 z _ eq
  · exact noQ19 z _ eq
theorem no38 (z : Point) : ¬Job38Positive2Delta.Added (I z) := by
  intro hit
  rcases hit.1 with ⟨w,eq⟩ | ⟨w,eq⟩
  · exact no167 z _ eq
  · exact noQ19 z _ eq
theorem no37 (z : Point) : ¬Job37CrossCycleChain229Delta.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact no167 z _ eq
theorem screen2 (z : Point) : R370Scale2RouterActive.Updated (I z) ↔ Job34to36CrossCycleDelta.Updated (I z) := by
  rw [screen]
  unfold Job89AnchorX50Inv3MaxDelta1021.Updated Job88Early75MaxDelta1021.Updated Job87EarlyAnchor75Delta1021.Updated Job86V83FiveDelta1021.Updated Job85V82SevenDelta1021.Updated Job84V81ReverseDelta1021.Updated Job83V80MinusDelta1021.Updated Job82V79HeightDelta1021.Updated Job81V78GapTwoDelta1021.Updated Job80V77UnionDelta1021.Updated Job79V76WideDelta1021.Updated Job78V75DirectDelta1021.Updated Job77V73DirectDelta1021.Updated Job76RedV52Delta1021.Updated Job75RedV51Delta1021.Updated Job74RedV50Delta1021.Updated Job73RedV49Delta1021.Updated Job72RedV48Delta1021.Updated Job71RedV47JointDelta1021.Updated Job70RedV47Delta1021.Updated Job69RedRecutDelta1021.Updated Job68RedV45Delta1021.Updated Job67RationalHeightDelta.Updated Job66RedV44Delta1021.Updated Job65H9RationalDelta.Updated Job64RedV43Delta1021.Updated Job63ThreeEvenOddDelta1021.Updated Job62ThreeEvenDelta1021.Updated Job61RedV41Delta1021.Updated Job60ExtraEvenDelta1021.Updated Job59Run2Delta1021.Updated Job58Gap8Delta1021.Updated Job57Gap14Delta1021.Updated Job56Gap47Delta1021.Updated Job55Gap54Delta1021.Updated Job54Offset17Delta1021.Updated Job53T45Delta1021.Updated Job51AllDelta.Updated Job50ExceptTwoDelta.Updated Job49CommonHistoricDelta.Updated Job48CommonDeepDelta.Updated Job47Common75Delta.Updated Job46Red19Delta.Updated Job45CommonLow167Delta.Updated Job44Low43Delta.Updated Job43MixedEven167Delta.Updated Job42HighShadow167H9Delta.Updated Job41HighShadow9Delta.Updated Job40HighShadow13Delta.Updated Job39HighShadowDelta.Updated Job38Positive2Delta.Updated Job37CrossCycleChain229Delta.Updated
  simp only [no89,no88,no87,no86,no85,no84,no83,no82,no81,no80,no79,no78,no77,no76,no75,no74,no73,no72,no71,no70,no69,no68,no67,no66,no65,no64,no63,no62,no61,no60,no59,no58,no57,no56,no55,no54,no53,no51,no50,no49,no48,no47,no46,no45,no44,no43,no42,no41,no40,no39,no38,no37,or_false]
theorem no34 (z : Point) : ¬Job34to36CrossCycleDelta.Added (I z) := by
  intro hit
  obtain ⟨q,w,eq⟩ := hit.1
  exact no167 z _ eq
theorem no33 (z : Point) : ¬Job33Charge20EndpointsDelta.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact no167 z _ eq
theorem no32 (z : Point) : ¬Job32Shadow17BridgeDelta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact no167 z _ eq
theorem no31 (z : Point) : ¬Job31R39ShadowSourceDelta.Added (I z) := by
  intro hit
  obtain ⟨g,gm,w,eq⟩ := hit.1
  exact no167 z _ eq
theorem no30 (z : Point) : ¬Job30R39TerminalBankDelta.Added (I z) := by
  intro hit
  obtain ⟨g,gm,w,eq⟩ := hit.1
  exact no167 z _ eq
theorem no29 (z : Point) : ¬Job29R39AdjacentDelta.Added (I z) := by
  intro hit
  obtain ⟨g,gm,w,eq⟩ := hit.1
  exact no167 z _ eq
theorem no28 (z : Point) : ¬Job28AstraBankDelta.Added (I z) := by
  intro hit
  obtain ⟨g,gm,w,eq⟩ := hit.1
  exact no167 z _ eq
theorem no27 (z : Point) : ¬Job27Wide64Delta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact no167 z _ eq
theorem no26 (z : Point) : ¬Job26Gap6OddInverseDelta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact no167 z _ eq
theorem no25 (z : Point) : ¬Job25Chain83Delta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no24 (z : Point) : ¬Job24Gap6DirectDelta.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact no167 z _ eq
theorem no22 (z : Point) : ¬Job22Wide198Delta.Added (I z) := by
  intro hit
  obtain ⟨w,h,eq⟩ := hit.1
  exact no167 z _ eq
theorem no21 (z : Point) : ¬Job21Wide145Delta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact noQ19 z _ eq
theorem no20 (z : Point) : ¬Job20H200Delta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  exact no167 z _ eq
theorem screen3 (z : Point) : R370Scale2RouterActive.Updated (I z) ↔ Independent469Delta.Updated (I z) := by
  rw [screen2]
  unfold Job34to36CrossCycleDelta.Updated Job33Charge20EndpointsDelta.Updated Job32Shadow17BridgeDelta.Updated Job31R39ShadowSourceDelta.Updated Job30R39TerminalBankDelta.Updated Job29R39AdjacentDelta.Updated Job28AstraBankDelta.Updated Job27Wide64Delta.Updated Job26Gap6OddInverseDelta.Updated Job25Chain83Delta.Updated Job24Gap6DirectDelta.Updated Job22Wide198Delta.Updated Job21Wide145Delta.Updated Job20H200Delta.Updated
  simp only [no34,no33,no32,no31,no30,no29,no28,no27,no26,no25,no24,no22,no21,no20,or_false]



end CofLegacyJobs


namespace CofLegacyBanks
open Phase85Unweighted


set_option maxHeartbeats 600000
set_option maxRecDepth 8192
theorem noRefined (z : Point)(r m w : Nat) : I z≠(CrossInverse1175RefinedV3.root r m).at w := by
  intro eq
  have P := phase z
  rw [eq] at P
  simp only [CrossInverse1175RefinedV3.root,Prog.at,Nat.mul_assoc] at P
  omega
theorem noGeneric (z : Point)(r w : Nat) : I z≠(CrossInverse1175GenericTwoLeavesV2.root r).at w := by
  intro eq
  have P := phase z
  rw [eq] at P
  simp only [CrossInverse1175GenericTwoLeavesV2.root,Prog.at,Nat.mul_assoc] at P
  omega
theorem noDyadic (z : Point) (r : ShadowBurdaDyadicAdjacent.Row) (rm : r∈ShadowBurdaDyadicAdjacent.entries) (t : Nat) : I z≠r.e.root.at t := by
  intro eq
  have P := phase z
  rw [eq,ShadowBurdaDyadicAdjacentNet.phase r rm t] at P
  have B : ShadowBurdaDyadicAdjacent.entries.all (fun r => decide (r.e.root.a≠1137))=true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp B r rm)) P
theorem noBank0 (z : Point) : ¬Independent469Delta.Added (I z) := by
  intro hit
  obtain ⟨x,xm,w,eq⟩ := hit.1
  exact noRefined z _ _ _ eq
theorem noBank1 (z : Point) : ¬CommonCore238Delta.Added (I z) := by
  intro hit
  obtain ⟨x,xm,w,eq⟩ := hit.1
  exact noRefined z _ _ _ eq
theorem noBank2 (z : Point) : ¬Refined201240Delta.Added (I z) := by
  intro hit
  rcases hit.1 with ⟨x,xm,w,eq⟩ | ⟨w,eq⟩ <;> exact noRefined z _ _ _ eq
theorem noBank3 (z : Point) : ¬Signature340Delta.Added (I z) := by
  intro hit
  obtain ⟨x,xm,w,eq⟩ := hit.1
  exact noGeneric z _ _ eq
theorem noBank4 (z : Point) : ¬Bank108Delta.Added (I z) := by
  intro hit
  rcases hit.1 with ⟨x,xm,w,eq⟩ | ⟨x,xm,w,eq⟩ <;> exact noGeneric z _ _ eq
theorem noBank5 (z : Point) : ¬Holdout81Delta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [CrossInverse1175Holdout81.root,Prog.at] at P
  omega
theorem noBank6 (z : Point) : ¬CrossInverseR5FullDelta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [CrossInverseR5TwoLeavesV2.root,Prog.at] at P
  omega
theorem noBank7 (z : Point) : ¬CrossInverseR1R5Delta.Added (I z) := by
  intro hit
  rcases hit.1 with ⟨w,eq⟩ | ⟨w,h,b,_,_,eq⟩
  · have P := phase z
    rw [eq] at P
    simp only [CrossInverseV8R1Final.root,Prog.at] at P
    omega
  · have P := phase z
    rw [eq] at P
    simp only [Shadow1175Cut19BarrierV2.root,Prog.at,Nat.mul_assoc] at P
    omega
theorem noBank8 (z : Point) : ¬CrossInverseV8Delta.Added (I z) := by
  intro hit
  rcases hit.1 with ⟨w,eq⟩ | ⟨w,eq⟩ | ⟨w,eq⟩ | ⟨w,eq⟩ | ⟨w,eq⟩ | ⟨w,eq⟩
  · have P := phase z
    rw [eq] at P
    simp only [DifferenceFourCrossInverse27V2.root,Prog.at] at P
    omega
  · have P := phase z
    rw [eq] at P
    simp only [CrossInverseV8R2V2.root,Prog.at] at P
    omega
  · have P := phase z
    rw [eq] at P
    simp only [CrossInverseV8R3V2.root,Prog.at] at P
    omega
  · have P := phase z
    rw [eq] at P
    simp only [CrossInverseV8R4V2.root,Prog.at] at P
    omega
  · have P := phase z
    rw [eq] at P
    simp only [CrossInverseV8R6V2.root,Prog.at] at P
    omega
  · have P := phase z
    rw [eq] at P
    simp only [CrossInverseV8R7V2.root,Prog.at] at P
    omega
theorem noBank9 (z : Point) : ¬CrossInverse31Delta.Added (I z) := by
  intro hit
  obtain ⟨w,eq⟩ := hit.1
  have P := phase z
  rw [eq] at P
  simp only [Nine1175CrossInverse31V3.root,Prog.at] at P
  omega
theorem screen (z : Point) : R370Scale2RouterActive.Updated (I z) ↔ SignedUniversalDelta.Updated (I z) := by
  rw [CofLegacyJobs.screen3]
  unfold Independent469Delta.Updated CommonCore238Delta.Updated Refined201240Delta.Updated Signature340Delta.Updated Bank108Delta.Updated Holdout81Delta.Updated CrossInverseR5FullDelta.Updated CrossInverseR1R5Delta.Updated CrossInverseV8Delta.Updated CrossInverse31Delta.Updated
  simp only [noBank0,noBank1,noBank2,noBank3,noBank4,noBank5,noBank6,noBank7,noBank8,noBank9,or_false]
theorem noD0 (z : Point) : ¬SignedRationalUniversalDirectNetV2.Guard (I z) := by
  rintro ⟨_,_,r,rm,t,n,h,b,d,l,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD1 (z : Point) : ¬FacundoSignedRationalGapZeroNetV2.Guard (I z) := by
  rintro ⟨_,_,r,rm,t,n,b,v,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD2 (z : Point) : ¬ShadowBurdaDyadicSignedBridge19AdaptiveNetV2.Guard (I z) := by
  rintro ⟨_,_,r,rm,t,n,k,d,b,v,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD3 (z : Point) : ¬ShadowBurdaDyadicMod3Net.Guard (I z) := by
  rintro ⟨_,_,r,rm,t,h,b,v,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD4 (z : Point) : ¬ShadowBurdaDyadicMod16ThreeNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,t,h,b,v,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD5 (z : Point) : ¬ShadowBurdaDyadicEvenReturnNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,t,h,b,v,k,d,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD6 (z : Point) : ¬ShadowBurdaDyadicMod1NetV2.Guard (I z) := by
  rintro ⟨_,_,r,rm,t,h,b,v,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD7 (z : Point) : ¬ShadowBurdaDyadicInverseWholeNetV2.Guard (I z) := by
  rintro ⟨_,_,r,rm,t,p,h,c,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD8 (z : Point) : ¬ShadowBurdaDyadicInverseNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,t,p,h,c,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD9 (z : Point) : ¬ShadowBurdaDyadicGapMeetNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,n,j,u,p,k,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD10 (z : Point) : ¬ShadowBurdaDyadicGapNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,n,j,u,p,k,c,q,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD11 (z : Point) : ¬ShadowBurdaDyadicGapEvenNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,n,j,u,p,k,c,q,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD12 (z : Point) : ¬ShadowBurdaDyadicQuadOddNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,n,u,v,w,z,t,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD13 (z : Point) : ¬ShadowBurdaDyadicQuadOddNegativeNetV4.Guard (I z) := by
  rintro ⟨_,_,r,rm,n,u,v,w,z,t,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD14 (z : Point) : ¬ShadowBurdaDyadicTripleOddNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,n,j,b,d,u,v,w,t,h,c,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD15 (z : Point) : ¬ShadowBurdaDyadicTripleOddNegativeNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,n,j,b,d,u,v,w,t,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD16 (z : Point) : ¬ShadowBurdaDyadicMultiOddNetV2.Guard (I z) := by
  rintro ⟨_,_,r,rm,n,j,b,u,v,t,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD17 (z : Point) : ¬ShadowBurdaDyadicMultiOddNegativeNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,n,j,b,u,v,t,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD18 (z : Point) : ¬ShadowBurdaDyadicSingleOddEvenEndNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,n,j,u,p,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD19 (z : Point) : ¬ShadowBurdaDyadicOddOneNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,n,t,h,c,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD20 (z : Point) : ¬ShadowBurdaDyadicSingleOddNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,n,j,u,t,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD21 (z : Point) : ¬ShadowBurdaDyadicEvenNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,t,h,b,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD22 (z : Point) : ¬ShadowBurdaDyadicOddNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,n,t,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noD23 (z : Point) : ¬ShadowBurdaDyadicAdjacentNet.Guard (I z) := by
  rintro ⟨_,_,r,rm,t,p,h,c,eq,_⟩
  exact noDyadic _ r rm _ eq
theorem noSigned (z : Point) : ¬ShadowBurdaDyadicSignedBridge19Net.Guard (I z) := by
  rintro ⟨w,eq⟩
  have P := phase z
  rw [eq] at P
  simp only [ShadowBurdaDyadicSignedBridge19V2.root,Prog.at] at P
  omega
theorem noIndex (z : Point)(w : Nat) : I z≠Forward1175V146Delta.index w := by
  intro eq
  have P := phase z
  rw [eq] at P
  simp only [Forward1175V146Delta.index,Forward1175ThreeDelta.a] at P
  omega
theorem noOrigin (z : Point)(w : Nat) : I z≠Q8TripleDelta.origin w := noIndex z _
theorem noQ128 (z : Point) : ¬WholeQ128Delta.Q128Cut (I z) := by
  rintro ⟨n,eq⟩
  exact noOrigin z _ eq
theorem noQ64 (z : Point) : ¬Q64Gap4Delta.Added (I z) := by
  rintro ⟨n,eq⟩
  exact noOrigin z _ eq
theorem noQ32 (z : Point) : ¬Q32Gap4Delta.Added (I z) := by
  rintro ⟨n,eq⟩
  exact noOrigin z _ eq
theorem noQ16 (z : Point) : ¬Q16EdgeDelta.Added (I z) := by
  rintro ⟨n,eq⟩
  exact noOrigin z _ eq
theorem noQ8 (z : Point) : ¬Q8TripleDelta.Q8Cut (I z) := by
  rintro ⟨n,eq⟩
  exact noOrigin z _ eq
theorem noQ4 (z : Point) : ¬Q4EvenEndDelta.Q4Cut (I z) := by
  rintro ⟨n,eq⟩
  exact noIndex z _ eq
theorem noMerge (z : Point) : ¬MergeDyadicDelta.MergeCut (I z) := by
  rintro ⟨n,_,eq⟩
  exact noIndex z _ eq
theorem noOdd (z : Point) : ¬OddAllDyadicDelta.OddCut (I z) := by
  rintro ⟨n,_,eq⟩
  exact noIndex z _ eq
theorem screen2 (z : Point) : R370Scale2RouterActive.Updated (I z) ↔ BurdaDirectLowDelta.Updated (I z) := by
  rw [screen]
  unfold SignedUniversalDelta.Updated FacundoGapZeroDelta.Updated SignedBridge19AdaptiveDelta.Updated SignedBridge19Delta.Updated Mod3Mod16Delta.Updated EvenReturnMod1Delta.Updated WholeQ128Delta.Updated DyadicInverseDelta.Updated Q64Gap4Delta.Updated Q32Gap4Delta.Updated GapMeetDelta.Updated GapBothDelta.Updated Q16EdgeDelta.Updated QuadOddBothDelta.Updated Q8TripleDelta.Updated MultiOddBothDelta.Updated Q4EvenEndDelta.Updated MergeDyadicDelta.Updated DyadicEvenOddDelta.Updated OddAllDyadicDelta.Updated
  simp only [SignedUniversalDelta.Added,FacundoGapZeroDelta.Added,SignedBridge19AdaptiveDelta.Added,SignedBridge19Delta.Added,Mod3Mod16Delta.Added,EvenReturnMod1Delta.Added,WholeQ128Delta.Added,DyadicInverseDelta.Added,GapMeetDelta.Added,GapBothDelta.Added,QuadOddBothDelta.Added,Q8TripleDelta.Added,MultiOddBothDelta.Added,Q4EvenEndDelta.Added,MergeDyadicDelta.Added,DyadicEvenOddDelta.Added,OddAllDyadicDelta.Added,WholeQ128Delta.WholeCut,Q8TripleDelta.TripleCut,MergeDyadicDelta.DyadicCut,noD0,noD1,noD2,noD3,noD4,noD5,noD6,noD7,noD8,noD9,noD10,noD11,noD12,noD13,noD14,noD15,noD16,noD17,noD18,noD19,noD20,noD21,noD22,noD23,noSigned,noQ128,noQ64,noQ32,noQ16,noQ8,noQ4,noMerge,noOdd,or_false,false_or]


end CofLegacyBanks


namespace CofLegacyBase
open Phase85Unweighted


open CofLegacyBanks (noIndex)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
theorem noForward (z : Point)(u : Nat) : I z≠Forward1175ThreeDelta.a u := by
  intro eq
  have P := phase z
  rw [eq] at P
  simp only [Forward1175ThreeDelta.a] at P
  omega
theorem noAdjacent (z : Point) (e : ShadowBurdaGenericGroup.Entry) (em : e∈ShadowBurdaAdjacentAdaptiveV3.entries) (t : Nat) : I z≠e.root.at t := by
  intro eq
  have P := phase z
  rw [eq] at P
  have B : ShadowBurdaAdjacentAdaptiveV3.entries.all (fun e => decide (e.root.a<2048 ∧ e.root.a≠1137 ∧ e.root.d=2048))=true := by decide +kernel
  obtain ⟨hl,ne,hd⟩ := of_decide_eq_true (List.all_eq_true.mp B e em)
  unfold Prog.at at P
  rw [hd,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl] at P
  exact ne P
theorem noThree (z : Point) : ¬ShadowBurdaThreeBank.Guard (I z) := by
  rintro ⟨_,_,b,bm,e,em,r,rm,w,eq⟩
  have B : ShadowBurdaThreeBank.banks.all (fun b => (ShadowBurdaThreeBank.safeEntries b).all (fun e => decide (e.root.a<2048 ∧ e.root.a≠1137 ∧ e.root.d=2048)))=true := by decide +kernel
  obtain ⟨hl,ne,hd⟩ := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp B b bm) e em)
  have P := phase z
  rw [eq] at P
  unfold ShadowBurdaGenericCheck.cylinder Prog.at at P
  rw [hd,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl] at P
  exact ne P
theorem noAdj (z : Point) : ¬ShadowBurdaAdjacentAdaptiveV3.Guard (I z) := by
  rintro ⟨_,_,e,em,t,p,h,c,eq,_⟩
  exact noAdjacent z e em t eq
theorem noEven (z : Point) : ¬ShadowBurdaAdjacentEvenV2.Guard (I z) := by
  rintro ⟨_,_,e,em,t,h,b,eq,_⟩
  exact noAdjacent z e em t eq
theorem noR0 (z : Point) : ¬ShadowBurdaDirectLowV2.Guard (I z) := by
  rintro ⟨_,_,e,em,t,q,u,w,eq,_⟩
  exact CofLegacyScreen.noRow z e em t eq
theorem noR1 (z : Point) : ¬ShadowBurdaRational13LowNetV2.Guard (I z) := by
  rintro ⟨_,_,e,em,t,q,u,w,eq,_⟩
  exact CofLegacyScreen.noRow z e em t eq
theorem noR2 (z : Point) : ¬ShadowBurdaRational13CheapNet.Guard (I z) := by
  rintro ⟨_,_,e,em,t,q,u,w,eq,_⟩
  exact CofLegacyScreen.noRow z e em t eq
theorem noR3 (z : Point) : ¬ShadowBurdaRational13HistoricalNet.Guard (I z) := by
  rintro ⟨_,_,e,em,t,q,u,w,eq,_⟩
  exact CofLegacyScreen.noRow z e em t eq
theorem noR4 (z : Point) : ¬ShadowBurdaRational13NetV2.Guard (I z) := by
  rintro ⟨_,_,e,em,t,q,u,w,eq,_⟩
  exact CofLegacyScreen.noRow z e em t eq
theorem noF0 (z : Point) : ¬Nine1175Odd1Delta.Added (I z) := by
  rintro ⟨n,eq⟩
  exact noIndex z _ eq
theorem noF1 (z : Point) : ¬Nine1175EvenDelta.Added (I z) := by
  rintro ⟨k,_,_,_,eq⟩
  exact noIndex z _ eq
theorem noF2 (z : Point) : ¬Nine1175ReverseDelta.Added (I z) := by
  rintro ⟨k,_,eq⟩
  exact noIndex z _ eq
theorem noF3 (z : Point) : ¬Nine1175TableDelta.Added (I z) := by
  rintro ⟨k,_,eq⟩
  exact noIndex z _ eq
theorem noF4 (z : Point) : ¬Nine1175HighDelta.Added (I z) := by
  rintro ⟨k,h,b,_,_,_,eq⟩
  exact noIndex z _ eq
theorem noF5 (z : Point) : ¬Nine1175H8Delta.Added (I z) := by
  rintro ⟨t,eq⟩
  exact noIndex z _ eq
theorem noF6 (z : Point) : ¬Forward1175InverseNineDelta.Added (I z) := by
  rintro ⟨k,_,_,eq⟩
  exact noIndex z _ eq
theorem noF7 (z : Point) : ¬Forward1175DifferenceFourMinusDelta.Added (I z) := by
  rintro ⟨w,_,_,eq⟩
  exact noIndex z _ eq
theorem noF8 (z : Point) : ¬Forward1175DifferenceFourAdaptiveDelta.Added (I z) := by
  rintro ⟨w,_,eq⟩
  exact noIndex z _ eq
theorem noF9 (z : Point) : ¬Forward1175DifferenceFourSelectorDelta.Added (I z) := by
  rintro ⟨w,_,_,eq⟩
  exact noIndex z _ eq
theorem noF10 (z : Point) : ¬Forward1175V80Delta.Added (I z) := by
  rintro ⟨v,_,eq⟩
  exact noIndex z _ eq
theorem noF11 (z : Point) : ¬Forward1175V146Delta.Added (I z) := by
  rintro ⟨v,_,eq⟩
  exact noIndex z _ eq
theorem noF12 (z : Point) : ¬Forward1175T24Delta.Added (I z) := by
  rintro ⟨t,_,eq⟩
  exact noForward z _ eq
theorem noF13 (z : Point) : ¬Forward1175NeighborDelta.Added (I z) := by
  rintro ⟨u,_,eq⟩
  exact noForward z _ eq
theorem noF14 (z : Point) : ¬Forward1175ThreeDelta.Added (I z) := by
  rintro ⟨u,_,eq⟩
  exact noForward z _ eq
theorem noPoint (z : Point) : ¬Forward1175PointDelta.Added (I z) := by
  intro eq
  have P := phase z
  change I z=49448809036951 at eq
  rw [eq] at P
  contradiction
theorem no471 (z : Point) : ¬ForwardDyadic471Delta.Added (I z) := by
  rintro ⟨u,_,_,_,eq⟩
  have P := phase z
  rw [eq] at P
  simp only [ForwardDyadic471Delta.a] at P
  omega
theorem noComplement (z : Point) : ¬ForwardDyadicComplementDelta.Added (I z) := by
  intro hit
  rcases hit with ⟨u,_,_,eq⟩ | ⟨u,_,_,eq⟩ <;> have P := phase z <;> rw [eq] at P <;> omega
theorem noDyadic (z : Point) : ¬ForwardDyadicDelta.Added (I z) := by
  intro hit
  rcases hit with ⟨u,_,_,eq⟩ | ⟨u,_,eq⟩ <;> have P := phase z <;> rw [eq] at P <;> omega
theorem noOld471 (z : Point) : ¬Forward471Delta.Added (I z) := by
  rintro ⟨u,eq⟩
  have P := phase z
  rw [eq] at P
  simp only [Forward471Delta.a] at P
  omega
theorem noOld1037 (z : Point) : ¬Forward1037Delta.Added (I z) := by
  rintro ⟨u,eq⟩
  have P := phase z
  rw [eq] at P
  omega
theorem screen (z : Point) : R370Scale2RouterActive.Updated (I z) ↔ CompressionDelta.Updated (I z) := by
  rw [CofLegacyBanks.screen2]
  unfold BurdaDirectLowDelta.Updated Nine1175Odd1Delta.Updated Nine1175EvenDelta.Updated Nine1175ReverseDelta.Updated Nine1175TableDelta.Updated Nine1175HighDelta.Updated BurdaLow13Delta.Updated BurdaCheap13Delta.Updated BurdaHistorical13Delta.Updated BurdaRational13Delta.Updated Nine1175H8Delta.Updated BurdaAdjacentEvenDelta.Updated Forward1175InverseNineDelta.Updated BurdaAdjacentDelta.Updated Forward1175DifferenceFourMinusDelta.Updated Forward1175DifferenceFourAdaptiveDelta.Updated BurdaThreeDelta.Updated Forward1175DifferenceFourSelectorDelta.Updated Forward1175V80Delta.Updated Forward1175PointDelta.Updated Forward1175V146Delta.Updated Forward1175T24Delta.Updated Forward1175NeighborDelta.Updated Forward1175ThreeDelta.Updated ForwardDyadic471Delta.Updated ForwardDyadicComplementDelta.Updated ForwardDyadicDelta.Updated Forward471Delta.Updated Forward1037Delta.Updated
  simp only [BurdaDirectLowDelta.Added,BurdaLow13Delta.Added,BurdaCheap13Delta.Added,BurdaHistorical13Delta.Added,BurdaRational13Delta.Added,BurdaAdjacentEvenDelta.Added,BurdaAdjacentDelta.Added,BurdaThreeDelta.Added,noR0,noR1,noR2,noR3,noR4,noF0,noF1,noF2,noF3,noF4,noF5,noF6,noF7,noF8,noF9,noF10,noF11,noF12,noF13,noF14,noAdj,noEven,noThree,noPoint,no471,noComplement,noDyadic,noOld471,noOld1037,or_false,false_and]
theorem noCompression (z : Point) : ¬CompressionDelta.Added (I z) := by
  rintro ⟨t,_,eq⟩
  exact CofLegacyJobs.noQ19 z _ eq
theorem noRepair (z : Point) : ¬RepairDelta.Added (I z) := by
  rintro (⟨t,_,eq⟩|⟨u,h,a,b,t,s,_,_,eq⟩)
  · exact CofLegacyJobs.noQ19 z _ eq
  · exact CofLegacyJobs.no167 z _ eq
theorem noR7 (z : Point) : ¬NexoR7Delta.Added (I z) := by
  rintro ⟨t,_,eq⟩
  exact CofLegacyJobs.noQ19 z _ eq
theorem noLastEven (z : Point) : ¬LastEvenDelta.Added (I z) := by
  rintro ⟨t,_,eq⟩
  exact CofLegacyJobs.noQ19 z _ eq
theorem screen2 (z : Point) : R370Scale2RouterActive.Updated (I z) ↔ K16Rest28Q19LastThreeOneUnion.Candidate (I z) := by
  rw [screen]
  unfold CompressionDelta.Updated RepairDelta.Updated NexoR7Delta.Updated LastEvenDelta.Updated
  simp only [noCompression,noRepair,noR7,noLastEven,or_false]


end CofLegacyBase



theorem noPrior (z : Point) : ¬R370Scale2RouterActive.Updated (I z) := by
  rw [CofLegacyBase.screen2]
  have ph := phase z
  exact K16Rest28Q19LastThreeOneUnion.retained (K2Admit1137.fresh _ ph) (by omega) (by omega)


end Mer272History

namespace Mer272Mask
open MER262 (earlyLate lateLate tail180 inverseImpossible)
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted TerrasClock
set_option maxHeartbeats 650000
set_option maxRecDepth 32768
set_option exponentiation.threshold 8192

structure Point where
  x : Nat
  u : Nat
  high : 2^400≤u
  E : 9*x+7=2^180*u
  tri : x%27=21

namespace Point
variable (z : Point)

theorem large : 2^580 ≤ z.x*9+7 := by
  rw [Nat.mul_comm z.x 9,z.E,show 580=180+400 by decide,Nat.pow_add]
  exact Nat.mul_le_mul_left _ z.high

theorem dy : 2^28 ∣ 9*z.x+7 := by
  rw [z.E]
  exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ (by decide : 28≤180)) _

theorem phase : z.x%2048=1137 := K2Admit1137.phase z.x z.dy

theorem live : LiveNow z.x := by
  have H := z.tri
  exact K2Admit1137.live _ z.dy (by omega) (by omega)

theorem xStep (s : Nat) (hs : s≤179) :
    orbit (X z.x) (s+1)=2^(179-s)*z.u := by
  have first := K2Fresh108.firstStep z.x (2^179*z.u) (by
    rw [←Nat.mul_assoc,←Nat.pow_succ']
    exact z.E)
  have f : 2^179*z.u=2^s*(2^(179-s)*z.u) := by
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le hs]
  rw [Nat.add_comm s 1,orbit_add,first,f,NexoMersenneTwoBlockBooks.evenRun]

theorem yStep (s : Nat) (hs : s≤180) :
    orbit (Y z.x) s+1=3^s*(2^(180-s)*(3*z.u)) := by
  apply R107Adaptive.oddRun
  calc
    Y z.x+1 = 3*(9*z.x+7) := by unfold Y; ring
    _ = 2^s*(2^(180-s)*(3*z.u)) := by
      rw [z.E,←Nat.mul_assoc (2^s),←Nat.pow_add,Nat.add_sub_of_le hs]
      ring

theorem xSmall (l : Nat) (hl : l≤360) : orbit (X z.x) l ≤ 9*z.x+7 := by
  by_cases early : l≤180
  · cases l with
    | zero => simp only [orbit,X]; omega
    | succ r =>
      rw [z.xStep r (by omega),z.E]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (by omega : 180≤l)
  have F : orbit (X z.x) 180=z.u := by
    simpa using z.xStep 179 (by decide)
  rw [hd,orbit_add,F,z.E]
  have A := tail180 z.u d (by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add,Nat.mul_one] at A
  have H := z.high
  omega

theorem noMeet (l k : Nat) (hl : l≤360) (hk : k≤360) :
    orbit (X z.x) l ≠ orbit (Y z.x) k := by
  by_cases early : k≤180
  · apply Nat.ne_of_lt
    refine Nat.lt_of_le_of_lt (z.xSmall l hl) (K2Fresh108.upperAux _ _ ?_)
    have F : Y z.x+1=2^k*(2^(180-k)*(3*z.u)) := by
      have E : Y z.x+1=3*(9*z.x+7) := by unfold Y; ring
      rw [E,z.E,←Nat.mul_assoc (2^k),←Nat.pow_add,Nat.add_sub_of_le early]
      ring
    rw [F,z.yStep k early]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : (2:Nat)≤3) k)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (by omega : 180≤k)
  have G : orbit (Y z.x) 180+1=3^181*z.u := by
    rw [z.yStep 180 (by decide)]
    change 3^180*(1*(3*z.u))=3^(180+1)*z.u
    rw [Nat.one_mul,←Nat.mul_assoc,←Nat.pow_succ]
  rw [hr,orbit_add]
  by_cases small : l≤180
  · intro hit
    cases l with
    | zero =>
      apply earlyLate z.u _ r 180 3 1 z.high G (by omega) (by decide) (by decide)
      rw [←hit,orbit,X,←z.E]
      ring
    | succ s =>
      apply earlyLate z.u _ r (179-s) 1 0 z.high G (by omega) (by decide) (by decide)
      rw [←hit,z.xStep s (by omega),Nat.one_mul,Nat.add_zero]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (by omega : 180≤l)
  have F : orbit (X z.x) 180=z.u := by simpa using z.xStep 179 (by decide)
  rw [hd,orbit_add,F]
  exact lateLate _ _ _ _ z.high G (by omega) (by omega)

theorem noCut : ¬R370OddTernaryInverseActive.Cut z.x := by
  rintro ⟨p,⟨g,_,hx,hy⟩,v,e⟩
  let k := (NexoOddTernaryInverseRouter.K p).at v
  have B := NexoOddTernaryNoCut.sourceEq p v g
  have M := Phase85Unweighted.meet_sound _ _ _ _ hx v
  have N := Phase85Unweighted.meet_sound _ _ _ _ hy v
  rw [xp_at,xp_at,←e] at M
  rw [yp_at,yp_at,←e] at N
  rw [←e] at B
  change 3^p.q*k+p.c=2^p.m*z.x at B
  change orbit (X z.x) 4 = orbit (3*k+2) (4+p.m) at M
  change orbit (27*k+20) (p.y+p.m) = orbit (Y z.x) p.y at N
  obtain ⟨_,_,_,_,_,hq,hq',_,hm',rate,_,hc',_,_,_,hy'⟩ := g
  have kh : 2^60≤k := by
    have H := z.large
    have L := Nat.mul_le_mul_right k (Nat.pow_le_pow_right (by decide : 0<(3:Nat)) hq')
    have A := Nat.mul_le_mul_right z.x (show 1≤(2:Nat)^p.m from Nat.pow_pos (by decide))
    rw [Nat.one_mul] at A
    omega
  apply inverseImpossible k p.q p.m p.c p.y (2^p.m*(9*z.x+7)) kh hq hq' hm' hc' rate hy'
  · calc
      _ = 9*(2^p.m*z.x)+7*2^p.m := by ring
      _ = _ := by rw [←B]; ring
  · rw [←M,z.xStep 3 (by decide),z.E,Nat.pow_add]
    change 2^4*2^p.m*(2^176*z.u)=2^p.m*(2^180*z.u)
    ring
  · rw [←Nat.mul_assoc (3^p.y) 3, N,z.yStep p.y (by omega),z.E]
    have b : 2^p.y*2^(180-p.y)=2^180 := by
      rw [←Nat.pow_add,Nat.add_sub_of_le (by omega : p.y≤180)]
    rw [Nat.pow_add,←b]
    ring

theorem noOdd : ¬R370OddTernaryInverseActive.Updated z.x :=
  fun hit => hit.elim (Mer272History.noPrior ⟨z.x,z.phase,z.tri⟩) z.noCut

-- Adaptación de los filtros de K2M52Net a un Point arbitrario de MER262.
theorem noMid : ¬R370MidHeightRouterActive.Cut z.x := by
  rintro ⟨p,g,v,h⟩
  have E : (4*z.x+3)%27=6 := by have H := z.tri; omega
  rw [h] at E
  obtain ⟨hr,hr2,hu,hu2,ho,ht,hmod,_,_,_,_,_,_,_⟩ := g
  let A := 3^(p.r+1)*p.u
  let B := 3^(p.r+1)*(p.u+216*p.a)
  have a3 : 3≤A := by
    have H : 3≤(3:Nat)^(p.r+1) := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by decide : 0<(3:Nat)) (by omega : 1≤p.r+1)
    have H2 := Nat.mul_le_mul_left (3^(p.r+1)) (show 1≤p.u by omega)
    simp only [Nat.mul_one] at H2
    exact Nat.le_trans H H2
  have hA4 : A%4=3 := by
    change (A-3)%8=4 at hmod
    omega
  have eB : B=A+4*(3^(p.r+1)*54*p.a) := by dsimp [A,B]; ring
  have b4 : B%4=3 := by rw [eB,Nat.add_mul_mod_self_left,hA4]

  have bge : 3≤B := by rw [eB]; omega
  have identity : 4*((B-3)/4)+3=B := by omega
  have div : 27 ∣ 3^(p.r+1) := Nat.pow_dvd_pow 3 (show 3≤p.r+1 by omega)
  have D : 27 ∣ B := dvd_mul_of_dvd_left div _
  have S : 27 ∣ 54*3^(p.r+1)*2^p.b*v :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right div _) _) _
  change (4*((B-3)/4+54*3^(p.r+1)*2^p.b*v)+3)%27=6 at E
  rw [Nat.mul_add,Nat.add_right_comm,identity,Nat.add_mod,Nat.mod_eq_zero_of_dvd D,
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right S 4)] at E
  exact (by decide : ¬((0+0)%27=6)) E
open NexoMersenneReserveComplete (seedMeet boundedBridge)
open NexoMersenneReserveClock (seed)
theorem noReserve : ¬R370ReserveShiftedSeedActive.Cut z.x := by
  rintro ⟨p,g,v,E⟩
  obtain ⟨hu,hV,hd,htx,hsx,hty,hsy,hx,hy⟩ := g
  let u := p.u+p.V*v
  have K := NexoReserveSlope.seedForm p v
  change (NexoReserveShiftedSeedRouter.K p).eval v=seed u at K
  have Xmeet := Pruned370.meet_sound _ _ _ _ hx v
  have Ymeet := Pruned370.meet_sound _ _ _ _ hy v
  rw [R370OrbitAdapter.orbit_eq,R370OrbitAdapter.orbit_eq,NexoReserveShiftedSeedRouter.x_eval,NexoReserveShiftedSeedRouter.x_eval,←E,K] at Xmeet
  rw [R370OrbitAdapter.orbit_eq,R370OrbitAdapter.orbit_eq,NexoReserveShiftedSeedRouter.y_eval,NexoReserveShiftedSeedRouter.y_eval,←E,K] at Ymeet
  change orbit (X z.x) p.tx=orbit (X (seed u)) p.sx at Xmeet
  change orbit (Y (seed u)) p.sy=orbit (Y z.x) p.ty at Ymeet
  obtain ⟨k,l,kh,lh,J⟩ := boundedBridge _ _ _ _ _ _ _ _ 22 (seedMeet u) Xmeet Ymeet.symm (le_total _ _)
  have mh : max 22 (max p.sx p.sy)≤133 := max_le (by decide) (max_le hsx hsy)
  exact z.noMeet k l (by omega) (by omega) J


theorem noBand : ¬R370O2Band85.Updated z.x := by
  have ph := z.phase
  intro h
  have r := (K2Band.trim z.x ⟨by omega,by omega,by omega⟩).mp h
  exact r.elim (fun p => p.elim z.noOdd z.noMid) z.noReserve
open K2Fresh108.CofRecentFresh (kPhase)
theorem no438 : ¬K2Live438.Added z.x := by
  rintro ⟨t,h⟩
  have H := z.phase
  rw [h] at H
  change K2Delayed.I (R370Live322Sync438.V t)%2048=1137 at H
  rw [kPhase] at H
  contradiction

theorem noComposite : ¬K2Composite.Added z.x := by
  rintro ⟨_,_,v,r,h,_⟩
  have H := z.phase
  rw [h,kPhase] at H
  contradiction

theorem no142 : ¬R370Direct142.Cut z.x := by
  rintro ⟨r,h⟩
  have H := z.phase
  rw [h] at H
  unfold R370Direct142.origin R370Direct142.cylinder Prog.at at H
  rw [Nat.add_mod,Nat.mul_mod] at H
  norm_num at H


theorem no149 : ¬R370Cut149.Cut z.x := by
  rintro ⟨v,h,g⟩
  have E := g.1.1
  rw [←h] at E
  exact z.noMeet 149 149 (by decide) (by decide) E
theorem off438 : ¬K2Live438.Updated z.x := by
  rintro ((((((old|d)|c)|g)|asyn)|comp)|late)
  · exact z.noBand old
  · exact z.no142 d
  · exact z.no149 c
  · exact z.noMeet 160 160 (by decide) (by decide) g.2.2
  · obtain ⟨_,_,l,k,hl,hk,eq⟩ := asyn
    exact z.noMeet l k hl hk eq
  · exact z.noComposite comp
  · exact z.no438 late

theorem off140 : ¬K2Delta140.Updated z.x := by
  have t := z.tri
  rintro ((((old|gold)|⟨a,root⟩)|⟨b,h⟩)|⟨a,m,c,n,e,_⟩)
  · exact z.off438 old
  · exact K2Fresh108.notGolden z.x z.phase gold
  · have eq := (K2Reserve92.root_iff _ _).mp root
    rw [eq,NexoMersenneAdmissionScreenV2.mod27] at t
    contradiction
  · rw [K2Union120.agree] at h
    have h' := K2Fresh108.ternary z.x b h
    rw [←Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 531441),h'] at t
    exact (by decide : ¬(396415%27=21)) t
  · have base : (2:Nat)^5335*K2Period.r%27=16 := by decide +kernel
    have step : (2:Nat)^5335*K2Period.M%27=0 := by decide +kernel
    have H : (9*z.x+7)%27=16 := by
      rw [e,NexoOrigin133.u,Nat.mul_add,←Nat.mul_assoc ((2:Nat)^5335) K2Period.M a,
          Nat.add_mod,base,Nat.mul_mod _ a,step]
      simp
    rw [Nat.add_mod,Nat.mul_mod,t] at H
    exact (by decide : ¬(((9%27*21)%27+7%27)%27=16)) H

theorem off : ¬GGComp2957.Updated z.x := by
  have d : 8 ∣ 9*z.x+7 := dvd_trans (by decide : 8 ∣ (2:Nat)^28) z.dy
  rintro ((((old|eq)|⟨m,_,t,_,e⟩)|⟨m,_,t,_,e⟩)|⟨m,_,t,_,e⟩)
  · exact z.off140 old
  · have A := z.large
    rw [eq] at A
    exact (by decide +kernel : ¬(2^580 ≤ K2M52Net.i*9+7)) A
  · rw [e] at d
    have A := K2GoldenHeight.residue m t
    rw [Nat.mod_eq_zero_of_dvd d] at A
    contradiction
  · rw [e] at d
    exact GGComp85.offLater m t d
  · rw [e] at d
    exact GGComp2957.offLater m t d
end Point


theorem residual (x : Nat) (big : 2^580≤x) (dy : 2^180 ∣ 9*x+7) (tr : x%27=21) :
    LiveNow x ∧ ¬GGComp2957.Updated x := by
  obtain ⟨u,E⟩ := dy
  have high : 2^400 ≤ u := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<(2:Nat)^180)
    rw [←Nat.pow_add,←E]
    have h : x≤9*x+7 := by
      exact (Nat.le_mul_of_pos_left x (by decide : 0<9)).trans (Nat.le_add_right _ _)
    exact big.trans h
  let z : Point := ⟨x,u,high,E,tr⟩
  exact ⟨z.live,z.off⟩


end Mer272Mask
