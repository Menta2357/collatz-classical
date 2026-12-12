import Q81RechargeHighOne

namespace CollatzCharacterBridge.Q81RechargeTwoSixWitness

open StagedCylinder (Segment compose)
open Front4bRowC7 (seed)
open Front4bQ81C7Next (X B67 pivotHistory xAffine)
open P5CompensationMeetings (Affine Word checkWord word_segment affine_edge endpoint)

set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

def parameter (n : Nat) : Nat := 17681494+33554432*n
private def nLine : Affine := ⟨5737973076057111839028691117101918178431,10889035741470030830827987437816582766592⟩
private def p0 : Affine := ⟨6556967513152027875650367314528318917615,12443253507810575669765106777514454286336⟩
private def p1 : Affine := ⟨9835451269728041813475550971792478376423,18664880261715863504647660166271681429504⟩
private def p2 : Affine := ⟨14753176904592062720213326457688717564635,27997320392573795256971490249407522144256⟩
private def p3 : Affine := ⟨22129765356888094080319989686533076346953,41995980588860692885457235374111283216384⟩
private def p4 : Affine := ⟨16597324017666070560239992264899807260215,31496985441645519664092926530583462412288⟩
private def p5 : Affine := ⟨24895986026499105840359988397349710890323,47245478162468279496139389795875193618432⟩
private def p6 : Affine := ⟨37343979039748658760539982596024566335485,70868217243702419244209084693812790427648⟩
private def p7 : Affine := ⟨14003992139905747035202493473509212375807,26575581466388407216578406760179796410368⟩
private def p8 : Affine := ⟨21005988209858620552803740210263818563711,39863372199582610824867610140269694615552⟩
private def p9 : Affine := ⟨31508982314787930829205610315395727845567,59795058299373916237301415210404541923328⟩
private def p10 : Affine := ⟨47263473472181896243808415473093591768351,89692587449060874355952122815606812884992⟩
private def p11 : Affine := ⟨70895210208272844365712623209640387652527,134538881173591311533928184223410219327488⟩
private def p12 : Affine := ⟨106342815312409266548568934814460581478791,201808321760386967300892276335115328991232⟩
private def p13 : Affine := ⟨159514222968613899822853402221690872218187,302712482640580450951338414502672993486848⟩
private def p14 : Affine := ⟨239271334452920849734280103332536308327281,454068723960870676427007621754009490230272⟩
private def p15 : Affine := ⟨179453500839690637300710077499402231245461,340551542970653007320255716315507117672704⟩
private def p16 : Affine := ⟨8411882851860498623470784882784479589631,15963353576749359718136986702289396140908⟩
private def p17 : Affine := ⟨12617824277790747935206177324176719384447,23945030365124039577205480053434094211362⟩

private def first : Word := [(1,p1),(1,p2),(1,p3),(2,p4),(1,p5),(1,p6)]
private def pureOnes : Word := [(1,p8),(1,p9),(1,p10)]
private def allOnes : Word := [(1,p8),(1,p9),(1,p10),(1,p11),(1,p12),(1,p13),(1,p14)]

private theorem seedEq (n : Nat) : seed (parameter n)=nLine.at n := by
  change Front4bRowEven.originalSeed (Front4bRowC7.parameter (parameter n))=_
  rw [Front4bRowEven.originalSeedFormula]
  simp only [Front4bRowC7.parameter,parameter,nLine,Affine.at,Nat.mul_add,
    ←Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd] <;> omega

private theorem xEq (n : Nat) : X (parameter n)=p0.at n := by
  rw [xAffine]
  simp only [parameter,p0,Affine.at,Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd]
    <;> omega

private theorem priorBelow (n : Nat) {f : Affine}
    (base : f.offset<6*nLine.offset) (grow : f.slope≤6*nLine.slope) :
    f.at n<6*nLine.at n := by
  change f.offset+f.slope*n<6*(nLine.offset+nLine.slope*n)
  rw [Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right _ grow)

private theorem before (n : Nat) (i : Nat) (live : i<6) :
    orbit (X (parameter n)) i<6*seed (parameter n) := by
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  have valid : checkWord p0 (first.take i)=true := by
    rcases cases with eq|eq|eq|eq|eq|eq <;> subst i <;> decide
  have atI := A2Header.physical_endpoint (word_segment n p0 (first.take i) valid).physical
  have len : (first.take i).length=i := by
    rcases cases with eq|eq|eq|eq|eq|eq <;> subst i <;> decide
  rw [len,←xEq n] at atI
  rw [atI,seedEq]
  rcases cases with eq|eq|eq|eq|eq|eq <;> subst i <;>
    exact priorBelow n (by decide) (by decide)

/-- Every seed in the realized class first leaves 6N at V, visits a
pure high cut U and an actual cut above 40N, then pays above 2N. -/
theorem firstOverflowTwoSixPaid (n : Nat) :
    let N := seed (parameter n)
    let x := X (parameter n)
    ∃ V U H Q,
      (∀ i<6, orbit x i<6*N) ∧ Q81PureHighThree.Band N V ∧ V<8*N+5 ∧
      Q81PureHighThree.Hop N V U ∧ 40*N<H ∧ 2*N<Q ∧ Q<3*N ∧
      Segment x V 6 7 745 ∧ Segment x H 14 17 7276297 ∧
      Segment V Q 11 19 787441 ∧
      Segment N Q 84 132 (3^17*B67+2^106*232766963) ∧
      Segment (Q81RechargeHighOne.source V) Q 11 16 209147 ∧
      A2CertifiedLanding.PaidMeeting N := by
  let N := seed (parameter n)
  let V := p6.at n
  let B := p7.at n
  let U := p10.at n
  let H := p14.at n
  let P := p15.at n
  let R := p16.at n
  let Q := p17.at n
  have toV : Segment (X (parameter n)) V 6 7 745 := by
    rw [xEq]
    exact word_segment n p0 first (by decide)
  have toB : Segment V B 1 3 1 := affine_edge (x:=p6) (y:=p7) (a:=3) (by decide) n
  have toU : Segment B U 3 3 19 := word_segment n p7 pureOnes (by decide)
  have toH : Segment B H 7 7 2059 := word_segment n p7 allOnes (by decide)
  have dose : Segment H P 1 2 1 := affine_edge (x:=p14) (y:=p15) (a:=2) (by decide) n
  have six : Segment P R 1 6 1 := affine_edge (x:=p15) (y:=p16) (a:=6) (by decide) n
  have last : Segment R Q 1 1 1 := affine_edge (x:=p16) (y:=p17) (a:=1) (by decide) n
  have heights : 6*N≤V ∧ V<8*N ∧ 6*N≤U ∧ U<9*N ∧ 40*N<H ∧ 2*N<Q ∧ Q<3*N := by
    dsimp only [N,V,U,H,Q]
    rw [seedEq]
    simp only [nLine,p6,p10,p14,p17,Affine.at,Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul]
    omega
  obtain ⟨vLow,vHigh,uLow,uHigh,hHigh,qLow,qHigh⟩ := heights
  have bandV : Q81PureHighThree.Band N V := ⟨vLow,by omega⟩
  have bandU : Q81PureHighThree.Band N U := ⟨uLow,uHigh⟩
  have hop : Q81PureHighThree.Hop N V U := ⟨bandV,bandU,B,toB,Or.inr toU⟩
  let c := (p7.offset+1)/256+(p7.slope/256)*n
  have cp : 0<c := by dsimp only [c,p7]; simp only [Nat.reduceAdd,Nat.reduceDiv]; omega
  have coord : 2^(7+1)*c-1=B := by
    dsimp only [c,B,p7,Affine.at]
    simp only [Nat.reducePow,Nat.reduceAdd,Nat.reduceDiv,Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul]
    omega
  have run := (FixedSourceRun.ones_prefix 7 c cp).2
  rw [coord] at run
  have hEq : orbit B 7=H := A2Header.physical_endpoint toH.physical
  have realDose : Segment (orbit B 7) P 1 2 1 := by rwa [hEq]
  have origin := (pivotHistory (parameter n)).2.2.2.2
  have fullV : Segment N V 73 113 (3^6*B67+2^106*745) := compose origin toV
  obtain ⟨_,_,_,localBook,fullQ,src,paid⟩ :=
    Q81RechargeHighOne.paid_after_two_six fullV toB (by omega) run realDose six last
  have realH : Segment (X (parameter n)) H 14 17 7276297 := compose (compose toV toB) toH
  have realQ : Segment N Q 84 132 (3^17*B67+2^106*232766963) :=
    compose origin (compose toV localBook)
  exact ⟨V,U,H,Q,before n,bandV,by omega,hop,hHigh,qLow,qHigh,toV,realH,
    localBook,realQ,src,paid⟩

end CollatzCharacterBridge.Q81RechargeTwoSixWitness
