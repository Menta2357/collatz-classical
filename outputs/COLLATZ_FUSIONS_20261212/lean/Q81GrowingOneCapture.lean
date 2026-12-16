import Q81RechargeHighOne

namespace CollatzCharacterBridge.Q81GrowingOneCapture

open StagedCylinder (Segment compose)
open FixedSourceRun (Ones)
open A2SecondSwitchWordCompiler (ValWord total cost total_snoc cost_snoc compile_word)
open Q81RechargeHighOne (source)

set_option maxHeartbeats 850000
set_option maxRecDepth 15000

def mainCost (h : Nat) : Nat := 3^(h+6)+4144*2^h
def auxCost (h : Nat) : Nat := 3^(h+5)+518*2^h

private def sourceWord (h b : Nat) : List Nat :=
  ((((List.replicate h 1 ++ [3]) ++ [1]) ++ [2]) ++ [1]) ++ [b+2]

private theorem onesBook (h : Nat) :
    total (List.replicate h 1)=h ∧ cost (List.replicate h 1)+2^h=3^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    simp only [List.replicate_succ,List.length_replicate,total,cost,ih.1,Nat.pow_succ]
    omega

private theorem sourceWordBook (h b : Nat) :
    (sourceWord h b).length=h+5 ∧ total (sourceWord h b)=h+9+b ∧
    cost (sourceWord h b)=auxCost h := by
  obtain ⟨clock,ledger⟩ := onesBook h
  simp only [sourceWord,List.length_append,List.length_replicate,List.length_singleton,
    total_snoc,cost_snoc,clock,auxCost,Nat.pow_succ]
  simp only [true_and,Nat.mul_assoc,Nat.reduceMul]
  constructor <;> omega

private theorem mainCost_eq (h : Nat) :
    81*(3^h+8*(3^h-2^h))+2^(3+h)*599=mainCost h := by
  have axes : (2:Nat)^h≤3^h := Nat.pow_le_pow_left (by decide) h
  simp only [mainCost,Nat.pow_add,Nat.reducePow]
  omega

private theorem scaledBook {V w Q h b : Nat} (entry : V=8*w+5)
    (book : 2^(h+12+b)*Q=3^(h+5)*V+mainCost h) :
    2^(h+9+b)*Q=3^(h+5)*w+auxCost h := by
  have split : 2^(h+12+b)=8*2^(h+9+b) := by
    rw [show h+12+b=3+(h+9+b) by omega,Nat.pow_add]
  have coeff : 3^(h+6)=3*3^(h+5) := by
    rw [show h+6=1+(h+5) by omega,Nat.pow_add,Nat.pow_one]
  rw [entry,split,Nat.mul_assoc,mainCost,coeff,Nat.mul_add] at book
  have scale : 3^(h+5)*(8*w)=8*(3^(h+5)*w) := by ac_rfl
  rw [scale] at book
  apply Nat.mul_left_cancel (by decide : 0<8)
  dsimp only [auxCost]
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.reduceMul]
  omega

/-- An intervening one after the weak two changes the source word but
retains the eighth-priced entry. The final valuation is the actual next
return after the six. The local, absolute, and source books are separate. -/
theorem paid_after_two_one_six {N V B P H R Q j S C h b : Nat}
    (origin : Segment N V j S C)
    (first : Segment V B 1 3 1)
    (payable : V<8*N+5)
    (run : Ones B h)
    (dose : Segment (orbit B h) P 1 2 1)
    (one : Segment P H 1 1 1)
    (six : Segment H R 1 6 1)
    (last : Segment R Q 1 b 1) :
    0<source V ∧ source V%2=1 ∧ source V<N ∧
    Segment V Q (h+5) (h+12+b) (mainCost h) ∧
    Segment N Q (j+(h+5)) (S+(h+12+b)) (3^(h+5)*C+2^S*mainCost h) ∧
    Segment (source V) Q (h+5) (h+9+b) (auxCost h) ∧
    A2CertifiedLanding.PaidMeeting N := by
  let w := source V
  have priceBook : 8*B=3*V+1 := first.book
  have bp : 0<B := by rw [←A2Header.physical_endpoint first.physical]; exact step_pos _
  have bo : B%2=1 := by rw [←A2Header.physical_endpoint first.physical]; exact step_odd _
  have phase : V%16=13 := by omega
  have wEq : V=8*w+5 := by dsimp only [w,source]; omega
  have wP : 0<w := by omega
  have wO : w%2=1 := by omega
  have wN : w<N := by omega
  have qp : 0<Q := by rw [←A2Header.physical_endpoint last.physical]; exact step_pos _
  have qo : Q%2=1 := by rw [←A2Header.physical_endpoint last.physical]; exact step_odd _
  have rupture : Segment (orbit B h) Q 4 (9+b) 599 := compose (compose (compose dose one) six) last
  have before := A2HalfAdaptive.ones_segment B h bp bo run
  have original : Segment V Q (h+5) (h+12+b) (mainCost h) := by
    have raw := compose (compose first before) rupture
    rw [show 1+h+4=h+5 by omega,show 3+h+(9+b)=h+12+b by omega] at raw
    simpa only [Nat.reducePow,Nat.mul_one,mainCost_eq] using raw
  have normal := scaledBook wEq original.book
  obtain ⟨len,clock,ledger⟩ := sourceWordBook h b
  have valid : ValWord (sourceWord h b) := by
    intro v hv
    simp only [sourceWord,List.mem_append,List.mem_replicate,List.mem_singleton] at hv
    omega
  have aux : Segment w Q (h+5) (h+9+b) (auxCost h) := by
    simpa only [len,clock,ledger] using
      compile_word (sourceWord h b) wP wO qp qo valid (by rw [len,clock,ledger]; exact normal)
  have full := compose origin original
  exact ⟨wP,wO,wN,original,full,aux,⟨source V,Q,_,_,_,_,_,_,wP,wO,wN,qp,qo,full,aux⟩⟩

def twiceMainCost (h : Nat) : Nat := 3^(h+8)+37040*2^h
def twiceAuxCost (h : Nat) : Nat := 3^(h+7)+4630*2^h

private def twiceWord (h b : Nat) : List Nat :=
  ((((((List.replicate h 1 ++ [3]) ++ [1]) ++ [1]) ++ [1]) ++ [1]) ++ [3]) ++ [b+2]

private theorem twiceWordBook (h b : Nat) :
    (twiceWord h b).length=h+7 ∧ total (twiceWord h b)=h+12+b ∧
    cost (twiceWord h b)=twiceAuxCost h := by
  obtain ⟨clock,ledger⟩ := onesBook h
  simp only [twiceWord,List.length_append,List.length_replicate,List.length_singleton,
    total_snoc,cost_snoc,clock,twiceAuxCost,Nat.pow_succ]
  simp only [true_and,Nat.mul_assoc,Nat.reduceMul]
  constructor <;> omega

private theorem twiceMainCost_eq (h : Nat) :
    729*(3^h+8*(3^h-2^h))+2^(3+h)*5359=twiceMainCost h := by
  have axes : (2:Nat)^h≤3^h := Nat.pow_le_pow_left (by decide) h
  simp only [twiceMainCost,Nat.pow_add,Nat.reducePow]
  omega

private theorem twiceScaledBook {V w Q h b : Nat} (entry : V=8*w+5)
    (book : 2^(h+15+b)*Q=3^(h+7)*V+twiceMainCost h) :
    2^(h+12+b)*Q=3^(h+7)*w+twiceAuxCost h := by
  have split : 2^(h+15+b)=8*2^(h+12+b) := by
    rw [show h+15+b=3+(h+12+b) by omega,Nat.pow_add]
  have coeff : 3^(h+8)=3*3^(h+7) := by
    rw [show h+8=1+(h+7) by omega,Nat.pow_add,Nat.pow_one]
  rw [entry,split,Nat.mul_assoc,twiceMainCost,coeff,Nat.mul_add] at book
  have scale : 3^(h+7)*(8*w)=8*(3^(h+7)*w) := by ac_rfl
  rw [scale] at book
  apply Nat.mul_left_cancel (by decide : 0<8)
  dsimp only [twiceAuxCost]
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.reduceMul]
  omega

/-- Two physical (2,1) pairs may precede the six. The source then
uses (3,1,1,1,1,3,b+2) after its own shared run of ones. -/
theorem paid_after_two_pairs_six {N V B H R Q j S C h b : Nat}
    (origin : Segment N V j S C)
    (first : Segment V B 1 3 1)
    (payable : V<8*N+5)
    (run : Ones B h)
    (bank : Segment (orbit B h) H 4 6 119)
    (six : Segment H R 1 6 1)
    (last : Segment R Q 1 b 1) :
    0<source V ∧ source V%2=1 ∧ source V<N ∧
    Segment V Q (h+7) (h+15+b) (twiceMainCost h) ∧
    Segment N Q (j+(h+7)) (S+(h+15+b)) (3^(h+7)*C+2^S*twiceMainCost h) ∧
    Segment (source V) Q (h+7) (h+12+b) (twiceAuxCost h) ∧
    A2CertifiedLanding.PaidMeeting N := by
  let w := source V
  have priceBook : 8*B=3*V+1 := first.book
  have bp : 0<B := by rw [←A2Header.physical_endpoint first.physical]; exact step_pos _
  have bo : B%2=1 := by rw [←A2Header.physical_endpoint first.physical]; exact step_odd _
  have phase : V%16=13 := by omega
  have wEq : V=8*w+5 := by dsimp only [w,source]; omega
  have wP : 0<w := by omega
  have wO : w%2=1 := by omega
  have wN : w<N := by omega
  have qp : 0<Q := by rw [←A2Header.physical_endpoint last.physical]; exact step_pos _
  have qo : Q%2=1 := by rw [←A2Header.physical_endpoint last.physical]; exact step_odd _
  have rupture : Segment (orbit B h) Q 6 (12+b) 5359 := compose (compose bank six) last
  have before := A2HalfAdaptive.ones_segment B h bp bo run
  have original : Segment V Q (h+7) (h+15+b) (twiceMainCost h) := by
    have raw := compose (compose first before) rupture
    rw [show 1+h+6=h+7 by omega,show 3+h+(12+b)=h+15+b by omega] at raw
    simpa only [Nat.reducePow,Nat.mul_one,twiceMainCost_eq] using raw
  have normal := twiceScaledBook wEq original.book
  obtain ⟨len,clock,ledger⟩ := twiceWordBook h b
  have valid : ValWord (twiceWord h b) := by
    intro v hv
    simp only [twiceWord,List.mem_append,List.mem_replicate,List.mem_singleton] at hv
    omega
  have aux : Segment w Q (h+7) (h+12+b) (twiceAuxCost h) := by
    simpa only [len,clock,ledger] using
      compile_word (twiceWord h b) wP wO qp qo valid (by rw [len,clock,ledger]; exact normal)
  have full := compose origin original
  exact ⟨wP,wO,wN,original,full,aux,⟨source V,Q,_,_,_,_,_,_,wP,wO,wN,qp,qo,full,aux⟩⟩

namespace Witness

open StagedCylinder (Segment compose)
open Front4bRowC7 (seed)
open Front4bQ81C7Next (X B67 pivotHistory xAffine)
open P5CompensationMeetings (Affine Word checkWord word_segment affine_edge endpoint)

set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

def parameter (n : Nat) : Nat := 63556694+67108864*n
private def nLine : Affine := ⟨20625326628848169615551330192241777429631,21778071482940061661655974875633165533184⟩
private def p0 : Affine := ⟨23569228168361799299157349236911361887215,24886507015621151339530213555028908572672⟩
private def p1 : Affine := ⟨35353842252542698948736023855367042830823,37329760523431727009295320332543362859008⟩
private def p2 : Affine := ⟨53030763378814048423104035783050564246235,55994640785147590513942980498815044288512⟩
private def p3 : Affine := ⟨79546145068221072634656053674575846369353,83991961177721385770914470748222566432768⟩
private def p4 : Affine := ⟨59659608801165804475992040255931884777015,62993970883291039328185853061166924824576⟩
private def p5 : Affine := ⟨89489413201748706713988060383897827165523,94490956324936558992278779591750387236864⟩
private def p6 : Affine := ⟨134234119802623060070982090575846740748285,141736434487404838488418169387625580855296⟩
private def p7 : Affine := ⟨50337794925983647526618283965942527780607,53151162932776814433156813520359592820736⟩
private def p8 : Affine := ⟨75506692388975471289927425948913791670911,79726744399165221649735220280539389231104⟩
private def p9 : Affine := ⟨113260038583463206934891138923370687506367,119590116598747832474602830420809083846656⟩
private def p10 : Affine := ⟨169890057875194810402336708385056031259551,179385174898121748711904245631213625769984⟩
private def p11 : Affine := ⟨254835086812792215603505062577584046889327,269077762347182623067856368446820438654976⟩
private def p12 : Affine := ⟨382252630219188323405257593866376070333991,403616643520773934601784552670230657982464⟩
private def p13 : Affine := ⟨573378945328782485107886390799564105500987,605424965281160901902676829005345986973696⟩
private def p14 : Affine := ⟨860068417993173727661829586199346158251481,908137447921741352854015243508018980460544⟩
private def p15 : Affine := ⟨645051313494880295746372189649509618688611,681103085941306014640511432631014235345408⟩
private def p16 : Affine := ⟨967576970242320443619558284474264428032917,1021654628911959021960767148946521353018112⟩
private def p17 : Affine := ⟨45355170480108770794666794584731145064043,47890060730248079154410960106868188422724⟩
private def p18 : Affine := ⟨68032755720163156192000191877096717596065,71835091095372118731616440160302282634086⟩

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
pure high cut U and an actual cut above 40N, then pays above 3N. -/
theorem firstOverflowTwoOneSixPaid (n : Nat) :
    let N := seed (parameter n)
    let x := X (parameter n)
    ∃ V U H Q,
      (∀ i<6, orbit x i<6*N) ∧ Q81PureHighThree.Band N V ∧ V<8*N+5 ∧
      Q81PureHighThree.Hop N V U ∧ 40*N<H ∧ 3*N<Q ∧ Q<4*N ∧
      Segment x V 6 7 745 ∧ Segment x H 14 17 7276297 ∧
      Segment V Q 12 20 2124755 ∧
      Segment N Q 85 133 (3^18*B67+2^106*667892185) ∧
      Segment (Q81RechargeHighOne.source V) Q 12 17 597745 ∧
      A2CertifiedLanding.PaidMeeting N := by
  let N := seed (parameter n)
  let V := p6.at n
  let B := p7.at n
  let U := p10.at n
  let H := p14.at n
  let P := p15.at n
  let J := p16.at n
  let R := p17.at n
  let Q := p18.at n
  have toV : Segment (X (parameter n)) V 6 7 745 := by
    rw [xEq]
    exact word_segment n p0 first (by decide)
  have toB : Segment V B 1 3 1 := affine_edge (x:=p6) (y:=p7) (a:=3) (by decide) n
  have toU : Segment B U 3 3 19 := word_segment n p7 pureOnes (by decide)
  have toH : Segment B H 7 7 2059 := word_segment n p7 allOnes (by decide)
  have dose : Segment H P 1 2 1 := affine_edge (x:=p14) (y:=p15) (a:=2) (by decide) n
  have one : Segment P J 1 1 1 := affine_edge (x:=p15) (y:=p16) (a:=1) (by decide) n
  have six : Segment J R 1 6 1 := affine_edge (x:=p16) (y:=p17) (a:=6) (by decide) n
  have last : Segment R Q 1 1 1 := affine_edge (x:=p17) (y:=p18) (a:=1) (by decide) n
  have heights : 6*N≤V ∧ V<8*N ∧ 6*N≤U ∧ U<9*N ∧ 40*N<H ∧ 3*N<Q ∧ Q<4*N := by
    dsimp only [N,V,U,H,Q]
    rw [seedEq]
    simp only [nLine,p6,p10,p14,p18,Affine.at,Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul]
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
    paid_after_two_one_six fullV toB (by omega) run realDose one six last
  have realH : Segment (X (parameter n)) H 14 17 7276297 := compose (compose toV toB) toH
  have realQ : Segment N Q 85 133 (3^18*B67+2^106*667892185) :=
    compose origin (compose toV localBook)
  exact ⟨V,U,H,Q,before n,bandV,by omega,hop,hHigh,qLow,qHigh,toV,realH,
    localBook,realQ,src,paid⟩

end Witness

end CollatzCharacterBridge.Q81GrowingOneCapture
