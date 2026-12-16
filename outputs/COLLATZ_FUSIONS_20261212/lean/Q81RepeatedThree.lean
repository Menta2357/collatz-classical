import Q81ProtectedActivation

namespace CollatzCharacterBridge.Q81RepeatedThree

open StagedCylinder (Segment compose)
open Front4bRowC7 (seed)
open Front4bQ81C7Next (B67 X pivotHistory)
open P5CompensationMeetings (Affine Word checkWord word_segment endpoint affine_edge)

set_option maxHeartbeats 850000
set_option maxRecDepth 16000

abbrev parameter (n : Nat) : Nat := 3+4*(708053+2^20*n)

private def base : Affine := ⟨919106532106662671968834867035352059007,1361129467683753853853498429727072845824⟩
private def start : Affine := ⟨1050292776258614890118264282532335250523,1555406688476321958720638347189306785792⟩
private def first : Word :=
  [(1,⟨1575439164387922335177396423798502875785,2333110032714482938080957520783960178688⟩),
   (2,⟨1181579373290941751383047317848877156839,1749832524535862203560718140587970134016⟩),
   (1,⟨1772369059936412627074570976773315735259,2624748786803793305341077210881955201024⟩),
   (1,⟨2658553589904618940611856465159973602889,3937123180205689958011615816322932801536⟩),
   (2,⟨1993915192428464205458892348869980202167,2952842385154267468508711862242199601152⟩),
   (1,⟨2990872788642696308188338523304970303251,4429263577731401202763067793363299401728⟩),
   (1,⟨4486309182964044462282507784957455454877,6643895366597101804144601690044949102592⟩)]
private def second : Word :=
  [(1,⟨2523548915417275010033910629038568693369,3737191143710869764831338450650283870208⟩),
   (2,⟨1892661686562956257525432971778926520027,2802893357783152323623503837987712902656⟩),
   (1,⟨2838992529844434386288149457668389780041,4204340036674728485435255756981569353984⟩),
   (2,⟨2129244397383325789716112093251292335031,3153255027506046364076441817736177015488⟩),
   (1,⟨3193866596074988684574168139876938502547,4729882541259069546114662726604265523232⟩),
   (1,⟨4790799894112483026861252209815407753821,7094823811888604319171994089906398284848⟩)]
private def zOne : Affine := ⟨4486309182964044462282507784957455454877,6643895366597101804144601690044949102592⟩
private def qOne : Affine := ⟨1682365943611516673355940419359045795579,2491460762473913176554225633766855913472⟩
private def zTwo : Affine := ⟨4790799894112483026861252209815407753821,7094823811888604319171994089906398284848⟩
private def qTwo : Affine := ⟨1796549960292181135072969578680777907683,2660558929458226619689497783714899356818⟩

def highOne (n : Nat) : Nat := zOne.at n
def landOne (n : Nat) : Nat := qOne.at n
def highTwo (n : Nat) : Nat := zTwo.at n
def landTwo (n : Nat) : Nat := qTwo.at n

private theorem startEq (n : Nat) : X (parameter n)=start.at n := by
  rw [Front4bQ81C7Next.xAffine]
  simp only [parameter,start,Affine.at,Nat.mul_add,←Nat.mul_assoc,
    Nat.reducePow,Nat.reduceMul,Nat.reduceAdd] <;> omega

private theorem seedEq (n : Nat) : seed (parameter n)=base.at n := by
  change Front4bRowEven.originalSeed (Front4bRowC7.parameter (parameter n))=_
  rw [Front4bRowEven.originalSeedFormula]
  simp only [Front4bRowC7.parameter,parameter,base,Affine.at,Nat.mul_add,←Nat.mul_assoc,
    Nat.reducePow,Nat.reduceMul,Nat.reduceAdd] <;> omega

/-- Two consecutive excursions end with genuine valuation-three
edges, including all their intervening physical valuations. -/
theorem physical (n : Nat) :
    Segment (X (parameter n)) (highOne n) 7 9 3223 ∧
    Segment (highOne n) (landOne n) 1 3 1 ∧
    Segment (landOne n) (highTwo n) 6 8 1085 ∧
    Segment (highTwo n) (landTwo n) 1 3 1 := by
  rw [startEq]
  exact ⟨word_segment n start first (by decide),
    affine_edge (x:=zOne) (y:=qOne) (a:=3) (by decide) n,
    word_segment n qOne second (by decide),
    affine_edge (x:=zTwo) (y:=qTwo) (a:=3) (by decide) n⟩

private def InBand (y : Affine) : Prop :=
  start.offset≤y.offset ∧ start.slope≤y.slope ∧
  y.offset<4*base.offset ∧ y.slope≤4*base.slope

private instance (y : Affine) : Decidable (InBand y) := by
  unfold InBand
  infer_instance

private def checkBand (initial : Affine) : Word→Bool
  | [] => true
  | (_,next)::more => decide (InBand initial) && checkBand next more

private theorem bandAt {y : Affine} (guard : InBand y) (n : Nat) :
    start.at n≤y.at n ∧ y.at n<4*base.at n := by
  rcases guard with ⟨elo,slo,ehi,shi⟩
  refine ⟨Nat.add_le_add elo (Nat.mul_le_mul_right _ slo),?_⟩
  simp only [Affine.at,Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le ehi (Nat.mul_le_mul_right _ shi)

private theorem beforeUpper {initial : Affine} {word : Word} (p : Nat)
    (phys : checkWord initial word=true) (band : checkBand initial word=true)
    (i : Nat) (live : i<word.length) :
    start.at p≤orbit (initial.at p) i ∧ orbit (initial.at p) i<4*base.at p := by
  induction word generalizing initial i with
  | nil => simp at live
  | cons edge more ih =>
    rcases edge with ⟨a,next⟩
    change (decide (P5CompensationMeetings.EdgeCoefficients initial next a) &&
      checkWord next more)=true at phys
    change (decide (InBand initial) && checkBand next more)=true at band
    have pb := Bool.and_eq_true_iff.mp phys
    have bb := Bool.and_eq_true_iff.mp band
    cases i with
    | zero => exact bandAt (of_decide_eq_true bb.1) p
    | succ i =>
      have cut := affine_edge (of_decide_eq_true pb.1) p
      have endEdge := A2Header.physical_endpoint cut.physical
      have within : i<more.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using live
      rw [show i+1=1+i by omega,orbit_add,endEdge]
      exact ih pb.2 bb.2 i within

/-- Both upper exits are the first in their excursion. Their outgoing
valuation-three returns are certified by physical. -/
theorem firstHighOrder (n : Nat) :
    (∀ i<7, X (parameter n)≤orbit (X (parameter n)) i ∧
      orbit (X (parameter n)) i<4*seed (parameter n)) ∧
    4*seed (parameter n)≤highOne n ∧ highOne n<6*seed (parameter n) ∧
    (∀ i<6, X (parameter n)≤orbit (landOne n) i ∧
      orbit (landOne n) i<4*seed (parameter n)) ∧
    4*seed (parameter n)≤highTwo n ∧ highTwo n<6*seed (parameter n) := by
  rw [startEq,seedEq]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i live
    exact beforeUpper (word:=first) n (by decide) (by decide) i live
  · simp only [highOne,zOne,base,Affine.at,Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul]
    omega
  · simp only [highOne,zOne,base,Affine.at,Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul]
    omega
  · intro i live
    exact beforeUpper (word:=second) n (by decide) (by decide) i live
  · simp only [highTwo,zTwo,base,Affine.at,Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul]
    omega
  · simp only [highTwo,zTwo,base,Affine.at,Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul]
    omega

private theorem phaseAt {f : Affine} {modulus residue : Nat} (n : Nat)
    (initial : f.offset%modulus=residue) (slope : f.slope%modulus=0) :
    f.at n%modulus=residue := by
  change (f.offset+f.slope*n)%modulus=residue
  rw [Nat.add_mod,Nat.mul_mod,slope,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod,initial]

/-- At these repeated high excursions, restarting with the B8 landing
height would increase the proposed rank. -/
theorem repeated_increase (n : Nat) :
    Front4bB8Debt.Admitted (seed (parameter n)) (landOne n) ∧
    Front4bB8Debt.Admitted (seed (parameter n)) (landTwo n) ∧
    landOne n<landTwo n ∧
    landOne n-seed (parameter n)<landTwo n-seed (parameter n) ∧
    Segment (landOne n) (landTwo n) 7 11 3511 ∧
    Segment (seed (parameter n)) (landOne n) 75 118 (3^8*B67+2^106*10181) ∧
    Segment (seed (parameter n)) (landTwo n) 82 129 (3^15*B67+2^106*36646903) := by
  obtain ⟨beforeOne,exitOne,beforeTwo,exitTwo⟩ := physical n
  have one : Segment (X (parameter n)) (landOne n) 8 12 10181 := compose beforeOne exitOne
  have two : Segment (landOne n) (landTwo n) 7 11 3511 := compose beforeTwo exitTwo
  have twice : Segment (X (parameter n)) (landTwo n) 15 23 36646903 := compose one two
  have old := (pivotHistory (parameter n)).2.2.2.2
  have phase1 : landOne n%9=2 := phaseAt n (f:=qOne) (by decide) (by decide)
  have phase2 : landTwo n%9=2 := phaseAt n (f:=qTwo) (by decide) (by decide)
  have odd1 : landOne n%2=1 := phaseAt n (f:=qOne) (by decide) (by decide)
  have odd2 : landTwo n%2=1 := phaseAt n (f:=qTwo) (by decide) (by decide)
  have book : 2048*landTwo n=2187*landOne n+3511 := two.book
  have increase : landOne n<landTwo n := by omega
  have low : seed (parameter n)≤landOne n := by
    rw [seedEq]
    simp only [base,landOne,qOne,Affine.at]
    omega
  have high : landTwo n<8*seed (parameter n) := by
    rw [seedEq]
    simp only [base,landTwo,qTwo,Affine.at,Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul]
    omega
  exact ⟨⟨low,by omega,odd1,phase1⟩,⟨by omega,high,odd2,phase2⟩,
    increase,Nat.sub_lt_sub_right low increase,two,compose old one,compose old twice⟩

end CollatzCharacterBridge.Q81RepeatedThree
