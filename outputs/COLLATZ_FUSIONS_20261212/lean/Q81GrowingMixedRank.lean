import Q81RechargeHighTwo
import B8ExactBalance

namespace CollatzCharacterBridge.Q81GrowingMixedRank

open StagedCylinder (Segment compose)
open Q81RechargeHighTwo (High)

set_option maxHeartbeats 950000
set_option maxRecDepth 15000

/-- The guarded high relation now also contains a long pure excursion,
a pair and an extra dose, then a short pure excursion. -/
def Hop (N P Q : Nat) : Prop :=
  High N P ∧ High N Q ∧
    (Segment P Q 3 5 49 ∨ Segment P Q 4 6 179 ∨
     Segment P Q 5 8 527 ∨ Segment P Q 5 8 581 ∨
     Segment P Q 10 16 270587 ∨ Segment P Q 10 16 280955)

private theorem full_rank {N P H Q C : Nat} (high : High N P)
    (long : Segment P H 4 6 179) (cap : H<9*N) (path : Segment P Q 10 16 C)
    (cCap : C≤280955) (closing : Q%27=26) :
    5*N<Q ∧ Q<P ∧ Q<8*N ∧ Q-N<P-N ∧ B8ExactBalance.covers P 10 16 C := by
  obtain ⟨⟨above,width⟩,_⟩ := high
  have bookH : 64*H=81*P+179 := long.book
  have bookQ : 65536*Q=59049*P+C := path.book
  have smaller : Q<P := by omega
  have aboveN : 5*N<Q := by omega
  exact ⟨aboveN,smaller,by omega,Nat.sub_lt_sub_right (by omega) smaller,
    (B8ExactBalance.covers_iff path).2 smaller⟩

/-- A long hop followed by (1,2,2) and the short hop drops below the
pivot preceding the complete, possibly expanding, excursion. -/
theorem long_one_two_dose_short {N P H J Q j S B : Nat} (high : High N P)
    (origin : Segment N P j S B) (long : Segment P H 4 6 179) (cap : H<9*N)
    (weak : Segment H J 3 5 23) (closing : Segment J Q 3 5 49) :
    Segment P Q 10 16 270587 ∧ Segment N Q (j+10) (S+16) (59049*B+2^S*270587) ∧
      5*N<Q ∧ Q<P ∧ Q<8*N ∧ Q%27=26 ∧ Q-N<P-N ∧
      B8ExactBalance.covers P 10 16 270587 ∧ (6*N≤Q → Hop N P Q) := by
  have path : Segment P Q 10 16 270587 := compose (compose long weak) closing
  have endBook : 32*Q=27*J+49 := closing.book
  have phase : Q%27=26 := by omega
  obtain ⟨lower,smaller,width,rank,budget⟩ := full_rank high long cap path (by decide) phase
  exact ⟨path,compose origin path,lower,smaller,width,phase,rank,budget,
    fun ge => ⟨high,⟨⟨ge,by omega⟩,phase⟩,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl path))))⟩⟩

/-- The other order, (2,1,2), is repaid at the same old checkpoint. -/
theorem long_two_one_dose_short {N P H J Q j S B : Nat} (high : High N P)
    (origin : Segment N P j S B) (long : Segment P H 4 6 179) (cap : H<9*N)
    (weak : Segment H J 3 5 29) (closing : Segment J Q 3 5 49) :
    Segment P Q 10 16 280955 ∧ Segment N Q (j+10) (S+16) (59049*B+2^S*280955) ∧
      5*N<Q ∧ Q<P ∧ Q<8*N ∧ Q%27=26 ∧ Q-N<P-N ∧
      B8ExactBalance.covers P 10 16 280955 ∧ (6*N≤Q → Hop N P Q) := by
  have path : Segment P Q 10 16 280955 := compose (compose long weak) closing
  have endBook : 32*Q=27*J+49 := closing.book
  have phase : Q%27=26 := by omega
  obtain ⟨lower,smaller,width,rank,budget⟩ := full_rank high long cap path (by decide) phase
  exact ⟨path,compose origin path,lower,smaller,width,phase,rank,budget,
    fun ge => ⟨high,⟨⟨ge,by omega⟩,phase⟩,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr path))))⟩⟩

private theorem residue729 {P Q a b C inv tag : Nat} (phase : P%27=26)
    (book : b*Q=a*P+C) (zero : (inv*a*27)%729=0)
    (one : (inv*b)%729=1) (tagEq : (inv*(a*26+C))%729=tag) : Q%729=tag := by
  have coords := Nat.mod_add_div P 27
  rw [phase] at coords
  have expand : inv*(a*P+C)=inv*(a*26+C)+(inv*a*27)*(P/27) := calc
    _ = inv*(a*(26+27*(P/27))+C) := congrArg (fun z : Nat => inv*(a*z+C)) coords.symm
    _ = _ := by simp only [Nat.mul_add,←Nat.mul_assoc]; ac_rfl
  calc
    Q%729 = (inv*(b*Q))%729 := by
      rw [←Nat.mul_assoc,Nat.mul_mod (inv*b) Q,one,Nat.one_mul,Nat.mod_mod]
    _ = (inv*(a*P+C))%729 := congrArg (fun z : Nat => (inv*z)%729) book
    _ = tag := by
      rw [expand,Nat.add_mod (inv*(a*26+C)),Nat.mul_mod (inv*a*27),zero,
        Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod,tagEq]

private theorem marked {N P Q : Nat} (hop : Hop N P Q) :
    (Q%729=593 ∧ 32*Q=27*P+49) ∨ (Q%729=161 ∧ 64*Q=81*P+179) ∨
    (Q%729=377 ∧ 256*Q=243*P+527) ∨ (Q%729=269 ∧ 256*Q=243*P+581) ∨
    (Q%729=215 ∧ 65536*Q=59049*P+270587) ∨ (Q%729=134 ∧ 65536*Q=59049*P+280955) := by
  obtain ⟨⟨_,phase⟩,_,old|old|old|old|long|long⟩ := hop
  · have eq : 32*Q=27*P+49 := old.book
    exact Or.inl ⟨residue729 (inv:=524) phase eq (by decide) (by decide) (by decide),eq⟩
  · have eq : 64*Q=81*P+179 := old.book
    exact Or.inr (Or.inl ⟨residue729 (inv:=262) phase eq (by decide) (by decide) (by decide),eq⟩)
  · have eq : 256*Q=243*P+527 := old.book
    exact Or.inr (Or.inr (Or.inl
      ⟨residue729 (inv:=430) phase eq (by decide) (by decide) (by decide),eq⟩))
  · have eq : 256*Q=243*P+581 := old.book
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨residue729 (inv:=430) phase eq (by decide) (by decide) (by decide),eq⟩)))
  · have eq : 65536*Q=59049*P+270587 := long.book
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨residue729 (inv:=463) phase eq (by decide) (by decide) (by decide),eq⟩))))
  · have eq : 65536*Q=59049*P+280955 := long.book
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨residue729 (inv:=463) phase eq (by decide) (by decide) (by decide),eq⟩))))

/-- All six incoming words are distinguished by a residue modulo 729. -/
theorem predecessor_unique {N P R Q : Nat} (first : Hop N P Q) (second : Hop N R Q) :
    P=R := by
  rcases marked first with ⟨p,ep⟩|⟨p,ep⟩|⟨p,ep⟩|⟨p,ep⟩|⟨p,ep⟩|⟨p,ep⟩ <;>
    rcases marked second with ⟨r,er⟩|⟨r,er⟩|⟨r,er⟩|⟨r,er⟩|⟨r,er⟩|⟨r,er⟩ <;> omega


open P5CompensationMeetings (Affine Word checkWord word_segment affine_edge)
open Front4bQ81C7Next (X B67 pivotHistory)
open Front4bRowC7 (seed)

abbrev witnessParameter (n : Nat) : Nat := 2793475215+2^33*n

private def original : Affine := ⟨906534536669119598782295701596020124667007,2787593149816327892691964784081045188247552⟩
private def initial : Affine := ⟨1035926350246014870004205931536839285014523,3185472897999507371459867335043700297302016⟩
private def pLine : Affine := ⟨6300358606351002371176588491003449323281149,19373598888997148860885658528171071583158272⟩
private def hLine : Affine := ⟨7973891361162987376020369808926240549777707,24519711093887016527058411574716512472434688⟩
private def peakLine : Affine := ⟨8970627781308360798022916035042020618499921,27584674980622893592940713021556076531489024⟩
private def jLine : Affine := ⟨6727970835981270598517187026281515463874941,20688506235467170194705534766167057398616768⟩
private def qLine : Affine := ⟨5676725392859197067498876553425028672644483,17455927136175424851782794958953454680082898⟩
private def prefixWord : Word :=
  [(1,⟨1553889525369022305006308897305258927521785,4778209346999261057189801002565550445953024⟩),
   (2,⟨1165417144026766728754731672978944195641339,3583657010249445792892350751924162834464768⟩),
   (1,⟨1748125716040150093132097509468416293462009,5375485515374168689338526127886244251697152⟩),
   (2,⟨1311094287030112569849073132101312220096507,4031614136530626517003894595914683188772864⟩),
   (1,⟨1966641430545168854773609698151968330144761,6047421204795939775505841893872024783159296⟩),
   (2,⟨1474981072908876641080207273613976247608571,4535565903596954831629381420404018587369472⟩),
   (1,⟨2212471609363314961620310910420964371412857,6803348855395432247444072130606027881054208⟩),
   (2,⟨1659353707022486221215233182815723278559643,5102511641546574185583054097954520910790656⟩),
   (1,⟨2489030560533729331822849774223584917839465,7653767462319861278374581146931781366185984⟩),
   (2,⟨1866772920400296998867137330667688688379599,5740325596739895958780935860198836024639488⟩),
   (1,⟨2800159380600445498300705996001533032569399,8610488395109843938171403790298254036959232⟩),
   (1,⟨4200239070900668247451058994002299548854099,12915732592664765907257105685447381055438848⟩),
   (1,pLine)]
private def longWord : Word :=
  [(3,⟨2362634477381625889191220684126293496230431,7265099583373930822832121948064151843684352⟩),
   (1,⟨3543951716072438833786831026189440244345647,10897649375060896234248182922096227765526528⟩),
   (1,⟨5315927574108658250680246539284160366518471,16346474062591344351372274383144341648289792⟩),
   (1,hLine)]
private def pairWord : Word :=
  [(1,⟨11960837041744481064030554713389360824666561,36779566640830524790587617362074768708652032⟩),
   (2,peakLine)]
private def shortWord : Word :=
  [(3,⟨2522989063492976474443945134855568298953103,7758189838300188823014575537312646524481288⟩),
   (1,⟨3784483595239464711665917702283352448429655,11637284757450283234521863305968969786721932⟩),
   (1,qLine)]

private theorem seedEq (n : Nat) : seed (witnessParameter n)=original.at n := by
  change Front4bRowEven.originalSeed (Front4bRowC7.parameter (witnessParameter n))=_
  rw [Front4bRowEven.originalSeedFormula]
  simp only [Front4bRowC7.parameter,witnessParameter,original,Affine.at,Nat.mul_add,
    ←Nat.mul_assoc,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd] <;> omega

private theorem xEq (n : Nat) : X (witnessParameter n)=initial.at n := by
  rw [Front4bQ81C7Next.xAffine]
  simp only [witnessParameter,initial,Affine.at,Nat.mul_add,←Nat.mul_assoc,
    Nat.reducePow,Nat.reduceMul,Nat.reduceAdd] <;> omega

private theorem affineLt {f g : Affine} {a b : Nat} (n : Nat)
    (base : a*f.offset<b*g.offset) (slope : a*f.slope≤b*g.slope) :
    a*f.at n<b*g.at n := by
  simp only [Affine.at,Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right _ slope)

private theorem affineLe {f g : Affine} {a b : Nat} (n : Nat)
    (base : a*f.offset≤b*g.offset) (slope : a*f.slope≤b*g.slope) :
    a*f.at n≤b*g.at n := by
  simp only [Affine.at,Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_le_add base (Nat.mul_le_mul_right _ slope)

private theorem phaseAt {f : Affine} {m r : Nat} (n : Nat)
    (base : f.offset%m=r) (slope : f.slope%m=0) : f.at n%m=r := by
  change (f.offset+f.slope*n)%m=r
  rw [Nat.add_mod,Nat.mul_mod,slope,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod,base]

private def prefixBelow (start : Affine) : Word→Bool
  | [] => true
  | (_,next)::more =>
    decide (start.offset<6*original.offset ∧ start.slope≤6*original.slope) &&
      prefixBelow next more

private theorem beforeBound {start : Affine} {word : Word} (n i : Nat)
    (phys : checkWord start word=true) (cap : prefixBelow start word=true)
    (live : i<word.length) : orbit (start.at n) i<6*original.at n := by
  induction word generalizing start i with
  | nil => simp at live
  | cons edge more ih =>
    rcases edge with ⟨a,next⟩
    change (decide (P5CompensationMeetings.EdgeCoefficients start next a) &&
      checkWord next more)=true at phys
    change (decide (start.offset<6*original.offset ∧ start.slope≤6*original.slope) &&
      prefixBelow next more)=true at cap
    have pb := Bool.and_eq_true_iff.mp phys
    have cb := Bool.and_eq_true_iff.mp cap
    cases i with
    | zero =>
      have bounds : start.offset<6*original.offset ∧ start.slope≤6*original.slope :=
        of_decide_eq_true cb.1
      change start.at n<6*original.at n
      simpa only [Nat.one_mul] using affineLt (a:=1) (b:=6) n
        (by simpa only [Nat.one_mul] using bounds.1)
        (by simpa only [Nat.one_mul] using bounds.2)
    | succ i =>
      have edge := affine_edge (of_decide_eq_true pb.1) n
      have ep := A2Header.physical_endpoint edge.physical
      have bounded : i<more.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using live
      rw [show i+1=1+i by omega,orbit_add,ep]
      exact ih i pb.2 cb.2 bounded

private theorem startingWord (n : Nat) : Segment (X (witnessParameter n)) (pLine.at n) 13 18 4170527 := by
  rw [xEq]
  exact word_segment n initial prefixWord (by decide)

private theorem completedWords (n : Nat) :
    Segment (pLine.at n) (hLine.at n) 4 6 179 ∧
    Segment (hLine.at n) (peakLine.at n) 2 3 5 ∧
    Segment (peakLine.at n) (jLine.at n) 1 2 1 ∧
    Segment (jLine.at n) (qLine.at n) 3 5 49 :=
  ⟨word_segment n pLine longWord (by decide),word_segment n hLine pairWord (by decide),
   affine_edge (x:=peakLine) (y:=jLine) (a:=2) (by decide) n,
   word_segment n jLine shortWord (by decide)⟩

/-- An infinite physical Q81 subfamily starts at its first six-N cut,
crosses nine N during the recharge, and returns to the phase-26 band
strictly below the original high pivot. -/
theorem first_high_witness (n : Nat) :
    let t := witnessParameter n
    ∃ P H R J Q, (∀ i<13, orbit (X t) i<6*seed t) ∧
      High (seed t) P ∧ High (seed t) Q ∧ Q<P ∧ 9*seed t<R ∧
      Segment (X t) P 13 18 4170527 ∧ Segment P H 4 6 179 ∧ Segment H R 2 3 5 ∧
      Segment R J 1 2 1 ∧ Segment J Q 3 5 49 ∧ Hop (seed t) P Q ∧
      Segment (seed t) Q 90 140 (3^23*B67+2^106*317198207351) := by
  let t := witnessParameter n
  have before : ∀ i<13, orbit (X t) i<6*seed t := by
    intro i hi
    change orbit (X (witnessParameter n)) i<6*seed (witnessParameter n)
    rw [xEq,seedEq]
    exact beforeBound (word:=prefixWord) n i (by decide) (by decide) hi
  have pLow : 6*seed t≤pLine.at n := by
    change 6*seed (witnessParameter n)≤pLine.at n
    rw [seedEq]
    simpa only [Nat.one_mul] using affineLe (f:=original) (g:=pLine) (a:=6) (b:=1)
      n (by decide) (by decide)
  have pCap : pLine.at n<9*seed t := by
    change pLine.at n<9*seed (witnessParameter n)
    rw [seedEq]
    simpa only [Nat.one_mul] using affineLt (f:=pLine) (g:=original) (a:=1) (b:=9)
      n (by decide) (by decide)
  have pHigh : High (seed t) (pLine.at n) :=
    ⟨⟨pLow,pCap⟩,phaseAt n (f:=pLine) (by decide) (by decide)⟩
  have hCap : hLine.at n<9*seed t := by
    change hLine.at n<9*seed (witnessParameter n)
    rw [seedEq]
    simpa only [Nat.one_mul] using affineLt (f:=hLine) (g:=original) (a:=1) (b:=9)
      n (by decide) (by decide)
  have peakHigh : 9*seed t<peakLine.at n := by
    change 9*seed (witnessParameter n)<peakLine.at n
    rw [seedEq]
    simpa only [Nat.one_mul] using affineLt (f:=original) (g:=peakLine) (a:=9) (b:=1)
      n (by decide) (by decide)
  have qLow : 6*seed t≤qLine.at n := by
    change 6*seed (witnessParameter n)≤qLine.at n
    rw [seedEq]
    simpa only [Nat.one_mul] using affineLe (f:=original) (g:=qLine) (a:=6) (b:=1)
      n (by decide) (by decide)
  have toP := startingWord n
  obtain ⟨long,pair,dose,closing⟩ := completedWords n
  have first := compose (pivotHistory t).2.2.2.2 toP
  obtain ⟨whole,_,_,rank,_,_,_,_,typed⟩ :=
    long_one_two_dose_short pHigh first long hCap (compose pair dose) closing
  have hop := typed qLow
  have absolute : Segment (seed t) (qLine.at n) 90 140 (3^23*B67+2^106*317198207351) :=
    compose (pivotHistory t).2.2.2.2 (compose toP whole)
  exact ⟨pLine.at n,hLine.at n,peakLine.at n,jLine.at n,qLine.at n,before,pHigh,hop.2.1,
    rank,peakHigh,toP,long,pair,dose,closing,hop,absolute⟩

end CollatzCharacterBridge.Q81GrowingMixedRank
