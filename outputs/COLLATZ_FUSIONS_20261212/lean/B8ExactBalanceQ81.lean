import B8ExactBalance
import Front4bQ81C7Next

namespace CollatzCharacterBridge.B8ExactBalanceQ81

open StagedCylinder (Segment compose)
open Front4bRowC7 (seed)
open Front4bQ81C7Next (B67 X pivotHistory ExactA2Hop)
open P5CompensationMeetings (Affine)
open A2SecondSwitchWordCompiler (ValWord compile_word)

abbrev parameter (n : Nat) : Nat := 3+4*(590818226980451737+2^65*n)

private def seedLine : Affine := ⟨766925905978929074358785085474664100419102777527423,
  47890485652059026823698344598447161988085597568237568⟩
private def xLine : Affine := ⟨876391050261608480015147165153534995600351854970651,
  54726007676808911938124215922045470030950543019474944⟩
private def wLine : Affine := ⟨1478909897316464310025560841196590305075593755262975,
  92350137954615038895584614368451730677229041345363968⟩
private def uLine : Affine := ⟨770135488974272897234203523586370540758113542968187,
  48090907214545441321674260940689652198379057092957312⟩
private def yLine : Affine := ⟨1155203233461409345851305285379555811137170314452281,
  72136360821818161982511391411034478297568585639435968⟩
private def qLine : Affine := ⟨866402425096057009388478964034666858352877735839211,
  54102270616363621486883543558275858723176439229576976⟩

def W (n : Nat) : Nat := wLine.at n
def U (n : Nat) : Nat := uLine.at n
def Y (n : Nat) : Nat := yLine.at n
def Q (n : Nat) : Nat := qLine.at n

private theorem seedEq (n : Nat) : seed (parameter n)=seedLine.at n := by
  change Front4bRowEven.originalSeed (Front4bRowC7.parameter (parameter n))=_
  rw [Front4bRowEven.originalSeedFormula]
  simp only [Front4bRowC7.parameter,parameter,seedLine,Affine.at,Nat.mul_add,←Nat.mul_assoc,
    Nat.reducePow,Nat.reduceMul,Nat.reduceAdd] <;> omega

private theorem xEq (n : Nat) : X (parameter n)=xLine.at n := by
  rw [Front4bQ81C7Next.xAffine]
  simp only [parameter,xLine,Affine.at,Nat.mul_add,←Nat.mul_assoc,
    Nat.reducePow,Nat.reduceMul,Nat.reduceAdd] <;> omega

private theorem affineLt (n : Nat) {f g : Affine} (base : f.offset<g.offset)
    (slope : f.slope≤g.slope) : f.at n<g.at n :=
  Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right _ slope)

private theorem affinePhase (n : Nat) {f : Affine} {d r : Nat}
    (base : f.offset%d=r) (slope : f.slope%d=0) : f.at n%d=r := by
  change (f.offset+f.slope*n)%d=r
  rw [Nat.add_mod,Nat.mul_mod,slope,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod,base]

private theorem affineBook (n : Nat) {f g : Affine} {j s c : Nat}
    (base : 2^s*g.offset=3^j*f.offset+c) (slope : 2^s*g.slope=3^j*f.slope) :
    2^s*g.at n=3^j*f.at n+c := by
  change 2^s*(g.offset+g.slope*n)=3^j*(f.offset+f.slope*n)+c
  rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc,base,slope]
  ac_rfl

private theorem liveCuts (n : Nat) : 0<W n ∧ 0<U n ∧ 0<Y n ∧ 0<Q n := by
  simp only [W,U,Y,Q,wLine,uLine,yLine,qLine,Affine.at]
  omega

private theorem oddCuts (n : Nat) : W n%2=1 ∧ U n%2=1 ∧ Y n%2=1 ∧ Q n%2=1 :=
  ⟨affinePhase n (f := wLine) (by decide) (by decide),
    affinePhase n (f := uLine) (by decide) (by decide),
    affinePhase n (f := yLine) (by decide) (by decide),
    affinePhase n (f := qLine) (by decide) (by decide)⟩

private def onesCofactor (n : Nat) : Nat := 45132748331190927429979273718157663118762016457
  +2818302549884492153795917186537223226233796427776*n

private def G (n : Nat) : Nat := 431737072305775877957681073672925679618964086182641665
  +26959707457436959104698208459549512074312470132726693888*n

private def twosCofactor (n : Nat) : Nat := 12270705619408087101126087465926436823877
  +766240971683969266470575361709891014763584*n

private theorem wOnesForm (n : Nat) : W n=2^15*onesCofactor n-1 := by
  simp only [W,wLine,Affine.at,onesCofactor,Nat.pow_succ,Nat.reducePow,Nat.mul_add,
    ←Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd]
  omega

private theorem gOnesForm (n : Nat) : G n=2*3^14*onesCofactor n-1 := by
  simp only [G,onesCofactor,Nat.reducePow,Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd]
  omega

private theorem gTwosForm (n : Nat) : G n=TwosCompression.runStart 22 (twosCofactor n) := by
  simp only [G,TwosCompression.runStart,twosCofactor,Nat.reducePow,Nat.mul_add,
    ←Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd]
  omega

private theorem uTwosForm (n : Nat) : U n=TwosCompression.runEnd 22 (twosCofactor n) := by
  simp only [U,uLine,Affine.at,TwosCompression.runEnd,twosCofactor,Nat.reducePow,Nat.mul_add,
    ←Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd]
  omega

private theorem middlePhysical (n : Nat) (wp : 0<W n) (wo : W n%2=1) :
    Segment (W n) (U n) 36 58 437296716887443153 := by
  have pos : 0<onesCofactor n := by dsimp only [onesCofactor]; omega
  have first := FixedSourceRun.ones_prefix 14 (onesCofactor n) pos
  have run : FixedSourceRun.Ones (W n) 14 := by rw [wOnesForm]; exact first.2
  have atG : orbit (W n) 14=G n := by rw [wOnesForm,gOnesForm]; exact first.1
  have second := TwosCompression.two_prefix 22 (twosCofactor n)
  have doses : TwosCompression.Twos (G n) 22 := by rw [gTwosForm]; exact second.2
  have atU : orbit (G n) 22=U n := by rw [gTwosForm,uTwosForm]; exact second.1
  have left := A2HalfAdaptive.ones_segment (W n) 14 wp wo run
  have right := A2LongDosePhysicalWordBridge.twos_segment_of_word
    (atG ▸ orbit_pos (W n) wp 14) (atG ▸ orbit_odd (W n) wo 14) doses
  rw [atG] at left
  rw [atU] at right
  exact compose left right

theorem physical (n : Nat) :
    Segment (X (parameter n)) (W n) 3 4 23 ∧ Segment (W n) (U n) 36 58 437296716887443153 ∧
      Segment (U n) (Y n) 1 1 1 ∧ Segment (Y n) (Q n) 1 2 1 := by
  obtain ⟨_,nx,_,xPhase,_⟩ := pivotHistory (parameter n)
  have xp : 0<X (parameter n) := by omega
  have xo : X (parameter n)%2=1 := by omega
  obtain ⟨wp,up,yp,qp⟩ := liveCuts n
  obtain ⟨wo,uo,yo,qo⟩ := oddCuts n
  have addW : 2^4*W n=3^3*X (parameter n)+23 := by
    rw [xEq]
    exact affineBook n (f := xLine) (g := wLine) (j := 3) (s := 4) (c := 23)
      (by decide) (by decide)
  have addY : 2^1*Y n=3^1*U n+1 :=
    affineBook n (f := uLine) (g := yLine) (j := 1) (s := 1) (c := 1)
      (by decide) (by decide)
  have addQ : 2^2*Q n=3^1*Y n+1 :=
    affineBook n (f := yLine) (g := qLine) (j := 1) (s := 2) (c := 1)
      (by decide) (by decide)
  exact ⟨compile_word [1,2,1] xp xo wp wo (by simp [ValWord]) addW,
    middlePhysical n wp wo,
    compile_word [1] up uo yp yo (by simp [ValWord]) addY,
    compile_word [2] yp yo qp qo (by simp [ValWord]) addQ⟩

private theorem admittedFromPair {N x y z j s c : Nat} (above : N≤x)
    (odd : x%2=1) (window : x<2*N+1) (history : Segment N x j s c)
    (one : Segment x y 1 1 1) (two : Segment y z 1 2 1) :
    A2FirstCrossingFusion.Admitted N x j s c := by
  have atOne := A2Header.physical_endpoint one.physical
  have atTwo := A2Header.physical_endpoint (compose one two).physical
  have run : FixedSourceRun.Ones x 1 := by
    intro i hi
    have iz : i=0 := by omega
    subst i
    change 3*x+1=2*orbit x 1
    rw [atOne]
    exact one.book.symm
  have factor : 3*orbit x 1+1=4*orbit x 2 := by
    rw [atOne,atTwo]
    exact two.book.symm
  exact ⟨above,odd,window,history,1,by decide,run,factor⟩

private theorem pairFromPhase {x : Nat} (phase : x%16=11) :
    ∃ y z, Segment x y 1 1 1 ∧ Segment y z 1 2 1 := by
  let k := x/16
  let y := 24*k+17
  let z := 18*k+13
  have split : x=16*k+11 := by dsimp only [k]; omega
  have addOne : 2*y=3*x+1 := by rw [split]; dsimp only [y]; omega
  have addTwo : 4*z=3*y+1 := by dsimp only [y,z]; omega
  have xp : 0<x := by omega
  have xo : x%2=1 := by omega
  have yp : 0<y := by dsimp only [y]; omega
  have yo : y%2=1 := by dsimp only [y]; omega
  have zp : 0<z := by dsimp only [z]; omega
  have zo : z%2=1 := by dsimp only [z]; omega
  exact ⟨y,z,compile_word [1] xp xo yp yo (by simp [ValWord]) addOne,
    compile_word [2] yp yo zp zo (by simp [ValWord]) addTwo⟩

theorem reentryU (n : Nat) : ExactA2Hop (parameter n) (U n) 39 62 10448924082030070231 := by
  obtain ⟨toW,toU,toY,toQ⟩ := physical n
  obtain ⟨_,_,xUpper,_,origin⟩ := pivotHistory (parameter n)
  have above : seed (parameter n)<U n := by
    rw [seedEq]
    exact affineLt n (f := seedLine) (g := uLine) (by decide) (by decide)
  have below : U n<X (parameter n) := by
    rw [xEq]
    exact affineLt n (f := uLine) (g := xLine) (by decide) (by decide)
  have tail : Segment (X (parameter n)) (U n) 39 62 10448924082030070231 := compose toW toU
  have window : U n<2*seed (parameter n)+1 := by omega
  exact ⟨tail,Nat.sub_lt_sub_right (Nat.le_of_lt above) below,
    admittedFromPair (Nat.le_of_lt above) (oddCuts n).2.1 window (compose origin tail) toY toQ⟩

theorem reentryQ (n : Nat) : ExactA2Hop (parameter n) (Q n) 41 65 117098746830407571599 := by
  obtain ⟨toW,toU,toY,toQ⟩ := physical n
  obtain ⟨_,_,xUpper,_,origin⟩ := pivotHistory (parameter n)
  have above : seed (parameter n)<Q n := by
    rw [seedEq]
    exact affineLt n (f := seedLine) (g := qLine) (by decide) (by decide)
  have below : Q n<X (parameter n) := by
    rw [xEq]
    exact affineLt n (f := qLine) (g := xLine) (by decide) (by decide)
  have tail : Segment (X (parameter n)) (Q n) 41 65 117098746830407571599 :=
    compose (compose (compose toW toU) toY) toQ
  have window : Q n<2*seed (parameter n)+1 := by omega
  have phase : Q n%16=11 := affinePhase n (f := qLine) (by decide) (by decide)
  obtain ⟨p,z,one,two⟩ := pairFromPhase phase
  exact ⟨tail,Nat.sub_lt_sub_right (Nat.le_of_lt above) below,
    admittedFromPair (Nat.le_of_lt above) (oddCuts n).2.2.2 window (compose origin tail) one two⟩

private theorem marginAtW {w : Nat} (live : 13≤w) :
    B8ExactBalance.covers w 37 59 1600120526814041203 := by
  change 3^37*w+1600120526814041203<2^59*w
  simp only [Nat.reducePow]
  omega

/-- The exact grouped balance repays the expansion to W without restarting N.
The physical fourteen ones and twenty-two twos fall short of the older
quota 3·(r+1)≤2·K. -/
theorem b8Repayment (n : Nat) :
    X (parameter n)<W n ∧ Front4bB8Debt.Admitted (seed (parameter n)) (W n) ∧
      Front4bB8Debt.Admitted (seed (parameter n)) (Y n) ∧
      Y n-seed (parameter n)<W n-seed (parameter n) ∧
      Segment (W n) (Y n) 37 59 1600120526814041203 ∧
      Segment (seed (parameter n)) (Y n) 107 169 11148608512084794332645325490969006508167761328670971 := by
  obtain ⟨toW,toU,toY,_⟩ := physical n
  obtain ⟨large,nx,_,_,origin⟩ := pivotHistory (parameter n)
  have expand : X (parameter n)<W n := by
    rw [xEq]
    exact affineLt n (f := xLine) (g := wLine) (by decide) (by decide)
  have width : W n<8*seed (parameter n) := by
    rw [seedEq]
    simp only [W,wLine,seedLine,Affine.at,Nat.mul_add,←Nat.mul_assoc,Nat.reduceMul]
    omega
  have phaseW : W n%9=2 := affinePhase n (f := wLine) (by decide) (by decide)
  have phaseU : U n%3=1 := affinePhase n (f := uLine) (by decide) (by decide)
  have guard : Front4bB8Debt.Admitted (seed (parameter n)) (W n) :=
    ⟨Nat.le_of_lt (Nat.lt_trans nx expand),width,(oddCuts n).1,phaseW⟩
  have yAbove : seed (parameter n)<Y n := by
    rw [seedEq]
    exact affineLt n (f := seedLine) (g := yLine) (by decide) (by decide)
  have wLive : 13≤W n := Nat.le_trans (by decide : 13≤2048)
    (Nat.le_trans large (Nat.le_of_lt (Nat.lt_trans nx expand)))
  have margin := marginAtW wLive
  obtain ⟨localBook,absoluteBook,below,_⟩ :=
    B8ExactBalance.return_one guard (compose origin toW) toU phaseU toY margin
  have phaseY : Y n%9=2 := affinePhase n (f := yLine) (by decide) (by decide)
  exact ⟨expand,guard,⟨Nat.le_of_lt yAbove,Nat.lt_trans below width,(oddCuts n).2.2.1,phaseY⟩,
    Nat.sub_lt_sub_right (Nat.le_of_lt yAbove) below,localBook,absoluteBook⟩

end CollatzCharacterBridge.B8ExactBalanceQ81
