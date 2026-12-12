import Front4bWideOverrunClassify
import Front4bQ6SecondTerminal

namespace CollatzCharacterBridge.Front4bQ6OnesEight

open StagedCylinder (Segment compose)
open A2Header (physical_endpoint)
open A2CertifiedLanding (Descended PaidMeeting)
open A2SecondSwitchWordCompiler (ValWord compile_word)
open Front4bShortTwosFollowup (original)
open Front4bWideOverrunClassify (wideEntry W wCost wHistory)
open Front4bWideOverrun (Progress)

set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option exponentiation.threshold 512

abbrev base : Nat := 86822534199999064126726832138879203025943865572623713817
def parameter (h : Nat) : Nat := base+2^186*h
def seed (h : Nat) : Nat := original (wideEntry (parameter h))
abbrev seedBase : Nat :=
  6090781242744813482510311674918228857236272438945080443787300407218997286842674559269024557424074971784007
abbrev terminalBase : Nat :=
  1195327267966783549583199722829814273917140997787913498065044770143836012651483674136652594508592065494441237
def terminal (h : Nat) : Nat := terminalBase+2*3^226*h
abbrev localCost : Nat := 111325811080885517363801129061969384258273987429889492181215
def absoluteCost : Nat := 3^121*wCost+2^161*localCost

private def word : List Nat :=
  (List.replicate 6 Front4bNegativePeriod.letters).flatten ++
  Front4bNegativePeriod.lateLetters ++ Front4bNegativePeriod.lateLetters ++ [1,1,1,1,1,1,1,1,2]

private theorem seedAffine (h : Nat) : seed h=seedBase+3*2^350*h := by
  change 66454686090409977798212283931043256094246770418503+
    2^147*3^1*(49+256*(443+512*(base+2^186*h)))=seedBase+3*2^350*h
  simp only [base,seedBase,Nat.mul_add,Nat.reducePow,Nat.reduceMul,Nat.reduceAdd,Nat.mul_assoc]
  omega

private theorem terminalEquation (h : Nat) :
    2^188*terminal h=3^121*W (parameter h)+localCost := by
  simp only [terminal,terminalBase,W,parameter,base,localCost,Nat.mul_add,Nat.reducePow,
    Nat.reduceMul,Nat.reduceAdd,Nat.mul_assoc]
  omega

private theorem wordLive : ValWord word := by
  simp [ValWord,word,Front4bNegativePeriod.letters,Front4bNegativePeriod.lateLetters]

/-- Every seed in the exact dyadic refinement reaches the same physical
word, including both late breaks and the final eight ones then two. -/
theorem history (h : Nat) :
    505≤seed h ∧ 196*seed h<terminal h ∧ terminal h<197*seed h ∧ terminal h%9=4 ∧
    Segment (seed h) (terminal h) 225 349 absoluteCost := by
  obtain ⟨low,_,phase,_,prior⟩ := wHistory (parameter h)
  have pos : 0<W (parameter h) := by omega
  have odd : W (parameter h)%2=1 := by omega
  rw [←show seed h=original (wideEntry (parameter h)) by rfl] at prior
  have hN := seedAffine h
  have bounds : 505≤seed h ∧ 196*seed h<terminal h ∧ terminal h<197*seed h := by
    simp only [terminal,terminalBase,hN,seedBase,Nat.reducePow,Nat.reduceMul,Nat.mul_assoc]
    omega
  have tOdd : terminal h%2=1 := by
    simp only [terminal,terminalBase,Nat.mul_assoc,Nat.add_mul_mod_self_left,Nat.reduceMod]
  have tPhase : terminal h%9=4 := by
    rw [terminal,Nat.add_mod,Nat.mul_mod (2*3^226),
      show terminalBase%9=4 by decide,show (2*3^226)%9=0 by decide]
    simp
  have tail : Segment (W (parameter h)) (terminal h) 121 188 localCost :=
    compile_word word pos odd (by omega) tOdd wordLive (terminalEquation h)
  exact ⟨bounds.1,bounds.2.1,bounds.2.2,tPhase,compose prior tail⟩

private theorem endpointBits {X Q k s B : Nat} (path : Segment X Q k s B) (live : 0<k) :
    0<Q ∧ Q%2=1 := by
  have split : k=k-1+1 := by omega
  have e := physical_endpoint path.physical
  rw [split] at e
  rw [←e]
  exact ⟨step_pos _,step_odd _⟩

/-- Move the meeting back to the fourth cut of the same original history. -/
theorem earlyPaid (h : Nat) (phase : h%27=21) : PaidMeeting (seed h) := by
  let N := seed h
  have affine : N=seedBase+3*2^350*h := seedAffine h
  have large : 505≤N := by rw [affine]; exact Nat.le_trans (by decide : 505≤seedBase) (by omega)
  have nPhase : N%128=71 := by
    rw [affine,Nat.add_mod,Nat.mul_mod (3*2^350),
      show seedBase%128=71 by decide,show (3*2^350)%128=0 by decide]
    simp
  have ternary : N%81=60 := by
    rw [affine,Nat.add_mod,Nat.mul_mod (3*2^350),
      show seedBase%81=51 by decide,show (3*2^350)%81=39 by decide]
    omega
  let Q := (81*N+73)/64
  let w := (64*N-33)/81
  have eqQ : 64*Q=81*N+73 := by dsimp only [Q]; omega
  have eqW : 81*w=64*N-33 := by dsimp only [w]; omega
  have sourceEq : 4096*Q=6561*w+7345 := by omega
  have wp : 0<w := by omega
  have wo : w%2=1 := by omega
  have wl : w<N := by omega
  have qp : 0<Q := by omega
  have qo : Q%2=1 := by omega
  have main : Segment N Q 4 6 73 :=
    compile_word [1,1,2,2] (by omega) (by omega) qp qo (by simp [ValWord]) eqQ
  have source : Segment w Q 8 12 7345 :=
    compile_word [1,1,1,2,1,1,1,4] wp wo qp qo (by simp [ValWord]) sourceEq
  exact ⟨w,Q,_,_,_,_,_,_,wp,wo,wl,qp,qo,main,source⟩

/-- Changing the terminal to the end of (4,5) exposes four physical ones
from an exterior source even though the meeting is above 3N. -/
theorem fourFivePaid {h Q : Nat} (tail : Segment (terminal h) Q 2 9 19) :
    3*seed h<Q ∧ PaidMeeting (seed h) := by
  obtain ⟨large,low,high,tPhase,origin⟩ := history h
  have edge : 512*Q=9*terminal h+19 := tail.book
  have phase : Q%81=80 := by omega
  have above : 3*seed h<Q := by omega
  have upper : Q<4*seed h := by omega
  let w := (16*Q-65)/81
  have sourceEq : 16*Q=81*w+65 := by dsimp only [w]; omega
  have wp : 0<w := by omega
  have wo : w%2=1 := by omega
  have wl : w<seed h := by omega
  have bits := endpointBits tail (by decide)
  have source : Segment w Q 4 4 65 :=
    compile_word [1,1,1,1] wp wo bits.1 bits.2 (by simp [ValWord]) sourceEq
  exact ⟨above,⟨w,Q,_,_,_,_,_,_,wp,wo,wl,bits.1,bits.2,compose origin tail,source⟩⟩

/-- In this dyadic class Lean constructs the physical continuation itself. -/
theorem fourFiveOnClass (h : Nat) (phase : h%512=152) :
    ∃ Q, Segment (terminal h) Q 2 9 19 ∧ 3*seed h<Q ∧ PaidMeeting (seed h) := by
  have dyadic : terminal h%1024=965 := by
    rw [terminal,Nat.add_mod,Nat.mul_mod (2*3^226),
      show terminalBase%1024=277 by decide,show (2*3^226)%1024=786 by decide]
    omega
  let Q := (9*terminal h+19)/512
  have book : 512*Q=9*terminal h+19 := by dsimp only [Q]; omega
  have tail : Segment (terminal h) Q 2 9 19 :=
    compile_word [4,5] (by omega) (by omega) (by omega) (by omega) (by simp [ValWord]) book
  exact ⟨Q,tail,fourFivePaid tail⟩

private theorem payOrAdmit {h Q j S B : Nat} (historyQ : Segment (seed h) Q j S B)
    (bits : 0<Q ∧ Q%2=1) (width : Q<8*seed h) (phase : Q%9=2) :
    Progress (seed h) (terminal h) := by
  have strict : Q<terminal h := by have H := (history h).2.1; omega
  by_cases descent : Q<seed h
  · exact Or.inl (Or.inl (Or.inl ⟨Q,j,S,B,bits.1,bits.2,descent,historyQ⟩))
  · exact Or.inr ⟨Q,j,S,B,strict,historyQ,by omega,width,bits.2,phase⟩

/-- A first physical valuation at least seven admits a smaller typed
pivot, or uses the under-three consumer. -/
theorem firstStrong {h a Q : Nat} (last : Segment (terminal h) Q 1 a 1) (strong : 7≤a) :
    Progress (seed h) (terminal h) := by
  obtain ⟨large,low,high,tPhase,origin⟩ := history h
  have bits := endpointBits last (by decide)
  have absolute := compose origin last
  have edge : 2^a*Q=3*terminal h+1 := last.book
  by_cases more : 8≤a
  · have bound := Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) more)
    change 256*Q≤2^a*Q at bound
    rw [edge] at bound
    exact Or.inl (Front4bB8Weak.consumeUnderThree (by omega) (by omega) (by omega)
      bits.1 bits.2 absolute)
  · have exactA : a=7 := by omega
    rw [exactA] at edge
    change 128*Q=3*terminal h+1 at edge
    exact payOrAdmit absolute bits (by omega) (by omega)

private theorem pairBound {h a b Q : Nat} (bLive : 1≤b)
    (tail : Segment (terminal h) Q 2 (a+b) (3+2^a)) {k : Nat}
    (live : 1≤k) (count : k≤a+b) :
    2^k*Q≤9*terminal h+3+2^(k-1) := by
  have raw : 2^(a+b)*Q=9*terminal h+(3+2^a) := tail.book
  have qp := (endpointBits tail (by decide)).1
  have form (m : Nat) (mLive : 1≤m) :
      2^(m-1)*(2*Q-1)+2^(m-1)=2^m*Q := by
    calc
      _ = 2^(m-1)*((2*Q-1)+1) := by rw [Nat.mul_add,Nat.mul_one]
      _ = 2^(m-1)*(2*Q) := by rw [show 2*Q-1+1=2*Q by omega]
      _ = 2^m*Q := by
        have powForm : 2^m=2^(m-1)*2 := (congrArg (fun x : Nat => 2^x)
          (show m=(m-1)+1 by omega)).trans (Nat.pow_succ _ _)
        rw [powForm,Nat.mul_assoc]
  have exp : a≤a+b-1 := by omega
  have half : 2^a≤2^(a+b-1) := Nat.pow_le_pow_right (by decide) exp
  have physical := form (a+b) (by omega)
  have reduced : 2^(a+b-1)*(2*Q-1)≤9*terminal h+3 := by omega
  have kHalf : 2^(k-1)≤2^(a+b-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have last := Nat.le_trans (Nat.mul_le_mul_right (2*Q-1) kHalf) reduced
  have remaining := form k live
  omega

/-- A physical pair of total valuation at least ten reaches the existing
under-three consumer using the original physical book. -/
theorem pairStrong {h Q a b : Nat} (bLive : 1≤b)
    (tail : Segment (terminal h) Q 2 (a+b) (3+2^a)) (strong : 10≤a+b) :
    Progress (seed h) (terminal h) := by
  obtain ⟨large,low,high,_,origin⟩ := history h
  have width := pairBound bLive tail (by decide) strong
  change 1024*Q≤9*terminal h+3+512 at width
  have bits := endpointBits tail (by decide)
  exact Or.inl (Front4bB8Weak.consumeUnderThree (by omega) (by omega) (by omega)
    bits.1 bits.2 (compose origin tail))

/-- A pair of total valuation at least eleven pays directly. -/
theorem pairDescends {h Q a b : Nat} (bLive : 1≤b)
    (tail : Segment (terminal h) Q 2 (a+b) (3+2^a)) (strong : 11≤a+b) :
    Descended (seed h) := by
  obtain ⟨large,_,high,_,origin⟩ := history h
  have width := pairBound bLive tail (by decide) strong
  change 2048*Q≤9*terminal h+3+1024 at width
  have bits := endpointBits tail (by decide)
  exact ⟨Q,_,_,_,bits.1,bits.2,by omega,compose origin tail⟩

/-- The next (2,1) regains the B8 phase after any physical pair of total
valuation eight. The comparator is the actual cut T. -/
theorem pairEightThenTwoOne {h Q Z a b : Nat} (bLive : 1≤b) (sum : a+b=8)
    (first : Segment (terminal h) Q 2 (a+b) (3+2^a)) (next : Segment Q Z 2 3 7) :
    Progress (seed h) (terminal h) := by
  obtain ⟨large,_,high,_,origin⟩ := history h
  have width := pairBound bLive first (by decide : 1≤8) (by omega : 8≤a+b)
  change 256*Q≤9*terminal h+3+128 at width
  have edge : 8*Z=9*Q+7 := next.book
  exact payOrAdmit (compose (compose origin first) next) (endpointBits next (by decide))
    (by omega) (by omega)

/-- Continue the weak (1,7,1) cut using its own book. A three recovers
the B8 phase, a four goes under three, and higher valuations descend. -/
theorem afterOneSevenOne {h U Z b : Nat} (connector : Segment (terminal h) U 3 9 271)
    (last : Segment U Z 1 b 1) (strong : 3≤b) : Progress (seed h) (terminal h) := by
  obtain ⟨large,low,high,_,origin⟩ := history h
  have entry : 512*U=27*terminal h+271 := connector.book
  have edge : 2^b*Z=3*U+1 := last.book
  have whole := compose (compose origin connector) last
  have bits := endpointBits last (by decide)
  by_cases descent : 5≤b
  · have bound := Nat.mul_le_mul_right Z (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) descent)
    change 32*Z≤2^b*Z at bound
    rw [edge] at bound
    exact Or.inl (Or.inl (Or.inl ⟨Z,_,_,_,bits.1,bits.2,by omega,whole⟩))
  by_cases landing : 4≤b
  · have bound := Nat.mul_le_mul_right Z (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) landing)
    change 16*Z≤2^b*Z at bound
    rw [edge] at bound
    exact Or.inl (Front4bB8Weak.consumeUnderThree (by omega) (by omega) (by omega)
      bits.1 bits.2 whole)
  have exactB : b=3 := by omega
  rw [exactB] at edge
  change 8*Z=3*U+1 at edge
  exact payOrAdmit whole bits (by omega) (by omega)

/-- Physical repetitions of the same low escape. -/
inductive RepeatEight : Nat → Nat → Nat → Prop where
  | nil (x : Nat) : RepeatEight x 0 x
  | push {x y z k : Nat} :
      Segment x y 9 10 19171 → RepeatEight y k z → RepeatEight x (k+1) z

def reserve (x : Nat) : Nat := 18659*x+19171

theorem repeatReserve {x y k : Nat} (run : RepeatEight x k y) :
    2^(10*k)*reserve y=3^(9*k)*reserve x := by
  induction run with
  | nil x => simp
  | @push x y z k edge _ ih =>
    have book : 1024*y=19683*x+19171 := edge.book
    have shift : 2^10*reserve y=3^9*reserve x := by
      simp only [reserve,Nat.reducePow,Nat.mul_add,Nat.reduceMul,Nat.mul_assoc]
      omega
    calc
      2^(10*(k+1))*reserve z=2^10*(2^(10*k)*reserve z) := by
        rw [show 10*(k+1)=10+10*k by omega,Nat.pow_add]; ac_rfl
      _ = 3^(9*k)*(2^10*reserve y) := by rw [ih]; ac_rfl
      _ = 3^(9*(k+1))*reserve x := by
        rw [shift,show 9*(k+1)=9*k+9 by omega,Nat.pow_add]; ac_rfl

/-- A fixed seed cannot repeat just this word forever. The bound is on
the current affine reserve, not on all other continuations. -/
theorem repeatFinite {x y k : Nat} (run : RepeatEight x k y) :
    2^(10*k)≤reserve x := by
  have book := repeatReserve run
  have divided : 2^(10*k)∣3^(9*k)*reserve x := ⟨reserve y,book.symm⟩
  have prime : Nat.gcd (2^(10*k)) (3^(9*k))=1 :=
    Nat.pow_gcd_pow_of_gcd_eq_one (by decide : Nat.gcd 2 3=1)
  have result := Nat.dvd_gcd_mul_iff_dvd_mul.mpr divided
  rw [prime,Nat.one_mul] at result
  exact Nat.le_of_dvd (by unfold reserve; omega) result

end CollatzCharacterBridge.Front4bQ6OnesEight
