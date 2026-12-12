import Q81PureHighThree

namespace CollatzCharacterBridge.Q81RechargeHighOne

open StagedCylinder (Segment compose)
open FixedSourceRun (Ones)
open A2Header (Physical physical_endpoint)

set_option maxHeartbeats 850000
set_option maxRecDepth 15000

def source (V : Nat) : Nat := (V-5)/8
def mainCost (h : Nat) : Nat := 3^(h+3)-2^(h+4)

private theorem mainCost_eq (h : Nat) :
    3*(3^h+8*(3^h-2^h))+2^(3+h)=mainCost h := by
  have pow : (2:Nat)^h≤3^h := Nat.pow_le_pow_left (by decide) h
  dsimp only [mainCost]
  simp only [Nat.pow_add,Nat.reducePow]
  omega

private theorem fromPrefix {x y k S : Nat} (path : Physical x k S y) :
    k≤S ∧ (S=k → Ones x k) := by
  induction path with
  | refl _ =>
    exact ⟨by decide,fun _ i live => by omega⟩
  | @edge x a y _ _ _ _ run fact =>
    refine ⟨run,?_⟩
    intro one i hi
    have iz : i=0 := by omega
    subst i
    have endpoint : orbit x 1=y :=
      physical_endpoint (Physical.edge (by omega) (by omega) (by omega) (by omega)
        run fact)
    change 3*x+1=2*orbit x 1
    rw [endpoint]
    simpa only [one,Nat.pow_one] using fact
  | @append x y z k S l R left right hl hr =>
    refine ⟨by omega,?_⟩
    intro all i live
    have leftRun := hl.2 (by omega : S=k)
    have rightRun := hr.2 (by omega : R=l)
    by_cases earlier : i<k
    · exact leftRun i earlier
    let r := i-k
    have ieq : i=k+r := by dsimp only [r]; omega
    have rlive : r<l := by omega
    rw [ieq,show k+r+1=k+(r+1) by omega,orbit_add,orbit_add,physical_endpoint left]
    exact rightRun r rlive

/-- After a real valuation three, the previous cut pays for any
finite one-run ending in a second valuation at least three. -/
theorem paid_after_ones {N V B Q j S C h a : Nat}
    (origin : Segment N V j S C)
    (first : Segment V B 1 3 1)
    (payable : V<8*N+5)
    (run : Ones B h)
    (last : Segment (orbit B h) Q 1 a 1) (strong : 3≤a) :
    0<source V ∧ source V%2=1 ∧ source V<N ∧
    Segment V Q (h+2) (3+h+a) (mainCost h) ∧
    Segment N Q (j+(h+2)) (S+(3+h+a)) (3^(h+2)*C+2^S*mainCost h) ∧
    Segment (source V) Q (h+2) (h+a) (A2HalfAdaptive.sourceCost h) ∧
    A2CertifiedLanding.PaidMeeting N := by
  let w := source V
  have priceBook : 8*B=3*V+1 := first.book
  have bp : 0<B := by rw [←physical_endpoint first.physical]; exact step_pos _
  have bo : B%2=1 := by rw [←physical_endpoint first.physical]; exact step_odd _
  have phase : V%16=13 := by omega
  have wEq : V=8*w+5 := by dsimp only [w,source]; omega
  have wP : 0<w := by omega
  have wO : w%2=1 := by omega
  have wN : w<N := by omega
  let auxHead := 2*w+1
  have aP : 0<auxHead := by dsimp only [auxHead]; omega
  have aO : auxHead%2=1 := by dsimp only [auxHead]; omega
  have aH : auxHead<2*N+1 := by dsimp only [auxHead]; omega
  have joinBook : 2*B=3*auxHead+1 := by dsimp only [auxHead]; omega
  have join : Segment auxHead B 1 1 1 :=
    A2SecondSwitchWordCompiler.compile_word [1] aP aO bp bo
      (by simp [A2SecondSwitchWordCompiler.ValWord]) joinBook
  have aligns (i : Nat) : orbit auxHead (1+i)=orbit B i := by
    rw [orbit_add,physical_endpoint join.physical]
  have synced : Ones auxHead (h+1) := by
    intro i hi
    cases i with
    | zero =>
      change 3*auxHead+1=2*orbit auxHead 1
      rw [physical_endpoint join.physical]
      exact join.book.symm
    | succ i =>
      rw [show i+1=1+i by omega,aligns i,show 1+i+1=1+(i+1) by omega,aligns (i+1)]
      exact run i (by omega)
  have fresh : orbit auxHead (h+2)=Q := by
    rw [show h+2=1+(h+1) by omega,aligns]
    change orbit B (h+1)=Q
    rw [orbit_add]
    exact physical_endpoint last.physical
  have rupture : 3*orbit auxHead (h+1)+1=2^a*orbit auxHead (h+2) := by
    rw [show h+1=1+h by omega,aligns h,fresh]
    exact last.book.symm
  obtain ⟨_,_,_,_,aux⟩ := A2HalfAdaptive.local_capture N auxHead h a
    aP aO aH synced strong rupture
  have half : A2HalfAdaptive.half auxHead=source V := by dsimp only [A2HalfAdaptive.half,auxHead,w]; omega
  rw [half,fresh] at aux
  have base := A2HalfAdaptive.ones_segment B h bp bo run
  have chain := compose (compose first base) last
  have main : Segment V Q (h+2) (3+h+a) (mainCost h) := by
    rw [show 1+h+1=h+2 by omega] at chain
    simpa only [Nat.pow_one,Nat.mul_one,Nat.reducePow,mainCost_eq] using chain
  have hist := compose origin main
  have qP : 0<Q := by rw [←physical_endpoint last.physical]; exact step_pos _
  have qO : Q%2=1 := by rw [←physical_endpoint last.physical]; exact step_odd _
  exact ⟨wP,wO,wN,main,hist,aux,⟨source V,Q,_,_,_,_,_,_,wP,wO,wN,qP,qO,hist,aux⟩⟩

/-- Any finite continuation of ones beyond an earlier pure connector
is consumed here when the real rupture is strong and the earlier
cut is in the extended eighth-source window. -/
theorem pure_then_ones {N V U Q j S C h a : Nat}
    (origin : Segment N V j S C)
    (hop : Q81PureHighThree.Hop N V U)
    (payable : V<8*N+5) (run : Ones U h)
    (last : Segment (orbit U h) Q 1 a 1) (strong : 3≤a) :
    A2CertifiedLanding.PaidMeeting N := by
  obtain ⟨_,_,B,first,within|within⟩ := hop
  · have prior := (fromPrefix within.physical).2 rfl
    have sync : Ones B (2+h) := by
      intro i hi
      by_cases earlier : i<2
      · exact prior i earlier
      · let m := i-2
        have eq : i=2+m := by dsimp only [m]; omega
        have live : m<h := by omega
        rw [eq,show 2+m+1=2+(m+1) by omega,orbit_add,orbit_add,physical_endpoint within.physical]
        exact run m live
    have shifted : Segment (orbit B (2+h)) Q 1 a 1 := by
      rw [orbit_add,physical_endpoint within.physical]
      exact last
    exact (paid_after_ones origin first payable sync shifted strong).2.2.2.2.2.2
  · have prior := (fromPrefix within.physical).2 rfl
    have sync : Ones B (3+h) := by
      intro i hi
      by_cases earlier : i<3
      · exact prior i earlier
      · let m := i-3
        have eq : i=3+m := by dsimp only [m]; omega
        have live : m<h := by omega
        rw [eq,show 3+m+1=3+(m+1) by omega,orbit_add,orbit_add,physical_endpoint within.physical]
        exact run m live
    have shifted : Segment (orbit B (3+h)) Q 1 a 1 := by
      rw [orbit_add,physical_endpoint within.physical]
      exact last
    exact (paid_after_ones origin first payable sync shifted strong).2.2.2.2.2.2

def weakMainCost (h : Nat) : Nat := 3^(h+5)+2000*2^h
def weakSourceCost (h : Nat) : Nat := 3^(h+4)+250*2^h

private theorem weakCosts (h : Nat) :
    27*(3^h+8*(3^h-2^h))+2^(3+h)*277=weakMainCost h ∧
    81*(3^h-2^h)+2^h*331=weakSourceCost h := by
  have pow : (2:Nat)^h≤3^h := Nat.pow_le_pow_left (by decide) h
  simp only [weakMainCost,weakSourceCost,Nat.pow_add,Nat.reducePow]
  omega

private theorem alignedOnes {B w h : Nat} (bond : B=3*w+2) (bo : B%2=1)
    (wp : 0<w) (wo : w%2=1) (run : Ones B h) :
    Ones w h ∧ orbit B h=3*orbit w h+2 := by
  induction h with
  | zero =>
    exact ⟨fun i live => by omega,bond⟩
  | succ h ih =>
    obtain ⟨pre,rel⟩ := ih (fun i hi => run i (by omega))
    let S := orbit w h
    let T := (3*S+1)/2
    have sp : 0<S := orbit_pos _ wp _
    have so : S%2=1 := orbit_odd _ wo _
    have balance : 2*T=3*S+1 := by dsimp only [T]; omega
    have main : 2*orbit B (h+1)=3*orbit B h+1 := (run h (by omega)).symm
    have relate : orbit B (h+1)=3*T+2 := by omega
    have highOdd : orbit B (h+1)%2=1 := orbit_odd _ bo _
    have to : T%2=1 := by omega
    have tp : 0<T := by omega
    have step : Segment S T 1 1 1 :=
      A2SecondSwitchWordCompiler.compile_word [1] sp so tp to
        (by simp [A2SecondSwitchWordCompiler.ValWord]) balance
    have term : orbit w (h+1)=T := by rw [orbit_add]; exact physical_endpoint step.physical
    refine ⟨?_,by rw [term]; exact relate⟩
    intro i hi
    by_cases earlier : i<h
    · exact pre i earlier
    rw [show i=h by omega,term]
    exact balance.symm

/-- The same eighth-priced source also pays after a weak two, provided
the physical connector continues with a six and the actual next return. -/
theorem paid_after_two_six {N V B P R Q j S C h b : Nat}
    (origin : Segment N V j S C)
    (first : Segment V B 1 3 1)
    (payable : V<8*N+5)
    (run : Ones B h)
    (dose : Segment (orbit B h) P 1 2 1)
    (six : Segment P R 1 6 1)
    (last : Segment R Q 1 b 1) :
    0<source V ∧ source V%2=1 ∧ source V<N ∧
    Segment V Q (h+4) (h+11+b) (weakMainCost h) ∧
    Segment N Q (j+(h+4)) (S+(h+11+b)) (3^(h+4)*C+2^S*weakMainCost h) ∧
    Segment (source V) Q (h+4) (h+8+b) (weakSourceCost h) ∧
    A2CertifiedLanding.PaidMeeting N := by
  let w := source V
  have priceBook : 8*B=3*V+1 := first.book
  have bp : 0<B := by rw [←physical_endpoint first.physical]; exact step_pos _
  have bo : B%2=1 := by rw [←physical_endpoint first.physical]; exact step_odd _
  have phase : V%16=13 := by omega
  have wEq : V=8*w+5 := by dsimp only [w,source]; omega
  have wP : 0<w := by omega
  have wO : w%2=1 := by omega
  have wN : w<N := by omega
  obtain ⟨srcOnes,bond⟩ := alignedOnes (w:=w) (h:=h) (by omega) bo wP wO run
  let F := orbit w h
  have fp : 0<F := orbit_pos _ wP _
  have fo : F%2=1 := orbit_odd _ wO _
  have qp : 0<Q := by rw [←physical_endpoint last.physical]; exact step_pos _
  have qo : Q%2=1 := by rw [←physical_endpoint last.physical]; exact step_odd _
  have weakTail : Segment (orbit B h) Q 3 (8+b) 277 := compose (compose dose six) last
  have goalBook : 2^(8+b)*Q=81*F+331 := by
    have original : 2^(8+b)*Q=27*orbit B h+277 := weakTail.book
    change orbit B h=3*F+2 at bond
    rw [bond] at original
    omega
  have digits : A2SecondSwitchWordCompiler.ValWord [4,1,1,b+2] := by
    simp [A2SecondSwitchWordCompiler.ValWord]
  have sum : A2SecondSwitchWordCompiler.total [4,1,1,b+2]=8+b := by
    simp only [A2SecondSwitchWordCompiler.total]
    omega
  have sub : Segment F Q 4 (8+b) 331 := by
    simpa only [sum,show [4,1,1,b+2].length=4 by rfl,
      show A2SecondSwitchWordCompiler.cost [4,1,1,b+2]=331 by rfl] using
      A2SecondSwitchWordCompiler.compile_word [4,1,1,b+2] fp fo qp qo digits
        (by rw [sum]; exact goalBook)
  have fbase := A2HalfAdaptive.ones_segment w h wP wO srcOnes
  have src : Segment w Q (h+4) (h+8+b) (weakSourceCost h) := by
    have raw := compose fbase sub
    rw [show h+(8+b)=h+8+b by omega] at raw
    simpa only [Nat.reducePow,(weakCosts h).2] using raw
  have base := A2HalfAdaptive.ones_segment B h bp bo run
  have main : Segment V Q (h+4) (h+11+b) (weakMainCost h) := by
    have raw := compose (compose first base) weakTail
    rw [show 1+h+3=h+4 by omega,show 3+h+(8+b)=h+11+b by omega] at raw
    simpa only [Nat.reducePow,Nat.mul_one,(weakCosts h).1] using raw
  have hist := compose origin main
  exact ⟨wP,wO,wN,main,hist,src,⟨source V,Q,_,_,_,_,_,_,wP,wO,wN,qp,qo,hist,src⟩⟩

end CollatzCharacterBridge.Q81RechargeHighOne
