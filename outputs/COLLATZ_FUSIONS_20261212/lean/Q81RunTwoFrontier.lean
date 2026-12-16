import B8ExactBalance
import Front4bQ81C7Next

namespace CollatzCharacterBridge.Q81RunTwoFrontier

open StagedCylinder (Segment compose)
open TwosCompression (Twos)
open A2LongDosePhysicalWordBridge (twos_segment_of_word)
open Front4bB8Weak (Outcome consumeUnderThree)

set_option maxHeartbeats 1000000

private theorem next (z : Nat) (positive : 0<z) (odd : z%2=1) :
    ∃ a, 1≤a ∧ Segment z (step z) 1 a 1 := by
  obtain ⟨a,live,factor⟩ := P5R3S5.actual_step_factor z odd
  exact ⟨a,live,P5R3S5.step_segment z a positive odd live factor⟩

private theorem afterHead (z i : Nat) : orbit z (i+1)=orbit (step z) i := by
  rw [show i+1=1+i by omega,orbit_add]
  rfl

/-- Above one, the maximal physical run of twos has a finite exit. -/
theorem firstOther (z : Nat) (large : 1<z) (odd : z%2=1) :
    ∃ d a, Twos z d ∧ 1≤a ∧ a≠2 ∧
      Segment (orbit z d) (step (orbit z d)) 1 a 1 := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    obtain ⟨a,live,edge⟩ := next z (by omega) odd
    by_cases two : a=2
    · subst a
      have eq : 4*step z=3*z+1 := edge.book
      have lower : step z<z := by omega
      have high : 1<step z := by omega
      obtain ⟨d,b,run,blive,other,last⟩ := ih (step z) lower high (step_odd z)
      refine ⟨d+1,b,?_,blive,other,?_⟩
      · intro i bound
        cases i with
        | zero =>
          change 3*z+1=4*step z
          exact eq.symm
        | succ i =>
          rw [afterHead z i,afterHead z (i+1)]
          exact run i (by omega)
      · rw [afterHead z d]
        exact last
    · exact ⟨0,a,fun i hi => by omega,live,two,edge⟩

private theorem doseMono {z d k : Nat} (run : Twos z d) (h : k≤d) :
    orbit z d≤orbit z k := by
  induction d with
  | zero =>
    have zero : k=0 := by omega
    rw [zero]
    exact Nat.le_refl _
  | succ d ih =>
    by_cases last : k=d+1
    · rw [last]
      exact Nat.le_refl _
    · have step := run d (by omega)
      have weak : orbit z (d+1)≤orbit z d := by omega
      have prev := ih (fun i hi => run i (by omega)) (by omega)
      exact Nat.le_trans weak prev

private theorem scaledStep {x y a b : Nat} (edge : Segment x y 1 a 1) (bound : b≤a) :
    2^b*y≤3*x+1 := by
  have book : 2^a*y=3*x+1 := edge.book
  rw [←book]
  exact Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) bound)

def preCost (d : Nat) : Nat := 3^d*19+16*(4^d-3^d)
def oneCost (d : Nat) : Nat := 3*preCost d+2^(4+2*d)
def postOneCost (d : Nat) : Nat := 3*oneCost d+2^(5+2*d)

/-- A strict physical cut retains the connector and its composition from N.
The terminal is either consumed or readmitted in B8 below the current rank. -/
def Progress (N X j S B : Nat) : Prop :=
  ∃ Q k R C, Segment X Q k R C ∧
    Segment N Q (j+k) (S+R) (3^k*B+2^S*C) ∧
    B8ExactBalance.covers X k R C ∧ Q<X ∧
    (Outcome N X ∨ (Front4bB8Debt.Admitted N Q ∧ Q-N<X-N))

/-- The remaining short runs have an exact weak exit and an exact next edge. -/
def ShortRemainder (N X Z j S B : Nat) : Prop :=
  ∃ d b Q, d≤3 ∧ 1≤b ∧ b≤2 ∧ Twos Z d ∧
    Segment (orbit Z d) (step (orbit Z d)) 1 1 1 ∧
    Segment (step (orbit Z d)) Q 1 b 1 ∧
    Segment X Q (5+d) (5+2*d+b) (postOneCost d) ∧
    Segment N Q (j+(5+d)) (S+(5+2*d+b)) (3^(5+d)*B+2^S*postOneCost d)

private theorem beforeExit {X Z d : Nat} (prefixBook : Segment X Z 3 4 19)
    (run : Twos Z d) (live : 0<Z) (odd : Z%2=1) :
    Segment X (orbit Z d) (3+d) (4+2*d) (preCost d) :=
  compose prefixBook (twos_segment_of_word live odd run)

private theorem beforeSecond {X Z d : Nat}
    (pre : Segment X (orbit Z d) (3+d) (4+2*d) (preCost d))
    (one : Segment (orbit Z d) (step (orbit Z d)) 1 1 1) :
    Segment X (step (orbit Z d)) (4+d) (5+2*d) (oneCost d) := by
  have raw := compose pre one
  rw [show 3+d+1=4+d by omega,show 4+2*d+1=5+2*d by omega] at raw
  simpa only [oneCost,Nat.pow_one,Nat.mul_one] using raw

private theorem afterSecond {X Z d b Q : Nat}
    (pre : Segment X (step (orbit Z d)) (4+d) (5+2*d) (oneCost d))
    (last : Segment (step (orbit Z d)) Q 1 b 1) :
    Segment X Q (5+d) (5+2*d+b) (postOneCost d) := by
  have raw := compose pre last
  rw [show 4+d+1=5+d by omega] at raw
  simpa only [postOneCost,Nat.pow_one,Nat.mul_one] using raw

private theorem initialStrongPays {N X Z A Y : Nat} (large : 2048≤N)
    (height : 6*X<7*N) (first : 16*Z=27*X+19) (aLeZ : A≤Z)
    (bound : 8*Y≤3*A+1) : Y<N := by omega

private theorem afterFourPays {X Z A F Y : Nat} (large : 2048≤X)
    (first : 16*Z=27*X+19) (boundA : A≤F)
    (dose : 256*F=81*Z+175) (exit : 2*Y=3*A+1) : Y<X := by omega

private theorem afterOneStrongPays {X Z A Y Q : Nat} (large : 2048≤X)
    (first : 16*Z=27*X+19) (aLeZ : A≤Z) (exit : 2*Y=3*A+1)
    (bound : 8*Q≤3*Y+1) : Q<X := by omega

theorem classify {N X Z j S B : Nat} (large : 2048≤N) (above : N<X)
    (height : 6*X<7*N) (origin : Segment N X j S B)
    (prefixBook : Segment X Z 3 4 19) :
    Progress N X j S B ∨ ShortRemainder N X Z j S B := by
  have first : 16*Z=27*X+19 := prefixBook.book
  have xLarge : 2048≤X := Nat.le_trans large (Nat.le_of_lt above)
  have zLarge : 1<Z := by omega
  have zOdd : Z%2=1 := by
    rw [←A2Header.physical_endpoint prefixBook.physical]
    exact step_odd _
  obtain ⟨d,a,run,live,other,edge⟩ := firstOther Z zLarge zOdd
  let A := orbit Z d
  let Y := step A
  have pre := beforeExit (X:=X) (Z:=Z) (d:=d) prefixBook run (by omega) zOdd
  have aLeZ : A≤Z := doseMono (k:=0) run (by omega)
  by_cases strong : 3≤a
  · have bound : 8*Y≤3*A+1 := scaledStep edge strong
    have low : Y<N := initialStrongPays large height first aLeZ bound
    have tail := compose pre edge
    have full := compose origin tail
    have below : Y<X := Nat.lt_trans low above
    have margin := (B8ExactBalance.covers_iff tail).2 below
    exact Or.inl ⟨Y,_,_,_,tail,full,margin,below,Or.inl (Or.inl (Or.inl
      ⟨Y,_,_,_,step_pos A,step_odd A,low,full⟩))⟩
  have aOne : a=1 := by omega
  subst a
  have yBook : 2*Y=3*A+1 := edge.book
  have tail := beforeSecond (X:=X) (Z:=Z) (d:=d) pre edge
  by_cases long : 4≤d
  · have boundA : A≤orbit Z 4 := doseMono run long
    have dose : 256*orbit Z 4=81*Z+175 :=
      A2LongDosePhysicalWordBridge.twos_ledger_of_word
        (fun i hi => run i (by omega) : Twos Z 4)
    have below : Y<X := afterFourPays xLarge first boundA dose yBook
    have phaseA : A%3=1 := by
      have e := run (d-1) (by omega)
      rw [show d-1+1=d by omega] at e
      change 3*orbit Z (d-1)+1=4*A at e
      clear pre run edge tail dose
      omega
    have phaseY : Y%9=2 := by omega
    have full := compose origin tail
    have margin := (B8ExactBalance.covers_iff tail).2 below
    by_cases descent : Y<N
    · exact Or.inl ⟨Y,_,_,_,tail,full,margin,below,Or.inl (Or.inl (Or.inl
        ⟨Y,_,_,_,step_pos A,step_odd A,descent,full⟩))⟩
    · have ge : N≤Y := Nat.le_of_not_gt descent
      have wideX : X<8*N := by omega
      have wideY : Y<8*N := Nat.lt_trans below wideX
      have rank : Y-N<X-N := Nat.sub_lt_sub_right ge below
      have admit : Front4bB8Debt.Admitted N Y := ⟨ge,wideY,step_odd A,phaseY⟩
      exact Or.inl ⟨Y,_,_,_,tail,full,margin,below,Or.inr ⟨admit,rank⟩⟩
  obtain ⟨b,blive,last⟩ := next Y (step_pos A) (step_odd A)
  let Q := step Y
  have more := afterSecond (X:=X) (Z:=Z) (d:=d) (b:=b) (Q:=Q) tail last
  have all := compose origin more
  have consume (below : Q<X) : Progress N X j S B :=
    ⟨Q,_,_,_,more,all,(B8ExactBalance.covers_iff more).2 below,below,Or.inl
      (consumeUnderThree (by omega) below (by omega) (step_pos Y) (step_odd Y) all)⟩
  by_cases strongB : 3≤b
  · have bound : 8*Q≤3*Y+1 := scaledStep last strongB
    exact Or.inl (consume (afterOneStrongPays xLarge first aLeZ yBook bound))
  have smallD : d≤3 := by omega
  have smallB : b≤2 := by omega
  have leftover : ShortRemainder N X Z j S B :=
    ⟨d,b,Q,smallD,blive,smallB,run,edge,last,more,all⟩
  exact Or.inr leftover

/-- In the short fixed-run subrow the actual word is (1,1,2) for even h. -/
theorem firstThree170 (h : Nat) (even : h%2=0) :
    ∃ Z, Segment (Front4bQ81C7Next.X (4*h)) Z 3 4 19 := by
  let t := 4*h
  let X := Front4bQ81C7Next.X t
  have phase : X%32=7 := by
    rw [show X=Front4bQ81C7Next.X t by rfl,Front4bQ81C7Next.xAffine t]
    dsimp only [t]
    omega
  let Z := (27*X+19)/16
  have book : 16*Z=27*X+19 := by dsimp only [Z]; omega
  change ∃ U, Segment X U 3 4 19
  exact ⟨Z,A2SecondSwitchWordCompiler.compile_word [1,1,2] (by omega) (by omega)
    (by omega) (by omega) (by simp [A2SecondSwitchWordCompiler.ValWord]) book⟩

theorem runTwo170 (h : Nat) (even : h%2=0) :
    let t := 4*h
    let N := Front4bRowC7.seed t
    let X := Front4bQ81C7Next.X t
    Progress N X 67 106 Front4bQ81C7Next.B67 ∨
      ∃ Z, Segment X Z 3 4 19 ∧ ShortRemainder N X Z 67 106 Front4bQ81C7Next.B67 := by
  dsimp only
  obtain ⟨Z,pre⟩ := firstThree170 h even
  obtain ⟨floor,above,height,_,origin⟩ := Front4bQ81C7Next.pivotHistory (4*h)
  rcases classify floor above height origin pre with good|left
  · exact Or.inl good
  · exact Or.inr ⟨Z,pre,left⟩

end CollatzCharacterBridge.Q81RunTwoFrontier
