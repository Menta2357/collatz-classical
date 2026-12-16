import Front4bRowC7
import A2SecondSwitchWordCompiler

namespace CollatzCharacterBridge.Q81C7HalfTransport

open StagedCylinder (Segment compose)
open A2SecondSwitchWordCompiler (ValWord total cost compile_word)
open A2CertifiedLanding (PaidMeeting)
open P5R3S5 (actual_step_factor)

set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

private theorem prefixBooks {N X k q : Nat} (hq : 0<q)
    (start : X+1=2^(k+1+1)*q) (height : X<2*N+1) :
    let w := (X-1)/2
    let A := 3^k*q
    0<w ∧ w%2=1 ∧ w<N ∧
      Segment X (6*A-1) (k+1) (k+1) (3^(k+1)-2^(k+1)) ∧
      Segment w (2*A-1) k k (3^k-2^k) := by
  dsimp only
  have two : 2^(k+1+1)*q=2*(2^(k+1)*q) := by rw [Nat.pow_succ]; ac_rfl
  have even : 2^(k+1)*q=2*(2^k*q) := by rw [Nat.pow_succ]; ac_rfl
  have reserve : 0<2^k*q := Nat.mul_pos (Nat.pow_pos (by decide)) hq
  have ternary : 2*3^(k+1)*q=6*(3^k*q) := by
    rw [Nat.pow_succ]
    change 2*(3^k*3)*q=(2*3)*(3^k*q)
    ac_rfl
  have xEq : X=2^(k+1+1)*q-1 := by omega
  have wEq : (X-1)/2=2^(k+1)*q-1 := by omega
  obtain ⟨ox,rx⟩ := FixedSourceRun.ones_prefix (k+1) q hq
  obtain ⟨ow,rw⟩ := FixedSourceRun.ones_prefix k q hq
  rw [←xEq,ternary] at ox
  rw [←xEq] at rx
  rw [←wEq] at ow rw
  rw [Nat.mul_assoc] at ow
  have hx := A2HalfAdaptive.ones_segment X (k+1) (by omega) (by omega) rx
  have hw := A2HalfAdaptive.ones_segment ((X-1)/2) k (by omega) (by omega) rw
  rw [ox] at hx
  rw [ow] at hw
  exact ⟨by omega,by omega,by omega,hx,hw⟩

private theorem suffixFour {A : Nat} (phase : (3*A)%256=185) :
    ∃ Q b, 1≤b ∧ 0<Q ∧ Q%2=1 ∧
      Segment (6*A-1) Q 3 (8+b) 277 ∧
      Segment (2*A-1) Q 4 (8+b) 331 := by
  let U := (3*A-1)/8
  let R := (9*U+1)/16
  have hU : 3*A=8*U+1 ∧ U%32=23 := by dsimp only [U]; omega
  have hR : 9*U+1=16*R ∧ R%2=1 := by dsimp only [R]; omega
  obtain ⟨b,hb,exactB⟩ := actual_step_factor R hR.2
  let Q := step R
  change 3*R+1=2^b*Q at exactB
  have scaled : 2^(8+b)*Q=256*(3*R+1) := by
    rw [Nat.pow_add,Nat.mul_assoc,←exactB]
  have original : 2^(8+b)*Q=27*(6*A-1)+277 := by omega
  have source : 2^(8+b)*Q=81*(2*A-1)+331 := by omega
  refine ⟨Q,b,hb,step_pos R,step_odd R,?_,?_⟩
  · have valid : ValWord [2,6,b] := by simp [ValWord,hb]
    have sum : total [2,6,b]=8+b := by simp only [total]; omega
    simpa only [sum,show cost [2,6,b]=277 by rfl,show [2,6,b].length=3 by rfl] using
      compile_word [2,6,b] (by omega : 0<6*A-1) (by omega) (step_pos R) (step_odd R)
        valid (by rw [sum]; exact original)
  · have valid : ValWord [4,1,1,b+2] := by simp [ValWord,hb]
    have sum : total [4,1,1,b+2]=8+b := by simp only [total]; omega
    simpa only [sum,show cost [4,1,1,b+2]=331 by rfl,show [4,1,1,b+2].length=4 by rfl] using
      compile_word [4,1,1,b+2] (by omega : 0<2*A-1) (by omega) (step_pos R) (step_odd R)
        valid (by rw [sum]; exact source)

private theorem suffixThree {A : Nat} (phase : (3*A)%512=237) :
    ∃ Q b, 1≤b ∧ 0<Q ∧ Q%2=1 ∧
      Segment (6*A-1) Q 4 (9+b) 599 ∧
      Segment (2*A-1) Q 5 (9+b) 761 := by
  let U := (3*A-1)/4
  let R := (27*U+7)/64
  have hU : 3*A=4*U+1 ∧ U%128=59 := by dsimp only [U]; omega
  have hR : 27*U+7=64*R ∧ R%2=1 := by dsimp only [R]; omega
  obtain ⟨b,hb,exactB⟩ := actual_step_factor R hR.2
  let Q := step R
  change 3*R+1=2^b*Q at exactB
  have scaled : 2^(9+b)*Q=512*(3*R+1) := by
    rw [Nat.pow_add,Nat.mul_assoc,←exactB]
  have original : 2^(9+b)*Q=81*(6*A-1)+599 := by omega
  have source : 2^(9+b)*Q=243*(2*A-1)+761 := by omega
  refine ⟨Q,b,hb,step_pos R,step_odd R,?_,?_⟩
  · have valid : ValWord [2,1,6,b] := by simp [ValWord,hb]
    have sum : total [2,1,6,b]=9+b := by simp only [total]; omega
    simpa only [sum,show cost [2,1,6,b]=599 by rfl,show [2,1,6,b].length=4 by rfl] using
      compile_word [2,1,6,b] (by omega : 0<6*A-1) (by omega) (step_pos R) (step_odd R)
        valid (by rw [sum]; exact original)
  · have valid : ValWord [3,1,2,1,b+2] := by simp [ValWord,hb]
    have sum : total [3,1,2,1,b+2]=9+b := by simp only [total]; omega
    simpa only [sum,show cost [3,1,2,1,b+2]=761 by rfl,show [3,1,2,1,b+2].length=5 by rfl] using
      compile_word [3,1,2,1,b+2] (by omega : 0<2*A-1) (by omega) (step_pos R) (step_odd R)
        valid (by rw [sum]; exact source)

private theorem closeAdd (k r c d : Nat) (balance : d=c+3^r) :
    3^r*(3^k-2^k)+2^k*d=3^(k+r)+c*2^k := by
  have powers : (2:Nat)^k≤3^k := Nat.pow_le_pow_left (by decide) k
  have identity := congrArg (fun x : Nat => 3^r*x) (Nat.sub_add_cancel powers)
  dsimp only at identity
  rw [Nat.mul_add] at identity
  rw [balance,Nat.mul_add,Nat.pow_add,Nat.mul_comm (3^k),Nat.mul_comm c, Nat.mul_comm (2^k) (3^r)]
  omega

/-- Here the original tail after the ones is (2,6,b), and the half-source
tail is (4,1,1,b+2). The terminal and b are the physical ones. -/
theorem historyFour {N X j S B k q : Nat} (history : Segment N X j S B)
    (height : X<2*N+1) (start : X+1=2^(k+1+1)*q)
    (phase : (3^(k+1)*q)%256=185) :
    let w := (X-1)/2
    0<w ∧ w%2=1 ∧ w<N ∧ ∃ Q b, 1≤b ∧ 0<Q ∧ Q%2=1 ∧
      Segment N Q (j+(k+4)) (S+(k+9+b))
        (3^(k+4)*B+2^S*(3^(k+4)+250*2^(k+1))) ∧
      Segment w Q (k+4) (k+8+b) (3^(k+4)+250*2^k) := by
  have shift : 3^(k+1)*q=3*(3^k*q) := by rw [Nat.pow_succ]; ac_rfl
  rw [shift] at phase
  have qpos : 0<q := by
    cases q with
    | zero => simp at phase
    | succ q => exact Nat.succ_pos q
  obtain ⟨wp,wo,wl,xp,sp⟩ := prefixBooks qpos start height
  obtain ⟨Q,b,hb,Qp,Qo,xTail,sTail⟩ := suffixFour phase
  have ox := compose xp xTail
  have sw := compose sp sTail
  rw [closeAdd (k+1) 3 250 277 (by decide),show k+1+(8+b)=k+9+b by omega] at ox
  rw [closeAdd k 4 250 331 (by decide),show k+(8+b)=k+8+b by omega] at sw
  exact ⟨wp,wo,wl,Q,b,hb,Qp,Qo,compose history ox,sw⟩

/-- The extra weak one after the first rupture is included. The next
valuation six is forced by the stated congruence. -/
theorem historyThree {N X j S B k q : Nat} (history : Segment N X j S B)
    (height : X<2*N+1) (start : X+1=2^(k+1+1)*q)
    (phase : (3^(k+1)*q)%512=237) :
    let w := (X-1)/2
    0<w ∧ w%2=1 ∧ w<N ∧ ∃ Q b, 1≤b ∧ 0<Q ∧ Q%2=1 ∧
      Segment N Q (j+(k+5)) (S+(k+10+b))
        (3^(k+5)*B+2^S*(3^(k+5)+518*2^(k+1))) ∧
      Segment w Q (k+5) (k+9+b) (3^(k+5)+518*2^k) := by
  have shift : 3^(k+1)*q=3*(3^k*q) := by rw [Nat.pow_succ]; ac_rfl
  rw [shift] at phase
  have qpos : 0<q := by
    cases q with
    | zero => simp at phase
    | succ q => exact Nat.succ_pos q
  obtain ⟨wp,wo,wl,xp,sp⟩ := prefixBooks qpos start height
  obtain ⟨Q,b,hb,Qp,Qo,xTail,sTail⟩ := suffixThree phase
  have ox := compose xp xTail
  have sw := compose sp sTail
  rw [closeAdd (k+1) 4 518 599 (by decide),show k+1+(9+b)=k+10+b by omega] at ox
  rw [closeAdd k 5 518 761 (by decide),show k+(9+b)=k+9+b by omega] at sw
  exact ⟨wp,wo,wl,Q,b,hb,Qp,Qo,compose history ox,sw⟩

private theorem crossedHeight (t : Nat) :
    Front4bRowC7.crossedPoint t<2*Front4bRowC7.seed t+1 := by
  unfold Front4bRowC7.seed
  rw [Front4bRowEven.originalSeedFormula]
  change 247580920999470859436225352609703+370837852591591348343047701642348*t<
    2*(1156359581173680383779426258047+
      1267650600228229401496703205376*(170+256*t))+1
  omega

/-- A source below the original seed pays the row on either stated
cofactor progression. The start of the variable run is the crossed pivot. -/
theorem paidC7 (t k q : Nat)
    (start : Front4bRowC7.crossedPoint t+1=2^(k+1+1)*q)
    (phase : (3^(k+1)*q)%256=185 ∨ (3^(k+1)*q)%512=237) :
    PaidMeeting (Front4bRowC7.seed t) := by
  have history := (Front4bRowC7.firstC7 t).2.2.2.2
  rcases phase with phase | phase
  · obtain ⟨wp,wo,wl,Q,b,_,Qp,Qo,ox,sw⟩ :=
      historyFour history (crossedHeight t) start phase
    exact ⟨_,Q,_,_,_,_,_,_,wp,wo,wl,Qp,Qo,ox,sw⟩
  · obtain ⟨wp,wo,wl,Q,b,_,Qp,Qo,ox,sw⟩ :=
      historyThree history (crossedHeight t) start phase
    exact ⟨_,Q,_,_,_,_,_,_,wp,wo,wl,Qp,Qo,ox,sw⟩

/-- A concrete Q81 row instance with twelve initial ones and the
additional weak one, included as an independent guard check. -/
theorem witnessTwelve : PaidMeeting (Front4bRowC7.seed 694178) := by
  let q := (Front4bRowC7.crossedPoint 694178+1)/8192
  exact paidC7 (t:=694178) (k:=11) (q:=q) (by decide) (by decide)

end CollatzCharacterBridge.Q81C7HalfTransport
