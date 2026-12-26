import TailH200P8Admission
namespace TailH200P6P8Common
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank weights522 NewDown)
open TailBudget (Slack)
open Rest28Triple (Get)
open TailH200JointBypass (p6 p8)
set_option maxHeartbeats 1500000
def i6 (v : Nat) := 253653+746496*v
def p : Prog := ⟨253653,746496⟩
abbrev i8 := TailH200P8CleanV2.i
abbrev m := TailH200P8CleanV2.m
theorem ok : Q19Exact.checkLeaf p := by decide +kernel
theorem sep : Q19Exact.separate p := by decide +kernel
theorem gate : JointGate92V7Last22Guard.AvoidGate p.a p.d := by decide +kernel
theorem off (v : Nat) : p.at v%2048≠167 ∧ p.at v%2048≠1021 :=
  ⟨Q19Exact.notPhase v (by decide +kernel),Q19Exact.notPhase v (by decide +kernel)⟩

theorem physical (v : Nat) :
    orbit (27*p6.at v+20) 15=27*i6 v+20 ∧
    3*i6 v+2=27*i8 v+20 := by
  constructor
  · have e := meet_sound ⟨2770575050,8153726976⟩ 15 ⟨6848651,20155392⟩ 0 (by decide +kernel) v
    dsimp only [Prog.at] at e
    rw [show 27*p6.at v+20=2770575050+8153726976*v by dsimp [p6,Prog.at];omega,
        show 27*i6 v+20=6848651+20155392*v by unfold i6;omega]
    exact e
  · unfold i6 i8 TailH200P8CleanV2.i
    omega

private theorem price (B outer v : Nat) (hb : 0<B)
    (s : Slack B outer (p6.at v)) :
    NewDown outer (p.at v) ∧ NewDown outer (TailH200P8Admission.p.at v) := by
  have H6 := AutoRank.upper weights522 253653 746496 v
  have O6 : AutoRank.high weights522 253653 746496=1 := by decide +kernel
  rw [O6] at H6
  have W6 : newRank (p.at v)≤2*i6 v+1 := by
    unfold newRank AutoRank.rank p i6 Prog.at
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2*(253653+746496*v)+1) H6
  have H8 := AutoRank.upper weights522 28183 82944 v
  have O8 : AutoRank.high weights522 28183 82944=1 := by decide +kernel
  rw [O8] at H8
  have W8 : newRank (TailH200P8Admission.p.at v)≤2*i8 v+1 := by
    unfold newRank AutoRank.rank TailH200P8Admission.p i8 TailH200P8CleanV2.i Prog.at
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2*(28183+82944*v)+1) H8
  have low : 2*p6.at v+1≤newRank (p6.at v) := by
    have H := Nat.mul_le_mul_right (2*p6.at v+1)
      (AutoRank.baseBound (fun g => decide (p6.at v%g.m=g.r)) weights522)
    simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H
  have h : 4096*newRank (p6.at v)<729*newRank outer := by
    unfold Slack at s
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (newRank (p6.at v)) (by omega)) s
  constructor
  · unfold NewDown
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096
      (Nat.le_trans W6 (Nat.le_trans (by dsimp [p6,Prog.at,i6];omega) low))) h
  · unfold NewDown
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096
      (Nat.le_trans W8 (Nat.le_trans (by dsimp [p6,Prog.at,i8,TailH200P8CleanV2.i];omega) low))) h

theorem both (B outer v : Nat) (hb : 0<B) (s : Slack B outer (p6.at v))
    (get : Get outer) (hm : Converges (m v)) :
    Transfer (p6.at v) ∧ Transfer (p8.at v) := by
  obtain ⟨d6,d8⟩ := price B outer v hb s
  have t6 : Transfer (i6 v) := Q19Exact.payExact ok sep d6 (off v) gate get
  have t8 : Transfer (i8 v) := Q19Exact.payExact TailH200P8Admission.ok
    TailH200P8Admission.sep d8 (TailH200P8Admission.off v) TailH200P8Admission.gate get
  have c := (converges_shift (m v) 1).mpr hm
  rw [(TailH200P8CleanV2.physical v).2] at c
  have y8 := t8 c
  change Converges (27*i8 v+20) at y8
  have x6 : Converges (3*i6 v+2) := by rwa [ (physical v).2]
  have y6 := t6 x6
  change Converges (27*i6 v+20) at y6
  rw [←(physical v).1] at y6
  rw [←(TailH200P8CleanV2.physical v).1] at y8
  exact ⟨fun _ => (converges_shift (27*p6.at v+20) 15).mp y6,
         fun _ => (converges_shift (27*p8.at v+20) 14).mp y8⟩

theorem fallbackPrice (v j : Nat) (h : j<171*(m v+1)) :
    newRank j≤2^33*newRank (p6.at v) := by
  have wj : newRank j≤2^36*(2*j+1) := by
    unfold newRank AutoRank.rank
    exact Nat.mul_le_mul_right (2*j+1) (TailSlack512.weightBound j)
  have wp : 2*p6.at v+1≤newRank (p6.at v) := by
    have H := Nat.mul_le_mul_right (2*p6.at v+1)
      (AutoRank.baseBound (fun g => decide (p6.at v%g.m=g.r)) weights522)
    simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H
  have bound : 8*(2*j+1)≤2*p6.at v+1 := by dsimp [m,TailH200P8CleanV2.m,p6,Prog.at] at *;omega
  have scaled := Nat.mul_le_mul_left (2^33) bound
  rw [←Nat.mul_assoc,show (2:Nat)^33*8=2^36 by decide] at scaled
  exact Nat.le_trans wj (Nat.le_trans scaled (Nat.mul_le_mul_left _ wp))

theorem commonReduced (B outer v : Nat) (hb : 0<B) (s : Slack (B*2^33) outer (p6.at v))
    (get : Get outer) (bad : ¬Transfer (p6.at v) ∨ ¬Transfer (p8.at v)) :
    ∃ j, Slack B outer j ∧ ¬Transfer j := by
  have nm : ¬Converges (m v) := by
    intro hm
    have pair := both (B*2^33) outer v (Nat.mul_pos hb (by decide)) s get hm
    rcases bad with bad|bad
    · exact bad pair.1
    · exact bad pair.2
  obtain ⟨j,hj,bj⟩ := TailRankCounterexample.failedTransfer (m v)
    (by unfold m TailH200P8CleanV2.m;omega) nm
  refine ⟨j,?_,bj⟩
  unfold Slack at *
  exact Nat.lt_of_le_of_lt (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (4096*B) (fallbackPrice v j hj)) s
end TailH200P6P8Common
