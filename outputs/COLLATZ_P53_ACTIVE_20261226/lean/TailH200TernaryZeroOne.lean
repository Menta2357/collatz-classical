import TailH200JointTernary
namespace TailH200TernaryZeroOne
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank weights522 NewDown)
open Rest28Triple (Get)
open TailBudget (Slack)
open TailH200JointTernary (root0)
set_option maxHeartbeats 1500000
def last : Prog := ⟨400851,3538944⟩
private theorem paid (p : Prog) (w outer : Nat)
    (ok : Q19Exact.checkLeaf p) (sep : Q19Exact.separate p)
    (off : Q19Exact.neq p 167 ∧ Q19Exact.neq p 1021)
    (gate : JointGate92V7Last22Guard.AvoidGate p.a p.d)
    (wt : AutoRank.high weights522 p.a p.d=1)
    (size : 2*p.at w+1≤36865*(2*root0.at w+1))
    (s : Slack 36865 outer (root0.at w)) (get : Get outer)
    (hx : Converges ((xp p).at w)) : Converges ((yp p).at w) := by
  have H := AutoRank.upper weights522 p.a p.d w
  rw [wt] at H
  have wi : newRank (p.at w)≤2*p.at w+1 := by
    unfold newRank AutoRank.rank
    simpa only [Prog.at,Nat.one_mul] using Nat.mul_le_mul_right (2*p.at w+1) H
  have wr : 2*root0.at w+1≤newRank (root0.at w) := by
    have H := Nat.mul_le_mul_right (2*root0.at w+1)
      (AutoRank.baseBound (fun g => decide (root0.at w%g.m=g.r)) weights522)
    simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H
  have price := Nat.le_trans wi (Nat.le_trans size (Nat.mul_le_mul_left 36865 wr))
  have t := Q19Exact.payExact ok sep (TailBudget.payDetour 36865 outer (root0.at w) (p.at w) s price)
    ⟨Q19Exact.notPhase w off.1, Q19Exact.notPhase w off.2⟩ gate get
  rw [xp_at] at hx
  rw [yp_at]
  exact t hx
theorem zeroOne (w outer : Nat) (s : Slack 36865 outer (root0.at w))
    (get : Get outer) (hlast : Transfer (last.at w)) : Transfer (root0.at w) := by
  intro hx
  have h0 : Converges ((xp root0).at w) := by rw [xp_at];exact hx
  have h1 := shift_meet ⟨37580,331776⟩ 1 ⟨400853,3538944⟩ 6 (by decide +kernel) w h0
  have h2 := paid ⟨133617,1179648⟩ w outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by dsimp [root0,Prog.at];omega) s get h1
  have h3 := shift_meet ⟨3607679,31850496⟩ 6 ⟨41093729,362797056⟩ 0 (by decide +kernel) w h2
  have h4 := shift_meet ⟨41093729,362797056⟩ 0 ⟨1385349041,12230590464⟩ 13 (by decide +kernel) w h3
  have h5 := paid ⟨461783013,4076863488⟩ w outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by dsimp [root0,Prog.at];omega) s get h4
  have h6 := shift_meet ⟨12468141371,110075314176⟩ 13 ⟨173168627,1528823808⟩ 10 (by decide +kernel) w h5
  have h7 := paid ⟨57722875,509607936⟩ w outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by dsimp [root0,Prog.at];omega) s get h6
  have h8 := shift_meet ⟨1558517645,13759414272⟩ 10 ⟨13697909,120932352⟩ 0 (by decide +kernel) w h7
  have h9 := shift_meet ⟨13697909,120932352⟩ 1 ⟨1803839,15925248⟩ 6 (by decide +kernel) w h8
  have h10 := paid ⟨601279,5308416⟩ w outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by dsimp [root0,Prog.at];omega) s get h9
  have h11 := shift_meet ⟨16234553,143327232⟩ 14 ⟨901919,7962624⟩ 13 (by decide +kernel) w h10
  have h12 := paid ⟨300639,2654208⟩ w outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by dsimp [root0,Prog.at];omega) s get h11
  have h13 := shift_meet ⟨8117273,71663616⟩ 6 ⟨13697900,120932352⟩ 2 (by decide +kernel) w h12
  have h14 := shift_meet ⟨13697900,120932352⟩ 0 ⟨4810235,42467328⟩ 8 (by decide +kernel) w h13
  have h15 := paid ⟨1603411,14155776⟩ w outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by dsimp [root0,Prog.at];omega) s get h14
  have h16 := shift_meet ⟨43292117,382205952⟩ 11 ⟨14430677,127401984⟩ 11 (by decide +kernel) w h15
  have h17 := paid ⟨4810225,42467328⟩ w outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by dsimp [root0,Prog.at];omega) s get h16
  have h18 := shift_meet ⟨129876095,1146617856⟩ 9 ⟨115445417,1019215872⟩ 12 (by decide +kernel) w h17
  have h19 := paid ⟨38481805,339738624⟩ w outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by dsimp [root0,Prog.at];omega) s get h18
  have h20 := shift_meet ⟨1039008755,9172942848⟩ 12 ⟨1039008755,9172942848⟩ 12 (by decide +kernel) w h19
  have h21 := paid ⟨346336251,3057647616⟩ w outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by dsimp [root0,Prog.at];omega) s get h20
  have h22 := shift_meet ⟨9351078797,82556485632⟩ 12 ⟨230890817,2038431744⟩ 13 (by decide +kernel) w h21
  have h23 := paid ⟨76963605,679477248⟩ w outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by dsimp [root0,Prog.at];omega) s get h22
  have h24 := shift_meet ⟨2078017355,18345885696⟩ 13 ⟨43292027,382205952⟩ 9 (by decide +kernel) w h23
  have h25 := paid ⟨14430675,127401984⟩ w outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by dsimp [root0,Prog.at];omega) s get h24
  have h26 := shift_meet ⟨389628245,3439853568⟩ 9 ⟨1202555,10616832⟩ 7 (by decide +kernel) w h25
  have tx : Converges ((xp last).at w) := h26
  rw [xp_at] at tx
  have h27 : Converges ((yp last).at w) := by rw [yp_at]; exact hlast tx
  have h28 := shift_meet ⟨10822997,95551488⟩ 7 ⟨2705744,23887872⟩ 5 (by decide +kernel) w h27
  have h29 := shift_meet ⟨2705744,23887872⟩ 15 ⟨338222,2985984⟩ 12 (by decide +kernel) w h28
  have target : Converges ((yp root0).at w) := h29
  rwa [yp_at] at target
theorem lastPrice (w : Nat) : newRank (last.at w)≤33*newRank (root0.at w) := by
  have H := AutoRank.upper weights522 last.a last.d w
  rw [show AutoRank.high weights522 last.a last.d=1 by decide +kernel] at H
  have wi : newRank (last.at w)≤2*last.at w+1 := by
    unfold newRank AutoRank.rank
    simpa only [Prog.at,Nat.one_mul] using Nat.mul_le_mul_right (2*last.at w+1) H
  have wr : 2*root0.at w+1≤newRank (root0.at w) := by
    have H := Nat.mul_le_mul_right (2*root0.at w+1)
      (AutoRank.baseBound (fun g => decide (root0.at w%g.m=g.r)) weights522)
    simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H
  have sz : 2*last.at w+1≤33*(2*root0.at w+1) := by dsimp [last,root0,Prog.at];omega
  exact Nat.le_trans wi (Nat.le_trans sz (Nat.mul_le_mul_left 33 wr))
end TailH200TernaryZeroOne
