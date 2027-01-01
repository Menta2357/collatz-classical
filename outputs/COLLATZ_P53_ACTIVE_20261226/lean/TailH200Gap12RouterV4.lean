import TailH200Gap12FrontierV2
namespace TailH200Gap12RouterV4
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open TailH200Common27Minus7V2 (Port evenA evenClass)
open TailH200Gap12FrontierV2 (origin lower upperSource slope t0)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
-- Eight exact physical selectors. Row pair always (target, known source).
def high (r : Nat) : Prog :=
  match r with
  | 0 => ⟨2308,531441⟩
  | 1 => ⟨22913,177147⟩
  | 2 => ⟨45056,177147⟩
  | 3 => ⟨201599,531441⟩
  | 4 => ⟨804086,1594323⟩
  | 5 => ⟨37162,59049⟩
  | 6 => ⟨400889,531441⟩
  | _ => ⟨155773,177147⟩
def low (r : Nat) : Prog :=
  match r with
  | 0 => ⟨6884,1594323⟩
  | 1 => ⟨7636,59049⟩
  | 2 => ⟨135155,531441⟩
  | 3 => ⟨67195,177147⟩
  | 4 => ⟨268015,531441⟩
  | 5 => ⟨111482,177147⟩
  | 6 => ⟨133625,177147⟩
  | _ => ⟨467306,531441⟩
theorem rows (r w : Nat) (hr : r<8) :
    orbit (lower (8*w+r)) 3=(high r).at w ∧
    orbit (upperSource (8*w+r)) 3=(low r).at w := by
  have E : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by omega
  rcases E with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have L := meet_sound ⟨2051,472392⟩ 3 ⟨2308,531441⟩ 0 (by decide +kernel) w
    have H := meet_sound ⟨2039,472392⟩ 3 ⟨6884,1594323⟩ 0 (by decide +kernel) w
    dsimp only [Prog.at] at L H
    constructor
    · rw [show lower (8*w+0)=2051+472392*w by unfold lower;omega]
      exact L
    · rw [show upperSource (8*w+0)=2039+472392*w by unfold upperSource;omega]
      exact H
  · have L := meet_sound ⟨61100,472392⟩ 3 ⟨22913,177147⟩ 0 (by decide +kernel) w
    have H := meet_sound ⟨61088,472392⟩ 3 ⟨7636,59049⟩ 0 (by decide +kernel) w
    dsimp only [Prog.at] at L H
    constructor
    · rw [show lower (8*w+1)=61100+472392*w by unfold lower;omega]
      exact L
    · rw [show upperSource (8*w+1)=61088+472392*w by unfold upperSource;omega]
      exact H
  · have L := meet_sound ⟨120149,472392⟩ 3 ⟨45056,177147⟩ 0 (by decide +kernel) w
    have H := meet_sound ⟨120137,472392⟩ 3 ⟨135155,531441⟩ 0 (by decide +kernel) w
    dsimp only [Prog.at] at L H
    constructor
    · rw [show lower (8*w+2)=120149+472392*w by unfold lower;omega]
      exact L
    · rw [show upperSource (8*w+2)=120137+472392*w by unfold upperSource;omega]
      exact H
  · have L := meet_sound ⟨179198,472392⟩ 3 ⟨201599,531441⟩ 0 (by decide +kernel) w
    have H := meet_sound ⟨179186,472392⟩ 3 ⟨67195,177147⟩ 0 (by decide +kernel) w
    dsimp only [Prog.at] at L H
    constructor
    · rw [show lower (8*w+3)=179198+472392*w by unfold lower;omega]
      exact L
    · rw [show upperSource (8*w+3)=179186+472392*w by unfold upperSource;omega]
      exact H
  · have L := meet_sound ⟨238247,472392⟩ 3 ⟨804086,1594323⟩ 0 (by decide +kernel) w
    have H := meet_sound ⟨238235,472392⟩ 3 ⟨268015,531441⟩ 0 (by decide +kernel) w
    dsimp only [Prog.at] at L H
    constructor
    · rw [show lower (8*w+4)=238247+472392*w by unfold lower;omega]
      exact L
    · rw [show upperSource (8*w+4)=238235+472392*w by unfold upperSource;omega]
      exact H
  · have L := meet_sound ⟨297296,472392⟩ 3 ⟨37162,59049⟩ 0 (by decide +kernel) w
    have H := meet_sound ⟨297284,472392⟩ 3 ⟨111482,177147⟩ 0 (by decide +kernel) w
    dsimp only [Prog.at] at L H
    constructor
    · rw [show lower (8*w+5)=297296+472392*w by unfold lower;omega]
      exact L
    · rw [show upperSource (8*w+5)=297284+472392*w by unfold upperSource;omega]
      exact H
  · have L := meet_sound ⟨356345,472392⟩ 3 ⟨400889,531441⟩ 0 (by decide +kernel) w
    have H := meet_sound ⟨356333,472392⟩ 3 ⟨133625,177147⟩ 0 (by decide +kernel) w
    dsimp only [Prog.at] at L H
    constructor
    · rw [show lower (8*w+6)=356345+472392*w by unfold lower;omega]
      exact L
    · rw [show upperSource (8*w+6)=356333+472392*w by unfold upperSource;omega]
      exact H
  · have L := meet_sound ⟨415394,472392⟩ 3 ⟨155773,177147⟩ 0 (by decide +kernel) w
    have H := meet_sound ⟨415382,472392⟩ 3 ⟨467306,531441⟩ 0 (by decide +kernel) w
    dsimp only [Prog.at] at L H
    constructor
    · rw [show lower (8*w+7)=415394+472392*w by unfold lower;omega]
      exact L
    · rw [show upperSource (8*w+7)=415382+472392*w by unfold upperSource;omega]
      exact H
theorem rowPort (r w : Nat) (hr : r<8) : Port (origin (8*w+r)) ↔
    (Converges ((low r).at w) → Converges ((high r).at w)) := by
  obtain ⟨L,R⟩ := rows r w hr
  have x := converges_shift (lower (8*w+r)) 3
  have y := converges_shift (upperSource (8*w+r)) 3
  rw [L] at x
  rw [R] at y
  exact (TailH200Gap12FrontierV2.portGap12 _).trans
    ⟨fun h c => x.mpr (h (y.mp c)),fun h c => x.mp (h (y.mpr c))⟩
-- Explicit new direct terminal in the 3u−4 branch, compatible with mod9=4.
theorem direct (w : Nat) : Port (origin (2709+4608*w)) := by
  have h := shift_meet ⟨599195090,1019215872⟩ 22 ⟨22192411,37748736⟩ 22 (by decide +kernel) w
  dsimp only [Prog.at] at h
  unfold Port
  rw [show 27*origin (2709+4608*w)-7=599195090+1019215872*w by unfold origin;omega,
      show origin (2709+4608*w)=22192411+37748736*w by unfold origin;omega]
  exact h

def zbase (h : Nat) := evenA h (t0 h)/8192
def z (h t : Nat) := evenA h (t0 h+8192*t)/8192
theorem zStride (h t : Nat) : z h t=zbase h+slope h*t := by
  have E := TailH200Gap12FrontierV2.affineEven h (t0 h+8192*t)
  have H := TailH200Gap12FrontierV2.affineEven h (t0 h)
  rw [Nat.mul_add,show slope h*(8192*t)=8192*(slope h*t) by ac_rfl] at E
  have K : evenA h (t0 h+8192*t)=evenA h (t0 h)+8192*(slope h*t) := by omega
  unfold z zbase
  rw [K]
  omega
theorem zOrigin (h t : Nat) : evenA h (t0 h+8192*t)=origin (z h t) := by
  have H := TailH200Gap12FrontierV2.sourceMod h t
  unfold origin z
  omega
private theorem divLocal (n : Nat) (H : (283+8192*n)%9=4) : n%9=0 := by omega
theorem zDiv (h t : Nat) : z h t%9=0 := by
  have H := evenClass h (t0 h+8192*t)
  rw [zOrigin] at H
  exact divLocal _ H

def vbase (h : Nat) := zbase h/9
def vslope (h : Nat) := 3^h*59049
private theorem nineDiv (n : Nat) (H : n%9=0) : n=9*(n/9) := by omega
private theorem baseDivFrom (n : Nat) (m1 : n%8192=283) (m2 : n%9=4) :
    n/8192=9*(n/8192/9) := by
  have E : n=283+8192*(n/8192) := by omega
  have K : (283+8192*(n/8192))%9=4 := congrArg (fun n => n%9) E |>.symm.trans m2
  exact nineDiv _ (divLocal _ K)
private theorem zbaseDiv (h : Nat) : zbase h=9*vbase h := by
  have H := TailH200Gap12FrontierV2.sourceMod h 0
  rw [Nat.mul_zero,Nat.add_zero] at H
  exact baseDivFrom (evenA h (t0 h)) H (evenClass h (t0 h))
private theorem vSlopeEq (h t : Nat) : slope h*t=9*(vslope h*t) := by
  unfold slope vslope
  calc
    _ = 3^h*(9*59049)*t := rfl
    _ = _ := by ac_rfl
theorem vStride (h t : Nat) : z h t=9*(vbase h+vslope h*t) :=
  calc
    _ = zbase h+slope h*t := zStride h t
    _ = 9*vbase h+slope h*t := congrArg (fun n => n+slope h*t) (zbaseDiv h)
    _ = 9*vbase h+9*(vslope h*t) := congrArg (fun n => 9*vbase h+n) (vSlopeEq h t)
    _ = _ := (Nat.mul_add _ _ _).symm

def inv512 (h : Nat) := 171^h*171^10
private theorem powInv (h : Nat) : (3^h*171^h)%512=1 := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [Nat.pow_succ,Nat.pow_succ,show 3^h*3*(171^h*171)=(3^h*171^h)*(3*171) by ac_rfl,Nat.mul_mod,ih]
theorem vslopeInv (h : Nat) : (vslope h*inv512 h)%512=1 := by
  unfold vslope inv512
  rw [show 3^h*59049*(171^h*171^10)=(3^h*171^h)*(59049*171^10) by ac_rfl,Nat.mul_mod,powInv]
def secondBias (h : Nat) := 512+301-(vbase h%512)
def t1 (h : Nat) := (secondBias h*inv512 h)%512
private theorem modBias (r : Nat) (hr : r<512) : (r+((512+301-r)%512))%512=301 := by omega
theorem finalMod (h t : Nat) : (vbase h+vslope h*(t1 h+512*t))%512=301 := by
  rw [Nat.mul_add,← Nat.add_assoc,show vslope h*(512*t)=512*(vslope h*t) by ac_rfl,Nat.add_mul_mod_self_left]
  have H : (vslope h*t1 h)%512=secondBias h%512 := by
    unfold t1
    rw [Nat.mul_mod_mod,show vslope h*(secondBias h*inv512 h)=secondBias h*(vslope h*inv512 h) by ac_rfl,
       Nat.mul_mod,vslopeInv]
    simp
  rw [Nat.add_mod,H]
  exact modBias _ (Nat.mod_lt _ (by decide))
def finalParam (h t : Nat) := t0 h+8192*(t1 h+512*t)
theorem finalZ (h t : Nat) : ∃ w, evenA h (finalParam h t)=origin (2709+4608*w) := by
  let v := vbase h+vslope h*(t1 h+512*t)
  have hm : v%512=301 := finalMod h t
  have ev : v=301+512*(v/512) := by omega
  have e : z h (t1 h+512*t)=2709+4608*(v/512) := by
    rw [vStride]
    change 9*v=2709+4608*(v/512)
    omega
  refine ⟨v/512,?_⟩
  unfold finalParam
  rw [zOrigin,e]

theorem directEveryHeight (h t : Nat) :
    Transfer (TailH200TernaryZeroOne.last.at (2*TailH200ZeroCRTV2.J h 14 (finalParam h t))) := by
  obtain ⟨w,H⟩ := finalZ h t
  apply (TailH200Common27Minus7V2.complementPort h (finalParam h t)).mpr
  rw [H]
  exact direct w
end TailH200Gap12RouterV4
