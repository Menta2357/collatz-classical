import R370YArmAdaptiveRegionCount
import R370XArmShortOddRun
namespace R370YArmTernaryDiscount
open CollatzCharacterBridge.CoberturaInverted R370GlobalLeastHard R370RegionNineSixteenths
open CollatzCharacterBridge.R370RegionNineSixteenthsShort (oddRun_endpoint)
open TerrasClock (orbit shortcut oddCount orbit_succ orbit_add shortcut_even shortcut_odd)
set_option maxHeartbeats 1500000

theorem inverseRegion (i z p t u : Nat) (zp : z+1=3^t*u)
    (pp : p+1=2^t*u) (pos : 0<p) (price : 9*(p+1)≤16*i)
    (sm : ∀j<i,¬Hard j) : Converges z := by
  have ep : orbit p t+1=3^t*u := oddRun_endpoint pp
  have join : orbit p t=z := by omega
  have c := regionNineSixteenths i sm p pos price
  have c' := (converges_shift p t).mpr c
  rwa [join] at c'

theorem yInverse (i h p t u : Nat) (zp : orbit (Y i) h+1=3^t*u)
    (pp : p+1=2^t*u) (pos : 0<p) (price : 9*(p+1)≤16*i)
    (sm : ∀j<i,¬Hard j) : Converges (Y i) := by
  exact (converges_shift (Y i) h).mp (inverseRegion i _ p t u zp pp pos price sm)

theorem discount (i h p t u : Nat) (big : 36≤i) (scale : 2^h≤i)
    (zp : orbit (Y i) h+1=3^t*u) (pp : p+1=2^t*u) (pos : 0<p)
    (price : 16*3^oddCount (Y i) h*2^t≤2^h*3^t)
    (sm : ∀j<i,¬Hard j) : Converges (Y i) := by
  let z := orbit (Y i) h
  have r := R370YArmAdaptiveRegionCount.rounded (Y i) h
  have cap : 3*Y i+2^h≤84*i := by unfold Y;omega
  have a := Nat.mul_le_mul_left (3^oddCount (Y i) h) cap
  have b := Nat.mul_le_mul_right (84*i) price
  have c := Nat.mul_lt_mul_of_pos_right (r.trans_le a) (by positivity : 0<2^t)
  have d : 4*z*2^t*2^h < 7*i*3^t*2^h := by
    dsimp [z]
    nlinarith only [c,b]
  have e : 4*z*2^t < 7*i*3^t := Nat.lt_of_mul_lt_mul_right d
  have le : 2^t≤3^t := Nat.pow_le_pow_left (by decide) t
  have eq : (p+1)*3^t=(z+1)*2^t := by rw [pp];change 2^t*u*3^t=(orbit (Y i) h+1)*2^t;rw [zp];ring
  have f : (4*(p+1))*3^t<(7*i+4)*3^t := by nlinarith only [e,le,eq]
  have g : 4*(p+1)<7*i+4 := Nat.lt_of_mul_lt_mul_right f
  exact yInverse i h p t u zp pp pos (by omega) sm

theorem family0 (v : Nat) (vp : 1≤v) (sm : ∀j<32*v,¬Hard j) : ¬Hard (32*v) := by
  have e : orbit (Y (32*v)) 5=2+81*v := by
    have e0 : Y (32*v)=20+864*v := by unfold Y;omega
    rw [e0]
    change shortcut (shortcut (shortcut (shortcut (shortcut (20+864*v)))))=_
    have f1 : shortcut (20+864*v)=10+432*v := by have a:=shortcut_even (x:=20+864*v) (by omega);omega
    have f2 : shortcut (10+432*v)=5+216*v := by have a:=shortcut_even (x:=10+432*v) (by omega);omega
    have f3 : shortcut (5+216*v)=8+324*v := by have a:=shortcut_odd (x:=5+216*v) (by omega);omega
    have f4 : shortcut (8+324*v)=4+162*v := by have a:=shortcut_even (x:=8+324*v) (by omega);omega
    have f5 : shortcut (4+162*v)=2+81*v := by have a:=shortcut_even (x:=4+162*v) (by omega);omega
    rw [f1,f2,f3,f4,f5]
  have y := yInverse (32*v) 5 (1+54*v) 1 (1+27*v) (by rw [e];norm_num;omega) (by norm_num;omega) (by omega) (by omega) sm
  exact R370RegionNineSixteenthsYOnly.arms_exclude _ (R370XArmShortOddRun.shortGuard _ (by omega) (by omega) sm) y

theorem family19 (v : Nat) (vp : 1≤v) (sm : ∀j<19+32*v,¬Hard j) : ¬Hard (19+32*v) := by
  have e : orbit (Y (19+32*v)) 5=50+81*v := by
    have e0 : Y (19+32*v)=533+864*v := by unfold Y;omega
    rw [e0]
    change shortcut (shortcut (shortcut (shortcut (shortcut (533+864*v)))))=_
    have f1 : shortcut (533+864*v)=800+1296*v := by have a:=shortcut_odd (x:=533+864*v) (by omega);omega
    have f2 : shortcut (800+1296*v)=400+648*v := by have a:=shortcut_even (x:=800+1296*v) (by omega);omega
    have f3 : shortcut (400+648*v)=200+324*v := by have a:=shortcut_even (x:=400+648*v) (by omega);omega
    have f4 : shortcut (200+324*v)=100+162*v := by have a:=shortcut_even (x:=200+324*v) (by omega);omega
    have f5 : shortcut (100+162*v)=50+81*v := by have a:=shortcut_even (x:=100+162*v) (by omega);omega
    rw [f1,f2,f3,f4,f5]
  have y := yInverse (19+32*v) 5 (33+54*v) 1 (17+27*v) (by rw [e];norm_num;omega) (by norm_num;omega) (by omega) (by omega) sm
  exact R370RegionNineSixteenthsYOnly.arms_exclude _ (R370XArmShortOddRun.shortGuard _ (by omega) (by omega) sm) y
end R370YArmTernaryDiscount
