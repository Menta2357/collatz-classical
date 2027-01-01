import R370YArmTernaryDiscount
namespace R370MersenneSecondAnchor
open CollatzCharacterBridge.CoberturaInverted R370GlobalLeastHard R370RegionNineSixteenths
open CollatzCharacterBridge.R370RegionNineSixteenthsShort (oddRun_endpoint)
open TerrasClock (orbit shortcut oddCount orbit_succ orbit_add shortcut_even shortcut_odd)
set_option maxHeartbeats 1500000

theorem xConverges (i m : Nat) (hm : 1≤m) (entry : 9*i+7=2^m) : Converges (X i) := by
  obtain ⟨a,rfl⟩ : ∃a,m=a+1 := ⟨m-1,by omega⟩
  rw [pow_succ] at entry
  have odd : X i%2=1 := by unfold X;omega
  have f : shortcut (X i)=2^a := by have f:=shortcut_odd (x:=X i) odd;unfold X at f ⊢;omega
  refine ⟨1+a,?_⟩
  rw [orbit_add]
  change orbit (shortcut (X i)) a=1
  rw [f]
  simpa using R370XArmDyadicPredecessor.evenRun a 1

theorem pStep (i m : Nat) (entry : 9*i+7=2^m) :
    shortcut (2^(m+1)-1)=Y i := by
  rw [pow_succ]
  have o : (2^m*2-1)%2=1 := by omega
  have f := shortcut_odd (x:=2^m*2-1) o
  unfold Y
  omega

theorem seed (i m k b t u n : Nat) (entry : 9*i+7=2^m)
    (div : 2*(2^(m+1)-1)+1=3^t*u)
    (eq : n+1=2^t*u) (yk : Y k=2^b*n) (lt : k<i)
    (xc : Converges (X k)) (sm : ∀j<i,¬Hard j) : Converges (Y i) := by
  let p:=2^(m+1)-1
  have e : orbit n t=2*p := by have v:=oddRun_endpoint eq;change 2*p+1=3^t*u at div;omega
  have s : shortcut (2*p)=p := by have a:=shortcut_even (x:=2*p) (by omega);omega
  have pe : shortcut p=Y i := pStep i m entry
  have run := R370XArmDyadicPredecessor.evenRun b n
  rw [←yk] at run
  have join : orbit (Y k) (b+t+2)=Y i := by
    rw [orbit_add,orbit_add,run,e]
    change shortcut (shortcut (2*p))=_
    rw [s,pe]
  exact R370YArmLowerSource.linked i k (b+t+2) lt join sm xc

theorem firstClass (i m : Nat) (hm : 28≤m) (phase : m%54=28)
    (entry : 9*i+7=2^m) (sm : ∀j<i,¬Hard j) : ¬Hard i := by
  have ex : m=28+54*(m/54) := by omega
  have r : 2^m%81=79 := by
    rw [ex,pow_add,pow_mul,Nat.mul_mod]
    have h : (2^54 : Nat)%81=1 := by decide
    have h2 : ((2^54)^ (m/54))%81=1 := by
      rw [Nat.pow_mod,h,one_pow]
      decide
    rw [h2]
    decide
  let k := (8*2^m-65)/81
  have ke : 81*k+65=8*2^m := by dsimp [k];omega
  have ki : k<i := by omega
  have kp : 2≤k := by
    have low : 2^28≤2^m := Nat.pow_le_pow_right (by decide) hm
    norm_num at low
    omega
  have dp : 2^m=16*2^(m-4) := by
    rw [show 16=(2:Nat)^4 by decide,←pow_add]
    congr 1
    omega
  have guard : (k+1)%128≠0 := by
    rw [dp] at ke
    omega
  have xk' : Converges (X k) := R370XArmShortOddRun.shortGuard k kp guard (fun j hj => sm j (hj.trans ki))
  let p:=2^(m+1)-1
  have p' : p=2*2^m-1 := by dsimp [p];rw [pow_succ,Nat.mul_comm]
  have Yodd : Y k%2=1 := by unfold Y;omega
  have f : shortcut (Y k)=2*p := by
    have a:=shortcut_odd (x:=Y k) Yodd
    unfold Y at a ⊢
    omega
  have g : shortcut (2*p)=p := by have a:=shortcut_even (x:=2*p) (by omega);omega
  have pe : shortcut p=Y i := pStep i m entry
  have join : orbit (Y k) 3=Y i := by change shortcut (shortcut (shortcut (Y k)))=_;rw [f,g,pe]
  have yc := R370YArmLowerSource.linked i k 3 ki join sm xk'
  exact R370RegionNineSixteenthsYOnly.arms_exclude i (xConverges i m (by omega) entry) yc
end R370MersenneSecondAnchor
