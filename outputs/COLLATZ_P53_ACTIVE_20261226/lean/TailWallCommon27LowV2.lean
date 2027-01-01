import TailWallCommon27Minus7V2
namespace TailWallCommon27LowV2
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank weights522)
open TailWallCommon27Minus7V2 (A root liftZ j)
open TailH200Gap12ForwardEvenV2 (Forward5 Forward4 Forward2)
open TailH200Common27Minus7V2 (Port)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def target (k d : Nat) := 3^k*d

theorem toFour (w k d : Nat) (hd : 0<d) (od : d%2=1)
    (eq : 3819+59049*j w=2^k*d) :
    Port (A (liftZ w)) ↔ Forward4 (target k d/2) := by
  obtain ⟨dm,_⟩ := TailH200Gap12CheapCutV3.divided (j w) k d eq
  have E := TailH200Gap12RouterV4.rowPort 1 (2*j w) (by decide)
  have e : 8*(2*j w)+1=1+16*j w := by omega
  rw [e] at E
  have P : Port (A (liftZ w)) ↔ Forward5 (2*(3818+59049*j w)) := by
    rw [TailWallCommon27Minus7V2.represented]
    change Port (TailH200Gap12FrontierV2.origin (1+16*j w)) ↔ _
    apply E.trans
    unfold Forward5
    change (Converges (7636+59049*(2*j w))→Converges (22913+177147*(2*j w))) ↔ _
    rw [show 7636+59049*(2*j w)=2*(3818+59049*j w) by omega,
      show 22913+177147*(2*j w)=3*(2*(3818+59049*j w))+5 by omega]
  have vv : 3818+59049*j w=2^k*d-1 := by omega
  have odd : target k d%2=1 := by unfold target;rw [Nat.mul_mod,od,Nat.pow_mod];simp
  have q : target k d-1=2*(target k d/2) := by omega
  have O := TailH200Gap12ForwardEvenV2.oddRun k d hd
  change TailH200Gap12ForwardEvenV2.Forward8 (2^k*d-1) ↔
    TailH200Gap12ForwardEvenV2.Forward8 (target k d-1) at O
  rw [P,TailH200Gap12ForwardEvenV2.even5,vv,O,q,TailH200Gap12ForwardEvenV2.half8]

theorem twelve (w k d : Nat) (hd : 0<d) (od : d%2=1)
    (eq : 3819+59049*j w=2^k*d) (mod4 : target k d%4=1) :
    target k d=12*(target k d/12)+9 ∧
      (Port (A (liftZ w)) ↔ Transfer (target k d/12)) := by
  obtain ⟨dm,_⟩ := TailH200Gap12CheapCutV3.divided (j w) k d eq
  have m3 : target k d%3=0 := by unfold target;rw [Nat.mul_mod,dm,Nat.mul_zero,Nat.zero_mod]
  let i := target k d/12
  have tEq : target k d=12*i+9 := by unfold i;omega
  have Q : target k d/2=2*(3*i+2) := by omega
  refine ⟨tEq,?_⟩
  rw [toFour w k d hd od eq,Q,TailH200Gap12ForwardEvenV2.fourEven]
  unfold Forward2
  change (Converges (3*i+2)→Converges (9*(3*i+2)+2)) ↔ _
  rw [show 9*(3*i+2)+2=27*i+20 by omega]
  rfl

theorem four (w k d : Nat) (hd : 0<d) (od : d%2=1)
    (eq : 3819+59049*j w=2^k*d) (mod4 : target k d%4=3) :
    target k d=4*(target k d/4)+3 ∧
      (Port (A (liftZ w)) ↔ Transfer (target k d/4)) := by
  let i := target k d/4
  have tEq : target k d=4*i+3 := by unfold i;omega
  have Q : target k d/2=2*i+1 := by omega
  refine ⟨tEq,?_⟩
  rw [toFour w k d hd od eq,Q,TailH200Gap12ForwardEvenV2.fourOdd]
  unfold Forward2
  rw [show 9*(3*i+2)+2=27*i+20 by omega]
  rfl

theorem outerBound (w k d : Nat) (eq : 3819+59049*j w=2^k*d) :
    3400*(2^k*d)≤root (liftZ w) := by
  have H := TailWallCommon27Minus7V2.size (liftZ w)
  rw [TailWallCommon27Minus7V2.represented] at H
  have K : 2*(3819+59049*j w)≤TailH200Gap12CheapCutV3.a0 (j w) := by
    unfold TailH200Gap12CheapCutV3.a0 TailH200Gap12FrontierV2.origin
    omega
  rw [eq] at K
  exact Nat.le_trans (show 3400*(2^k*d)≤1700*TailH200Gap12CheapCutV3.a0 (j w) by omega) H

theorem weighted (w k d i b c : Nat) (_hb : 0<b) (bc : b<2*c)
    (eq : 3819+59049*j w=2^k*d) (T : target k d=b*i+c)
    (cost : AutoRank.wt weights522 i*3^k≤3400*b*2^k) :
    newRank i<newRank (root (liftZ w)) := by
  let W := AutoRank.wt weights522 i
  have wp : 0<W := AutoRank.baseBound _ _
  have B : W*target k d≤b*root (liftZ w) := by
    have H := Nat.mul_le_mul_right d cost
    change W*3^k*d≤3400*b*2^k*d at H
    have E : W*3^k*d=W*target k d := by unfold target;rw [Nat.mul_assoc]
    have F : 3400*b*2^k*d=b*(3400*(2^k*d)) := by ac_rfl
    rw [E,F] at H
    exact Nat.le_trans H (Nat.mul_le_mul_left b (outerBound w k d eq))
  have C : b*(2*i+1)<2*target k d := by
    rw [T,Nat.mul_add,Nat.mul_one,show b*(2*i)=2*(b*i) by ac_rfl,Nat.mul_add]
    omega
  have D := Nat.mul_lt_mul_of_pos_left C wp
  have E : W*(b*(2*i+1))=b*(newRank i) := by unfold W newRank AutoRank.rank;ac_rfl
  have F : W*(2*target k d)=2*(W*target k d) := by ac_rfl
  rw [E,F] at D
  have G := Nat.lt_of_lt_of_le D (Nat.mul_le_mul_left 2 B)
  rw [show 2*(b*root (liftZ w))=b*(2*root (liftZ w)) by ac_rfl] at G
  have L := Nat.lt_of_mul_lt_mul_left G
  exact Nat.lt_of_lt_of_le L (Nat.le_trans (by omega) (TailWallCommon27Minus7V2.raw _))

theorem evenWt (i : Nat) (h : i%2=0) : AutoRank.wt weights522 i≤1 := by
  have H := TailWallMod3GapR0.rawEven i h
  unfold newRank AutoRank.rank at H
  exact Nat.le_of_mul_le_mul_right (by simpa only [Nat.one_mul] using H) (by omega)

private theorem powerBound (k K C : Nat) (hk : k≤K) (H : 3^K≤C*2^K) : 3^k≤C*2^k := by
  obtain ⟨r,e⟩ : ∃ r,K=k+r := ⟨K-k,by omega⟩
  rw [e,Nat.pow_add,Nat.pow_add,←Nat.mul_assoc] at H
  have p := Nat.pow_le_pow_left (by decide : 2≤3) r
  have L := Nat.le_trans (Nat.mul_le_mul_left (3^k) p) H
  exact Nat.le_of_mul_le_mul_right L (Nat.pow_pos (by decide))

theorem lowTwelve (w k d : Nat) (hd : 0<d) (od : d%2=1) (hk : k≤26)
    (eq : 3819+59049*j w=2^k*d) (h : target k d%24=9)
    (all : ∀ n,newRank n<newRank (root (liftZ w))→Transfer n) :
    Transfer (root (liftZ w)) := by
  have m4 : target k d%4=1 := by omega
  obtain ⟨T,port⟩ := twelve w k d hd od eq m4
  let i := target k d/12
  have he : i%2=0 := by unfold i;omega
  have cost : AutoRank.wt weights522 i*3^k≤3400*12*2^k :=
    Nat.le_trans (Nat.mul_le_mul_right _ (evenWt i he)) (by simpa only [Nat.one_mul] using powerBound k 26 40800 hk (by decide))
  exact TailWallCommon27Minus7V2.close _ (port.mpr (all i (weighted w k d i 12 9 (by decide) (by decide) eq T cost))) all

theorem lowFour (w k d : Nat) (hd : 0<d) (od : d%2=1) (hk : k≤23)
    (eq : 3819+59049*j w=2^k*d) (h : target k d%8=3)
    (all : ∀ n,newRank n<newRank (root (liftZ w))→Transfer n) :
    Transfer (root (liftZ w)) := by
  have m4 : target k d%4=3 := by omega
  obtain ⟨T,port⟩ := four w k d hd od eq m4
  let i := target k d/4
  have he : i%2=0 := by unfold i;omega
  have cost : AutoRank.wt weights522 i*3^k≤3400*4*2^k :=
    Nat.le_trans (Nat.mul_le_mul_right _ (evenWt i he)) (by simpa only [Nat.one_mul] using powerBound k 23 13600 hk (by decide))
  exact TailWallCommon27Minus7V2.close _ (port.mpr (all i (weighted w k d i 4 3 (by decide) (by decide) eq T cost))) all
end TailWallCommon27LowV2
