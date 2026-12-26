import TailWallReverseNineRec167Real
import TailH200Gap12CheapCutV3
namespace TailWallCommon27Minus7V2
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank)
open TailWallReverseNineRouterV2 (Reverse9 shiftPort)
open TailH200Common27Minus7V2 (Port)
open TailWallMod3GapR0 (a)
open TailWallReverseNineRec167Real (t v)
open TailH200Gap12CheapCutV3 (a0 i0 s0)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def r (z : Nat) := 2+8*z
def A (z : Nat) := 17635+59049*z
def root (z : Nat) := a (t (r z))
theorem physical (z : Nat) :
    orbit (26+243*v (r z)) 3=27*A z-7 ∧ orbit (1+9*v (r z)) 3=A z := by
  constructor
  · have H := meet_sound ⟨1269701,4251528⟩ 3 ⟨476138,1594323⟩ 0 (by decide +kernel) z
    dsimp only [Prog.at] at H
    rw [show 26+243*v (r z)=1269701+4251528*z by unfold v r;omega,
      show 27*A z-7=476138+1594323*z by unfold A;omega]
    exact H
  · have H := meet_sound ⟨47026,157464⟩ 3 ⟨17635,59049⟩ 0 (by decide +kernel) z
    dsimp only [Prog.at] at H
    rw [show 1+9*v (r z)=47026+157464*z by unfold v r;omega]
    exact H
theorem port (z : Nat) : Reverse9 (6+64*v (r z)) ↔ Port (A z) :=
  (TailWallReverseNineRouterV2.row6 _).trans (shiftPort _ _ _ _ _ (physical z).1 (physical z).2)
theorem close (z : Nat) (pay : Port (A z))
    (all : ∀ n,newRank n<newRank (root z)→Transfer n) : Transfer (root z) :=
  TailWallReverseNineRec167Real.close _ ((port z).mpr pay) all
theorem size (z : Nat) : 1700*A z≤root z := by
  unfold A root a t r
  omega
theorem raw (z : Nat) : 2*root z+1≤newRank (root z) := by
  have H := Nat.mul_le_mul_right (2*root z+1)
    (AutoRank.baseBound (fun g => decide (root z%g.m=g.r)) P53Balance.weights522)
  simpa only [Nat.one_mul,newRank,AutoRank.rank,AutoRank.wt] using H

def directZ (m : Nat) := 226680+4194304*m
theorem direct (m : Nat) (all : ∀ n,newRank n<newRank (root (directZ m))→Transfer n) :
    Transfer (root (directZ m)) := by
  apply close _ _ all
  have E : A (directZ m)=TailH200Gap12FrontierV2.origin (2709+4608*(354+6561*m)) := by
    unfold A directZ TailH200Gap12FrontierV2.origin
    omega
  rw [E]
  exact TailH200Gap12RouterV4.direct _

def liftZ (w : Nat) := 62840+131072*w
def j (w : Nat) := 28310+59049*w
theorem represented (w : Nat) : A (liftZ w)=a0 (j w) := by
  unfold A liftZ a0 j TailH200Gap12FrontierV2.origin
  omega
theorem scale (w : Nat) : 20400*s0 (j w)≤2*root (liftZ w)+1 := by
  have H := size (liftZ w)
  rw [represented] at H
  have K : 6*s0 (j w)≤a0 (j w) := by unfold s0 a0 TailH200Gap12FrontierV2.origin;omega
  omega
theorem fallback (w k d n : Nat) (hk : 32≤k) (hd : 0<d/3)
    (eq : 3819+59049*j w=2^k*d) (hn : n<171*(d/3+1)) :
    newRank n<newRank (root (liftZ w)) := by
  obtain ⟨_,S⟩ := TailH200Gap12CheapCutV3.divided (j w) k d eq
  have K : (2:Nat)^32≤2^k := Nat.pow_le_pow_right (by decide) hk
  have L := Nat.mul_le_mul_right (d/3) K
  rw [←S] at L
  have W : newRank n≤2^36*(2*n+1) := by
    unfold newRank AutoRank.rank
    exact Nat.mul_le_mul_right (2*n+1) (TailSlack512.weightBound n)
  have D : 2*n+1≤683*(d/3) := by omega
  have E := Nat.mul_le_mul_left (2^36) D
  have H := Nat.mul_lt_mul_of_pos_right (by decide : (2:Nat)^36*683<20400*2^32) hd
  rw [Nat.mul_assoc,Nat.mul_assoc] at H
  exact Nat.lt_of_le_of_lt (Nat.le_trans W E) (Nat.lt_of_lt_of_le H
    (Nat.le_trans (Nat.mul_le_mul_left 20400 L) (Nat.le_trans (scale w) (raw _))))
theorem high (w k d : Nat) (hk : 32≤k) (hd : 0<d)
    (eq : 3819+59049*j w=2^k*d)
    (all : ∀ n,newRank n<newRank (root (liftZ w))→Transfer n) :
    Transfer (root (liftZ w)) := by
  apply close _ _ all
  rw [represented]
  have pay : Transfer (i0 (j w)) := by
    apply all
    have H := TailH200Gap12CheapCutV3.cheapRank (j w) k d (by omega) eq
    have L := size (liftZ w)
    rw [represented] at L
    exact Nat.lt_of_lt_of_le (by omega : newRank (i0 (j w))<2*root (liftZ w)+1) (raw _)
  have hm : Converges (d/3) := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨dv,_⟩ := TailH200Gap12CheapCutV3.divided (j w) k d eq
    obtain ⟨n,hn,bn⟩ := TailRankCounterexample.failedTransfer (d/3) (by omega) bad
    exact bn (all n (fallback w k d n hk (by omega) eq hn))
  exact TailH200Gap12CheapCutV3.cut (j w) k d eq pay hm

def chooseW (k extra : Nat) :=
  DyadicAffineExact.solve (2^(k+1)) ((DyadicAffineExact.inv3 (k+1))^20) 1671681009 (2^k)+2^(k+1)*extra
theorem exactVal (k extra : Nat) :
    ∃ d, 0<d ∧ d%2=1 ∧ 3819+59049*j (chooseW k extra)=2^k*d := by
  let M := 2^k
  let N := 2^(k+1)
  have pos : 0<M := Nat.pow_pos (by decide)
  have neq : N=2*M := by unfold N M;rw [Nat.pow_succ']
  have hl : M<N := by omega
  have H := DyadicAffineExact.solvePow (k+1) 20 1671681009 (2^k) (by omega)
  change (1671681009+3486784401*DyadicAffineExact.solve N ((DyadicAffineExact.inv3 (k+1))^20) 1671681009 M)%N=M%N at H
  rw [Nat.mod_eq_of_lt hl] at H
  have mod : (3819+59049*j (chooseW k extra))%N=M := by
    have E : 3819+59049*j (chooseW k extra)=1671681009+3486784401*chooseW k extra := by unfold j;omega
    rw [E]
    unfold chooseW
    change (1671681009+3486784401*(DyadicAffineExact.solve N ((DyadicAffineExact.inv3 (k+1))^20) 1671681009 M+N*extra))%N=M
    rw [Nat.mul_add,←Nat.add_assoc,show 3486784401*(N*extra)=N*(3486784401*extra) by ac_rfl,Nat.add_mul_mod_self_left]
    exact H
  let A := 3819+59049*j (chooseW k extra)
  let d := 2*(A/N)+1
  have E := Nat.div_add_mod A N
  change A%N=M at mod
  rw [mod,neq] at E
  refine ⟨d,by unfold d;omega,by unfold d;omega,?_⟩
  change A=M*d
  unfold d
  rw [Nat.mul_add,Nat.mul_one,show M*(2*(A/N))=2*M*(A/N) by ac_rfl]
  simpa only [neq] using E.symm
theorem highAll (k extra : Nat) (hk : 32≤k)
    (all : ∀ n,newRank n<newRank (root (liftZ (chooseW k extra)))→Transfer n) :
    Transfer (root (liftZ (chooseW k extra))) := by
  obtain ⟨d,hd,_,eq⟩ := exactVal k extra
  exact high _ k d hk hd eq all
end TailWallCommon27Minus7V2
