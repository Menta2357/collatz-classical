import TailH200Gap12RankWall
import Q19Exact
import TailH200P8CleanV2
namespace TailH200Gap12CheapCutV3
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (newRank NewDown weights522)
open TailBudget (Slack)
open Rest28Triple (Get)
open TailH200Gap12FrontierV2 (origin)
open TailH200Gap12RouterV4 (z)
open TailH200Common27Minus7V2 (Port evenA)
open TailH200Gap12RankWall (chosen)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def i0 (j : Nat) := 565+8748*j
def s0 (j : Nat) := 1273+19683*j
def a0 (j : Nat) := origin (1+16*j)
def p : Prog := ⟨1234033,4478976⟩
theorem ok : Q19Exact.checkLeaf p := by decide +kernel
theorem sep : Q19Exact.separate p := by decide +kernel
theorem gate : JointGate92V7Last22Guard.AvoidGate p.a p.d := by decide +kernel
theorem off (v : Nat) : p.at v%2048≠167 ∧ p.at v%2048≠1021 := by
  exact ⟨Q19Exact.notPhase v (by decide +kernel),Q19Exact.notPhase v (by decide +kernel)⟩
theorem weightOne : AutoRank.high weights522 p.a p.d=1 := by decide +kernel
theorem portPrefix (j : Nat) : orbit (3*i0 j+2) 2=s0 j ∧
    orbit (27*i0 j+20) 1=22913+354294*j := by
  constructor
  · have H := meet_sound ⟨1697,26244⟩ 2 ⟨1273,19683⟩ 0 (by decide +kernel) j
    dsimp only [Prog.at] at H
    rw [show 3*i0 j+2=1697+26244*j by unfold i0;omega,show s0 j=1273+19683*j by rfl]
    exact H
  · have H := meet_sound ⟨15275,236196⟩ 1 ⟨22913,354294⟩ 0 (by decide +kernel) j
    dsimp only [Prog.at] at H
    rw [show 27*i0 j+20=15275+236196*j by unfold i0;omega]
    exact H

theorem physicalPort (j : Nat) (pay : Transfer (i0 j)) (hs : Converges (s0 j)) : Port (a0 j) := by
  have hx := (converges_shift (3*i0 j+2) 2).mp (by rwa [(portPrefix j).1])
  have hy := pay hx
  change Converges (27*i0 j+20) at hy
  have htarget := (converges_shift (27*i0 j+20) 1).mpr hy
  rw [(portPrefix j).2] at htarget
  have H := TailH200Gap12RouterV4.rowPort 1 (2*j) (by decide)
  have E : 8*(2*j)+1=1+16*j := by omega
  rw [E] at H
  apply H.mpr
  intro _
  change Converges (22913+177147*(2*j))
  rw [show 22913+177147*(2*j)=22913+354294*j by omega]
  exact htarget

theorem divided (j k d : Nat) (eq : 3819+59049*j=2^k*d) :
    d%3=0 ∧ s0 j=2^k*(d/3) := by
  have m : (2:Nat)^k%3=1 ∨ (2:Nat)^k%3=2 := by
    have H := DyadicAffineExact.twoPow k
    exact H
  have R : (2^k*d)%3=0 := by rw [←eq];omega
  rw [Nat.mul_mod] at R
  have dm : d%3=0 := by rcases m with m|m <;> rw [m] at R <;> omega
  have de : d=3*(d/3) := by omega
  have F : 3819+59049*j=3*(2^k*(d/3)) := by
    calc
      _ = 2^k*d := eq
      _ = 2^k*(3*(d/3)) := congrArg (fun x => 2^k*x) de
      _ = _ := by ac_rfl
  exact ⟨dm,by unfold s0;omega⟩

private theorem residue512 (j k d : Nat) (hk : 9≤k) (eq : 3819+59049*j=2^k*d) :
    j%512=141 := by
  have Q : ∃ t, 3819+59049*j=512*t := by
    refine ⟨2^(k-9)*d,?_⟩
    have E : 2^k=512*2^(k-9) := by
      calc
        _ = 2^(9+(k-9)) := congrArg (fun x => 2^x) (by omega)
        _ = _ := by rw [Nat.pow_add]
    rw [eq,E,Nat.mul_assoc]
  obtain ⟨t,H⟩ := Q
  omega
theorem represent (j k d : Nat) (hk : 9≤k) (eq : 3819+59049*j=2^k*d) :
    i0 j=p.at (j/512) := by
  have h := residue512 j k d hk eq
  change 565+8748*j=1234033+4478976*(j/512)
  omega

theorem rawBound (j k d : Nat) (hk : 9≤k) (eq : 3819+59049*j=2^k*d) :
    newRank (i0 j)≤2*i0 j+1 := by
  have H := AutoRank.upper weights522 p.a p.d (j/512)
  rw [weightOne] at H
  rw [represent j k d hk eq]
  unfold newRank AutoRank.rank
  exact Nat.le_trans (Nat.mul_le_mul_right (2*p.at (j/512)+1) H) (by simp)

theorem cheapRank (j k d : Nat) (hk : 9≤k) (eq : 3819+59049*j=2^k*d) :
    4096*newRank (i0 j)<729*(2*a0 j+1) := by
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 (rawBound j k d hk eq))
    (by unfold i0 a0 origin;omega)

-- Divide the known reverse-neighbour cut all the way before invoking convergence.
theorem cut (j k d : Nat) (eq : 3819+59049*j=2^k*d)
    (pay : Transfer (i0 j)) (hm : Converges (d/3)) : Port (a0 j) := by
  obtain ⟨_,H⟩ := divided j k d eq
  have halving (n m : Nat) : orbit (2^n*m) n=m := by
    induction n generalizing m with
    | zero => simp [TerrasClock.orbit]
    | succ n ih =>
      rw [Nat.pow_succ',show 2*2^n*m=2*(2^n*m) by ac_rfl,show n+1=1+n by omega,orbit_add]
      have E := meet_sound ⟨0,2⟩ 1 ⟨0,1⟩ 0 (by decide +kernel) (2^n*m)
      dsimp only [Prog.at] at E
      simp only [Nat.zero_add,Nat.one_mul] at E
      change orbit (2*(2^n*m)) 1=2^n*m at E
      rw [E,ih]
  have C : Converges (s0 j) := by
    apply (converges_shift (s0 j) k).mp
    rw [H,halving]
    exact hm
  exact physicalPort j pay C
private theorem fallbackRaw (j k d n : Nat) (hk : 42≤k) (hd : 0<d/3)
    (eq : 3819+59049*j=2^k*d) (hn : n<171*(d/3+1)) :
    newRank n≤2*a0 j+1 := by
  obtain ⟨_,S⟩ := divided j k d eq
  have K : (2:Nat)^42≤2^k := Nat.pow_le_pow_right (by decide) hk
  have L := Nat.mul_le_mul_right (d/3) K
  rw [←S] at L
  have A : 12*s0 j≤2*a0 j+1 := by unfold s0 a0 origin;omega
  have W : newRank n≤2^36*(2*n+1) := by
    unfold newRank AutoRank.rank
    exact Nat.mul_le_mul_right (2*n+1) (TailSlack512.weightBound n)
  have D : 2*n+1≤683*(d/3) := by omega
  have E := Nat.mul_le_mul_left (2^36) D
  have H := Nat.mul_le_mul_right (d/3) (by decide : (2:Nat)^36*683≤12*2^42)
  rw [Nat.mul_assoc,Nat.mul_assoc] at H
  exact Nat.le_trans W (Nat.le_trans E (Nat.le_trans H (Nat.le_trans (Nat.mul_le_mul_left 12 L) A)))

theorem cheapPaid (B outer j k d : Nat) (hb : 0<B) (hk : 9≤k)
    (eq : 3819+59049*j=2^k*d) (slack : 4096*B*(2*a0 j+1)<729*newRank outer) (get : Get outer) :
    Transfer (i0 j) := by
  have H := cheapRank j k d hk eq
  have S : 4096*(2*a0 j+1)<729*newRank outer := by
    exact Nat.lt_of_le_of_lt (by
      have m := Nat.mul_le_mul_right (2*a0 j+1) (show 4096≤4096*B by omega)
      exact m) slack
  have price : NewDown outer (p.at (j/512)) := by
    rw [←represent j k d hk eq]
    exact Nat.lt_trans H (Nat.lt_of_le_of_lt (by omega : 729*(2*a0 j+1)≤4096*(2*a0 j+1)) S)
  rw [represent j k d hk eq]
  exact Q19Exact.payExact ok sep price (off _) gate get

theorem reduced (B outer j k d : Nat) (hb : 0<B) (hk : 42≤k) (hd : 0<d)
    (eq : 3819+59049*j=2^k*d) (slack : 4096*B*(2*a0 j+1)<729*newRank outer)
    (get : Get outer) (bad : ¬Port (a0 j)) :
    ∃ n, Slack B outer n ∧ ¬Transfer n := by
  have pay := cheapPaid B outer j k d hb (by omega) eq slack get
  have fail : ¬Converges (d/3) := fun h => bad (cut j k d eq pay h)
  obtain ⟨dm,_⟩ := divided j k d eq
  have dp : 0<d/3 := by omega
  obtain ⟨n,hn,bn⟩ := TailRankCounterexample.failedTransfer (d/3) dp fail
  refine ⟨n,?_,bn⟩
  unfold Slack
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (4096*B) (fallbackRaw j k d n hk dp eq hn)) slack
end TailH200Gap12CheapCutV3
