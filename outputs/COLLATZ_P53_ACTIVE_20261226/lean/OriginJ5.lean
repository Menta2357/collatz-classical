import CompressionDelta
import LadderJ5

namespace OriginJ5
open Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
open Q19Second (org x z highZ target)
open Rest28Triple (Get)
open P53Balance (NewDown weights522)
open JointGate92V7Last22Guard (AvoidGate)
open TailJ5 (leaf J)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

def RealLine (t H d : Nat) : Prop := 128*(2^H*d)=9*z.at t+7

theorem scale (t : Nat) : 120*(9*z.at t+7) ≤ org t := by
  dsimp only [org,Q19Second.u,Q19Mask.org,Q19Mask.w,Rest28Shadow34.a,
    Rest28Shadow34.ad,z,Prog.at]
  omega

theorem budget (t H d : Nat) (lo : 5 ≤ H) (e : RealLine t H d) :
    24000*J d ≤ org t := by
  have b := scale t
  unfold RealLine at e
  have a := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0<2) lo)
  change 32*d ≤ 2^H*d at a
  unfold J
  omega

theorem ternary (t H d : Nat) (even : H%2=0) (e : RealLine t H d) : d%3=2 := by
  have pow : ∀ i : Nat, 2^(2*i)%3=1 := by
    intro i
    induction i with
    | zero => decide
    | succ i ih =>
      rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih] <;> decide
  have hh : 2^H%3=1 := by
    calc 2^H%3 = 2^(2*(H/2))%3 := by rw [show 2*(H/2)=H by omega]
         _ = 1 := pow _
  unfold RealLine at e
  have tr : (2^H*d)%3=2 := by omega
  rw [Nat.mul_mod,hh,Nat.one_mul,Nat.mod_mod] at tr
  exact tr

-- On this line the phase 1855 occurs but its historical cut is empty.
theorem off1855 (t d : Nat) (hd : d%512=79) (e : RealLine t 4 d) :
    ¬No1855.Cut (J d) := by
  rintro ⟨s,h⟩
  have he : d=1103+247669456896*s := by unfold J No1793.q at h; omega
  have a : (2048*d)%81=16 := by rw [he]; omega
  have b : (2048*d)%81=43 := by
    change 128*(16*d)=9*(4447950888315389713045879700064215938+
      5474401089420219382077155933569751763*t)+7 at e
    rw [show 2048*d=128*(16*d) by omega,e]; omega
  omega

private theorem price (p : Prog) (v a : Nat) (hi : AutoRank.high weights522 p.a p.d=1)
    (b : 12000*p.at v+10≤a) : NewDown a (p.at v) := by
  have lo := Nat.mul_le_mul_right (2*a+1)
    (show 1 ≤ AutoRank.wt weights522 a from AutoRank.baseBound _ _)
  have bd := AutoRank.upper weights522 p.a p.d v
  rw [hi] at bd
  have up := Nat.mul_le_mul_right (2*p.at v+1) bd
  rw [Nat.one_mul] at lo up
  have small : 4096*(2*p.at v+1)<729*(2*a+1) := by omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4096 up)
    (Nat.lt_of_lt_of_le small (Nat.mul_le_mul_left 729 lo))

private theorem cases16 : ∀ q : Fin 48, (79+512*q.val)%3=2 →
    79+512*q.val=1103 ∨ 79+512*q.val∈TailJ5.bases := by decide +kernel

theorem budget_four (t d : Nat) (hd : d%512=79) (e : RealLine t 4 d) :
    12000*J d+10≤org t ∧ 24000*TailJ3.J d≤org t := by
  have sc := scale t
  change 128*(16*d)=9*z.at t+7 at e
  rw [←e] at sc
  refine ⟨Nat.le_trans ?_ sc,Nat.le_trans ?_ sc⟩
  · clear sc e
    unfold J
    omega
  · clear sc e
    unfold TailJ3.J
    omega

private theorem splitRows (d : Nat) (hd : d%512=79) (tern : d%3=2) :
    ∃ a w, J d=(leaf a).at w ∧ (a=1103 ∨ a∈TailJ5.bases) := by
  let a := d%24576
  let w := d/24576
  have hv : a%512=79 := by
    dsimp [a]; rw [Nat.mod_mod_of_dvd _ (show 512∣24576 by decide)]; exact hd
  have ht : a%3=2 := by
    dsimp [a]; rw [Nat.mod_mod_of_dvd _ (show 3∣24576 by decide)]; exact tern
  have ha : a<24576 := Nat.mod_lt _ (by decide)
  have rep : a=79+512*(a/512) := by omega
  have dec : d=a+24576*w := by dsimp [a,w]; omega
  have eq : J d=(leaf a).at w := by dsimp [leaf,J,Prog.at]; omega
  have mem : a=1103 ∨ a∈TailJ5.bases := by
    have hh := cases16 ⟨a/512,by omega⟩
    change (79+512*(a/512))%3=2 → 79+512*(a/512)=1103 ∨
      79+512*(a/512)∈TailJ5.bases at hh
    rw [←rep] at hh
    exact hh ht
  exact ⟨a,w,eq,mem⟩

theorem atFour (t d : Nat) (hd : d%512=79) (e : RealLine t 4 d)
    (get : Get (org t)) : Transfer (J d) := by
  have off := off1855 t d hd e
  have tern := ternary t 4 d (by decide) e
  have sm := (budget_four t d hd e).1
  obtain ⟨a,w,eq,mem⟩ := splitRows d hd tern
  rw [eq] at off sm ⊢
  rcases mem with e0 | other
  · rw [e0] at off sm ⊢
    obtain ⟨ck,sep,o167,o1021,g,wt⟩ := TailJ5.cert
    exact Q19ExactNo1855.payExact (p:=TailJ5.v) (w:=w) ck sep off
      (price TailJ5.v w _ wt sm)
      ⟨Q19ExactNo1855.notPhase w o167,Q19ExactNo1855.notPhase w o1021⟩ g get
  · have ok := List.all_eq_true.mp TailJ5.all_valid a other
    unfold TailJ5.valid at ok
    obtain ⟨ck,sep,o167,o1021,g,wt,_⟩ := of_decide_eq_true ok
    exact Q19Exact.payExact (p:=leaf a) (w:=w) ck sep
      (price (leaf a) w _ wt sm)
      ⟨Q19Exact.notPhase w o167,Q19Exact.notPhase w o1021⟩ g get

end OriginJ5


namespace OriginJ5
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock (orbit)
open Q19Second (org x z highZ target)
open Rest28Triple (Get)
open P53Balance (NewDown weights522)
open JointGate92V7Last22Guard (AvoidGate)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

-- The budget and the ternary guard now follow from the same real origin.
theorem through7 (t H d : Nat) (lo : 4≤H) (even : H%2=0)
    (hd : d%512=79) (e : RealLine t H d) (get : Get (org t)) :
    Converges d → Converges (2187*d-1) := by
  have ht := ternary t H d even e
  by_cases high : 5≤H
  · exact LadderJ5.through7 d _ hd ht (budget t H d high e) get
  have hh : H=4 := by omega
  subst H
  have b3 := (budget_four t d hd e).2
  exact LadderJ5.link d hd (TailJ3Full.restore d _ hd ht b3 get) (atFour t d hd e get)

theorem every_even_height (H : Nat) (lo : 4≤H) (even : H%2=0) :
    ∃ t₀, ∀ v : Nat, ∃ d : Nat,
      let t := t₀+2^(7+H+9)*v
      d%512=79 ∧ d%3=2 ∧ RealLine t H d ∧
        (Get (org t) → Converges d → Converges (2187*d-1)) := by
  obtain ⟨t₀,ok⟩ := CompressionEntry.crt H 79 9 (by decide) (by decide) (by decide)
  refine ⟨t₀, fun v => ?_⟩
  obtain ⟨d,w,_,_,dw,e⟩ := ok v
  have hd : d%512=79 := by omega
  exact ⟨d,hd,ternary _ _ _ even e,e,through7 _ _ _ lo even hd e⟩

private theorem firstSeven {s u : Nat} (e : 128*u=9*s+7) :
    ∃ j, s=113+128*j ∧ u=8+9*j := by
  have c : s=113+128*(s/128) := by omega
  exact ⟨s/128,c,by omega⟩

-- At height four the remaining exponent is precisely seven.
theorem transfer_four (t d : Nat) (hd : d%512=79) (e : RealLine t 4 d)
    (get : Get (org t)) : Transfer (org t) := by
  have step := through7 t 4 d (by decide) (by decide) hd e get
  have bridge : Converges (2^4*d) → Converges (27*(2^4*d)-1) := by
    intro start
    have h := step (ExponentCompress.evenRun 4 d start)
    have run := ExponentCompress.oddRun 4 (9*d) (by omega)
    rw [show 3^(4+1)*(9*d)=2187*d by omega,
        show 3*2^4*(9*d)=27*(2^4*d) by omega] at run
    exact run h
  have eq : 128*(16*d)=9*z.at t+7 := e
  obtain ⟨j,s,u⟩ := firstSeven eq
  have low : orbit (z.at t) 7 = 16*d := by
    rw [s,u]; exact (RepairCore.seven j).1
  have high : orbit (highZ.at t) 7 = 27*(16*d)-1 := by
    rw [show highZ.at t=RepairCore.Hi (z.at t) by dsimp [highZ,RepairCore.Hi,z,Prog.at];omega,s,u]
    exact (RepairCore.seven j).2
  apply Q19Last.transfer_of_bridge t get
  have left := shift_meet x 2 z 0 (by decide +kernel) t
  have right := shift_meet highZ 0 target 2 (by decide +kernel) t
  intro start
  apply right
  apply (converges_shift _ 7).mp
  rw [high]
  apply bridge
  change Converges (16*d)
  rw [←low]
  exact (converges_shift _ 7).mpr (left start)

-- Separates this line from the COMPRESS99 increment, not from its entire parent.
theorem outside_compression (t d : Nat) (hd : d%512=79) (e : RealLine t 4 d) :
    ¬CompressionDelta.Added (org t) := by
  rintro ⟨t',⟨H,k,l,d',n,_,lo,_,hh,_,_,eq,_⟩,same⟩
  have ht : t=t' := by
    dsimp only [org,Q19Second.u,Q19Mask.org,Q19Mask.w,Rest28Shadow34.a,
      Rest28Shadow34.ad] at same
    omega
  subst t'
  have dv : 32 ∣ 2^H*d' :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 5≤H by omega)) (Nat.dvd_mul_right _ _)
  obtain ⟨v,hv⟩ := dv
  change 128*(16*d)=9*z.at t+7 at e
  omega

theorem example_line (v : Nat) :
    let t := 411637+1048576*v
    ∃ d, d%512=79 ∧ RealLine t 4 d ∧ ¬No1855.Cut (TailJ5.J d) ∧
      ¬CompressionDelta.Added (org t) ∧
      (Get (org t) → Transfer (org t)) := by
  let t := 411637+1048576*v
  let d := 9902946485727066626234504661210433464911+512*(9*z.d)*v
  have hd : d%512=79 := by dsimp [d,z];omega
  have e : RealLine t 4 d := by dsimp [RealLine,t,d,z,Prog.at];omega
  exact ⟨d,hd,e,off1855 t d hd e,outside_compression t d hd e,transfer_four t d hd e⟩
end OriginJ5
