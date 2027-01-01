import TailCut34Branch2051107
namespace TailCut34Branch205Odd
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
open TailBudget (Slack)
open JointGate92V7Last22Guard (AvoidGate)
open GapSeven205Compose (masks)
open PortNightSeparation (oldRows)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
private theorem paid (B : Nat) (p root : Prog) (t outer : Nat)
    (ok : Q19Exact.checkLeaf p) (sep : Q19Exact.separate p)
    (no167 : Q19Exact.neq p 167) (no1021 : Q19Exact.neq p 1021)
    (gate : AvoidGate p.a p.d)
    (wt : AutoRank.high weights522 p.a p.d=1)
    (pos : 1≤B) (ba : p.a≤B*root.a) (bd : p.d≤B*root.d)
    (slack : Slack B outer (root.at t)) (get : Get outer) : Transfer (p.at t) := by
  have b0 := Nat.add_le_add ba (Nat.mul_le_mul_right t bd)
  rw [Nat.mul_assoc] at b0
  have bu : p.at t≤B*root.at t := by
    unfold Prog.at
    rw [←Nat.mul_add] at b0
    exact b0
  have lo := Nat.mul_le_mul_right (2*root.at t+1)
    (show 1 ≤ AutoRank.wt weights522 (root.at t) from AutoRank.baseBound _ _)
  have bd := AutoRank.upper weights522 p.a p.d t
  rw [wt] at bd
  have hi := Nat.mul_le_mul_right (2*p.at t+1) bd
  rw [Nat.one_mul] at lo hi
  have small : 2*p.at t+1≤B*(2*root.at t+1) := by
    calc
      2*p.at t+1 ≤ 2*(B*root.at t)+1 := by omega
      _ = B*(2*root.at t)+1 := by ac_rfl
      _ ≤ B*(2*root.at t)+B := by omega
      _ = B*(2*root.at t+1) := by rw [Nat.mul_add,Nat.mul_one]
  have price : newRank (p.at t)≤B*newRank (root.at t) := by
    unfold newRank AutoRank.rank
    exact Nat.le_trans hi (Nat.le_trans small (Nat.mul_le_mul_left B lo))
  exact Q19Exact.payExact (p:=p) (w:=t) ok sep
    (TailBudget.payDetour B outer (root.at t) (p.at t) slack price)
    ⟨Q19Exact.notPhase t no167,Q19Exact.notPhase t no1021⟩ gate get



private def b : Prog := ⟨327617794483,334731302496⟩
private theorem phase (s : Nat) :
    (b.at s)%2048=(435+1632*(s%64))%2048 := by
  change (327617794483+334731302496*s)%2048=_
  rw [show 327617794483+334731302496*s=(435+1632*(s%64))+2048*(159969626+163443018*s+51*(s/64)) by omega,
      Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod]

private theorem phaseCases (s : Nat) :
    ((b.at s)%2048=51 ↔ s%64=60) ∧
    ((b.at s)%2048=1075 ↔ s%64=28) ∧
    ((b.at s)%2048=1107 ↔ s%64=23) := by
  rw [phase]
  have finite : ∀ x : Fin 64,
    ((435+1632*x.val)%2048=51 ↔ x.val=60) ∧
    ((435+1632*x.val)%2048=1075 ↔ x.val=28) ∧
    ((435+1632*x.val)%2048=1107 ↔ x.val=23) := by decide +kernel
  exact finite ⟨s%64,Nat.mod_lt _ (by decide)⟩

private theorem w1 (s : Nat) (h : (b.at s)%2048≠1075) :
    AutoRank.wt weights522 (b.at s)≤1 := by
  unfold AutoRank.wt
  have mono := AutoRank.mono weights522
    (fun g=>decide ((b.at s)%g.m=g.r))
    (fun g=>decide (b.a%Nat.gcd b.d g.m=g.r%Nat.gcd b.d g.m ∧ ¬(g.m=2048 ∧ g.r=1075)))
    (by
      intro g hg
      simp only [decide_eq_true_eq] at hg ⊢
      refine ⟨?_,?_⟩
      · exact Classical.byContradiction (fun no => P53Three.affineAvoid (t:=s) no hg)
      · intro he
        exact h (by simpa only [he.1,he.2] using hg))
  rw [show AutoRank.bound (fun g=>decide (b.a%Nat.gcd b.d g.m=g.r%Nat.gcd b.d g.m ∧ ¬(g.m=2048 ∧ g.r=1075))) weights522=1 by decide +kernel] at mono
  exact mono

theorem branch (s outer : Nat)
    (slack : Slack 16384 outer (A1563Cut34.a (62+64*s))) (get : Get outer)
    (ih : ∀ j, NewDown (A1563Cut34.a (62+64*s)) j → Transfer j) :
    Transfer (A1563Cut34.a (62+64*s)) := by
  have phases := phaseCases s
  by_cases h51 : s%64=60
  · let m := s/64
    have es : s=60+64*m := by unfold m; omega
    rw [show A1563Cut34.a (62+64*s)=A1563Cut34.a (3902+4096*m) by rw [es]; congr 1 <;> omega] at slack ⊢
    exact TailCut34Branch20551.branch m outer slack get
  by_cases h1075 : s%64=28
  · let m := s/64
    have es : s=28+64*m := by unfold m; omega
    rw [show A1563Cut34.a (62+64*s)=A1563Cut34.a (1854+4096*m) by rw [es]; congr 1 <;> omega] at slack ih ⊢
    have sl : Slack 16 outer (A1563Cut34.a (1854+4096*m)) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 4096*16≤4096*16384)) slack
    exact TailCut34Branch2051075.branch m outer sl get ih
  by_cases h1107 : s%64=23
  · let m := s/64
    have es : s=23+64*m := by unfold m; omega
    rw [show A1563Cut34.a (62+64*s)=A1563Cut34.a (1534+4096*m) by rw [es]; congr 1 <;> omega] at slack ih ⊢
    have sl : Slack 16 outer (A1563Cut34.a (1534+4096*m)) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 4096*16≤4096*16384)) slack
    exact TailCut34Branch2051107.branch m outer sl get ih
  have n51 : (b.at s)%2048≠51 := fun h=>h51 (phases.1.mp h)
  have n1075 : (b.at s)%2048≠1075 := fun h=>h1075 (phases.2.1.mp h)
  have n1107 : (b.at s)%2048≠1107 := fun h=>h1107 (phases.2.2.mp h)
  let root : Prog := ⟨1076145468955,1099511627776⟩
  have hre : A1563Cut34.a (62+64*s)=root.at s := by
    change A1563Cut34.a (62+64*s)=1076145468955+1099511627776*s
    unfold A1563Cut34.a
    omega
  have hs : Slack 16384 outer (root.at s) := hre ▸ slack
  let p := 2275123572+2324522934*s
  have rank : newRank (b.at s)≤newRank (root.at s) := by
    have hi' := Nat.mul_le_mul_right (2*b.at s+1) (w1 s n1075)
    rw [Nat.one_mul] at hi'
    have low := Nat.mul_le_mul_right (2*root.at s+1)
      (show 1≤AutoRank.wt weights522 (root.at s) from AutoRank.baseBound _ _)
    rw [Nat.one_mul] at low
    have sb : 2*b.at s+1≤2*root.at s+1 := by
      change 2*(327617794483+334731302496*s)+1≤2*(1076145468955+1099511627776*s)+1
      omega
    unfold newRank AutoRank.rank
    exact Nat.le_trans hi' (Nat.le_trans sb low)
  have bd : NewDown outer (b.at s) := by
    apply TailBudget.payDetour 16384 outer (root.at s) (b.at s) hs
    exact Nat.le_trans rank (by omega)
  have hb : Transfer (b.at s) := by
    by_cases hit : (b.at s)%356241767399424=32427330379891%356241767399424
    · let q := (b.at s)/356241767399424
      have eq : b.at s=Ports45.target .p10 q := by
        change b.at s=32427330379891+356241767399424*q
        have h := Nat.mod_add_div (b.at s) 356241767399424
        rw [hit,show 32427330379891%356241767399424=32427330379891 by decide] at h
        exact h.symm
      rw [eq]
      apply Ports45.bridge10
      apply ih
      rw [hre]
      have hd : NewDown (Ports45.target .p10 q) (Ports45.F1021 q) :=
        TailHostPortsDown.allDown (.p10,q)
      rw [eq] at rank
      unfold NewDown at hd ⊢
      exact Nat.lt_of_lt_of_le hd (Nat.mul_le_mul_left 729 rank)
    · have hm := TailPointFilter.maskPoint b s masks [(2048,51),(2048,1075)]
        (by decide +kernel) (fun z hz => by
          simp at hz
          rcases hz with h|h
          · subst z
            exact n51
          · subst z
            exact n1075)
      have hc := TailPointFilter.rowPoint b s oldRows [(32427330379891,356241767399424)]
        (by decide +kernel) (fun z hz => by
          simp only [List.mem_singleton] at hz
          subst z
          exact hit)
      have off : Q19Exact.off ⟨b.at s,0⟩ := by
        simp only [Q19Exact.off,Q19Exact.neq,Nat.gcd_zero_left]
        exact ⟨TailPointFilter.pointAvoid b s 2048 73 (by decide),
          TailPointFilter.pointAvoid b s 2048 85 (by decide),
          n1107,TailPointFilter.pointAvoid b s 2048 167 (by decide),
          TailPointFilter.pointAvoid b s 2048 1793 (by decide),
          TailPointFilter.pointAvoid b s 2048 149 (by decide)⟩
      exact TailPointFilter.atom b s outer (by decide +kernel) hm (by decide +kernel) off hc
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) bd get
  apply A1563Cut34.transport
  · rw [show A1563Cut34.u (62+64*s)=Base0A11Cut205.a p by unfold A1563Cut34.u Base0A11Cut205.a p; omega]
    apply Base0A11Cut205.transferViaB
    rw [show Base0A11Cut205.b p=b.at s by
      change Base0A11Cut205.b p=327617794483+334731302496*s
      unfold Base0A11Cut205.b p
      omega]
    exact hb
  · rw [show A1563Cut34.v (62+64*s)=10342661750779+10567230160896*s by unfold A1563Cut34.v; omega]
    exact paid 16384 ⟨10342661750779,10567230160896⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
#print axioms branch
end TailCut34Branch205Odd
