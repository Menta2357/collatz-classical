import TailEarly205
namespace Tail205Exceptional
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
open TailBudget (Slack)
open JointGate92V7Last22Guard (AvoidGate)
open PortNightSeparation (oldRows)
open GapSeven205Compose (masks)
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



theorem r6 (v outer : Nat) (slack : Slack 32768 outer (Base0A11Cut205.a (2*(46+64*(0+3*v))))) (get : Get outer) :
    Transfer (Base0A11Cut205.a (2*(46+64*(0+3*v)))) := by
  let root : Prog := ⟨23757,98304⟩
  have er : root.at v=Base0A11Cut205.a (2*(46+64*(0+3*v))) := by unfold root Prog.at Base0A11Cut205.a; dsimp only; omega
  rw [←er] at slack
  apply Base0A11Cut205.transferViaB
  have eb : Base0A11Cut205.b (2*(46+64*(0+3*v)))=13363+55296*v := by unfold Base0A11Cut205.b; omega
  rw [eb]
  let p0 : Prog := ⟨1710601,7077888⟩
  have t0 := paid 32768 p0 root v outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨962209,3981312⟩
  have t1 := paid 32768 p1 root v outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨106911,442368⟩
  have t2 := paid 32768 p2 root v outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have step0 := (P53Three.meeting (P53Pair.row6mod27P00 v) (P53Pair.row6mod27P01 v)).mp hx
  have step1 := (P53Three.meeting (P53Pair.row6mod27P02 v) (P53Pair.row6mod27P03 v)).mp
    (t0 step0)
  have step2 := (P53Three.meeting (P53Pair.row6mod27P04 v) (P53Pair.row6mod27P05 v)).mp
    (t1 step1)
  exact (P53Three.meeting (P53Pair.row6mod27P06 v) (P53Pair.row6mod27P07 v)).mp
    (t2 step2)
theorem r15 (v outer : Nat) (slack : Slack 32768 outer (Base0A11Cut205.a (2*(46+64*(1+3*v))))) (get : Get outer) :
    Transfer (Base0A11Cut205.a (2*(46+64*(1+3*v)))) := by
  let root : Prog := ⟨56525,98304⟩
  have er : root.at v=Base0A11Cut205.a (2*(46+64*(1+3*v))) := by unfold root Prog.at Base0A11Cut205.a; dsimp only; omega
  rw [←er] at slack
  apply Base0A11Cut205.transferViaB
  have eb : Base0A11Cut205.b (2*(46+64*(1+3*v)))=31795+55296*v := by unfold Base0A11Cut205.b; omega
  rw [eb]
  let p0 : Prog := ⟨4069897,7077888⟩
  have t0 := paid 32768 p0 root v outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨2289313,3981312⟩
  have t1 := paid 32768 p1 root v outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨254367,442368⟩
  have t2 := paid 32768 p2 root v outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have step0 := (P53Three.meeting (P53Pair.row15mod27P00 v) (P53Pair.row15mod27P01 v)).mp hx
  have step1 := (P53Three.meeting (P53Pair.row15mod27P02 v) (P53Pair.row15mod27P03 v)).mp
    (t0 step0)
  have step2 := (P53Three.meeting (P53Pair.row15mod27P04 v) (P53Pair.row15mod27P05 v)).mp
    (t1 step1)
  exact (P53Three.meeting (P53Pair.row15mod27P06 v) (P53Pair.row15mod27P07 v)).mp
    (t2 step2)
theorem r24 (v outer : Nat) (slack : Slack 32768 outer (Base0A11Cut205.a (2*(46+64*(2+3*v))))) (get : Get outer) :
    Transfer (Base0A11Cut205.a (2*(46+64*(2+3*v)))) := by
  let root : Prog := ⟨89293,98304⟩
  have er : root.at v=Base0A11Cut205.a (2*(46+64*(2+3*v))) := by unfold root Prog.at Base0A11Cut205.a; dsimp only; omega
  rw [←er] at slack
  apply Base0A11Cut205.transferViaB
  have eb : Base0A11Cut205.b (2*(46+64*(2+3*v)))=50227+55296*v := by unfold Base0A11Cut205.b; omega
  rw [eb]
  let p0 : Prog := ⟨1428697,1572864⟩
  have t0 := paid 32768 p0 root v outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let pa : Prog := ⟨6429139,7077888⟩
  have ta := paid 32768 pa root v outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let pb : Prog := ⟨301365,331776⟩
  have tb := paid 32768 pb root v outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  have t1 : Transfer (1017109+1119744*v) := by
    let j : Prog := ⟨1017109,1119744⟩
    change Transfer (j.at v)
    intro hx
    have m0 := shift_meet (xp j) 5 (xp pa) 14 (by decide +kernel) v
    have m1 := shift_meet (yp pa) 9 (xp pb) 3 (by decide +kernel) v
    have m2 := shift_meet (yp pb) 11 (yp j) 8 (by decide +kernel) v
    rw [xp_at,xp_at] at m0
    rw [yp_at,xp_at] at m1
    rw [yp_at,yp_at] at m2
    exact m2 (tb (m1 (ta (m0 hx))))
  let p2 : Prog := ⟨1607283,1769472⟩
  have t2 := paid 32768 p2 root v outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have step0 := (P53Three.meeting (P53Pair.row24mod27P00 v) (P53Pair.row24mod27P01 v)).mp hx
  have step1 := (P53Three.meeting (P53Pair.row24mod27P02 v) (P53Pair.row24mod27P03 v)).mp
    (t0 step0)
  have step2 := (P53Three.meeting (P53Pair.row24mod27P04 v) (P53Pair.row24mod27P05 v)).mp
    (t1 step1)
  exact (P53Three.meeting (P53Pair.row24mod27P06 v) (P53Pair.row24mod27P07 v)).mp
    (t2 step2)
#print axioms r6
#print axioms r15
#print axioms r24
end Tail205Exceptional
