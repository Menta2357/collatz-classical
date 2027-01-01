import Tail205Exceptional
namespace TailEarly343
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



theorem all (t outer : Nat) (slack : Slack 1048576 outer (Base0A11855.a t)) (get : Get outer) : Transfer (Base0A11855.a t) := by
  let root : Prog := ⟨343,512⟩
  apply Base0A11855.transferViaB
  apply Base0A11855.transferBOfAux
  · let target : Prog := ⟨74296,110592⟩
    change Transfer (target.at t)
    let p0 : Prog := ⟨396249,589824⟩
    have t0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
    let p1 : Prog := ⟨1783123,2654208⟩
    have t1 := paid 1048576 p1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
    intro hx
    have m0 := shift_meet (xp target) 2 (xp p0) 6 (by decide +kernel) t
    have m1 := shift_meet (yp p0) 5 (xp p1) 4 (by decide +kernel) t
    have m2 := shift_meet (yp p1) 7 (yp target) 4 (by decide +kernel) t
    rw [xp_at,xp_at] at m0
    rw [yp_at,xp_at] at m1
    rw [yp_at,yp_at] at m2
    exact m2 (t1 (m1 (t0 (m0 hx))))
  · let pa : Prog := ⟨594373,884736⟩
    have ta := paid 1048576 pa root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
    exact ta
  · let target : Prog := ⟨64192372,95551488⟩
    change Transfer (target.at t)
    let p0 : Prog := ⟨114119773,169869312⟩
    have t0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
    intro hx
    have m0 := shift_meet (xp target) 2 (xp p0) 6 (by decide +kernel) t
    have m1 := shift_meet (yp p0) 4 (yp target) 0 (by decide +kernel) t
    rw [xp_at,xp_at] at m0
    rw [yp_at,yp_at] at m1
    exact m1 (t0 (m0 hx))
  · let pa : Prog := ⟨37147,55296⟩
    have ta := paid 1048576 pa root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
    exact ta
  · have eq : Base0A11855.u4 t=Base0A11443.a (290+432*t) := by unfold Base0A11855.u4 Base0A11443.a; omega
    rw [eq]
    apply Base0A11443.transferViaB
    let pa : Prog := ⟨297181,442368⟩
    have ta := paid 1048576 pa root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
    have e : Base0A11443.b (290+432*t)=pa.at t := by unfold Base0A11443.b pa Prog.at; dsimp only; omega
    rw [e]
    exact ta
  · let pa : Prog := ⟨1188697,1769472⟩
    have ta := paid 1048576 pa root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
    exact ta
  · let pa : Prog := ⟨27859,41472⟩
    have ta := paid 1048576 pa root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
    exact ta
  · let pa : Prog := ⟨18571,27648⟩
    have ta := paid 1048576 pa root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
    exact ta
  · let target : Prog := ⟨83572,124416⟩
    change Transfer (target.at t)
    let p0 : Prog := ⟨148573,221184⟩
    have t0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
    intro hx
    have m0 := shift_meet (xp target) 2 (xp p0) 6 (by decide +kernel) t
    have m1 := shift_meet (yp p0) 4 (yp target) 0 (by decide +kernel) t
    rw [xp_at,xp_at] at m0
    rw [yp_at,yp_at] at m1
    exact m1 (t0 (m0 hx))
  · let target : Prog := ⟨74284,110592⟩
    change Transfer (target.at t)
    let p0 : Prog := ⟨132061,196608⟩
    have t0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
    intro hx
    have m0 := shift_meet (xp target) 2 (xp p0) 6 (by decide +kernel) t
    have m1 := shift_meet (yp p0) 4 (yp target) 0 (by decide +kernel) t
    rw [xp_at,xp_at] at m0
    rw [yp_at,yp_at] at m1
    exact m1 (t0 (m0 hx))
  · let target : Prog := ⟨1188552,1769472⟩
    change Transfer (target.at t)
    let p0 : Prog := ⟨222853,331776⟩
    have t0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
    let p1 : Prog := ⟨2005683,2985984⟩
    have t1 := paid 1048576 p1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
    intro hx
    have m0 := shift_meet (xp target) 4 (xp p0) 0 (by decide +kernel) t
    have m1 := shift_meet (yp p0) 0 (xp p1) 0 (by decide +kernel) t
    have m2 := shift_meet (yp p1) 10 (yp target) 14 (by decide +kernel) t
    rw [xp_at,xp_at] at m0
    rw [yp_at,xp_at] at m1
    rw [yp_at,yp_at] at m2
    exact m2 (t1 (m1 (t0 (m0 hx))))
  · let target : Prog := ⟨1128196,1679616⟩
    change Transfer (target.at t)
    let p0 : Prog := ⟨8451931,12582912⟩
    have t0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
    intro hx
    have m0 := shift_meet (xp target) 2 (xp p0) 16 (by decide +kernel) t
    have m1 := shift_meet (yp p0) 14 (yp target) 0 (by decide +kernel) t
    rw [xp_at,xp_at] at m0
    rw [yp_at,yp_at] at m1
    exact m1 (t0 (m0 hx))
  · let target : Prog := ⟨222852,331776⟩
    change Transfer (target.at t)
    let p0 : Prog := ⟨2112979,3145728⟩
    have t0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
    let p1 : Prog := ⟨264121,393216⟩
    have t1 := paid 1048576 p1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
    intro hx
    have m0 := shift_meet (xp target) 8 (xp p0) 16 (by decide +kernel) t
    have m1 := shift_meet (yp p0) 9 (xp p1) 6 (by decide +kernel) t
    have m2 := shift_meet (yp p1) 5 (yp target) 0 (by decide +kernel) t
    rw [xp_at,xp_at] at m0
    rw [yp_at,xp_at] at m1
    rw [yp_at,yp_at] at m2
    exact m2 (t1 (m1 (t0 (m0 hx))))
#print axioms all
end TailEarly343
