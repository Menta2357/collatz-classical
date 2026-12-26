import TailVecinos13
namespace TailVecinos12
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



theorem r1 (t outer : Nat) (slack : Slack 512 outer ((⟨4094,24576⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨4094,24576⟩ : Prog).at t) := by
  let root : Prog := ⟨4094,24576⟩
  let end11 : Prog := ⟨177146,1062882⟩
  let end10 : Prog := ⟨59048,354294⟩
  let u : Prog := ⟨884709,5308416⟩
  have tu := paid 512 u root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let v : Prog := ⟨110587,663552⟩
  have tv := paid 512 v root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p : Prog := ⟨49137,294912⟩
  have tp := paid 512 p root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let q : Prog := ⟨442239,2654208⟩
  have tq := paid 512 q root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let r : Prog := ⟨589651,3538944⟩
  have tr := paid 512 r root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 12 end11 0 (by decide +kernel) t
  have m1 := shift_meet end11 0 (xp u) 15 (by decide +kernel) t
  have m2 := shift_meet (yp u) 13 (xp v) 10 (by decide +kernel) t
  have m3 := shift_meet (yp v) 12 end10 0 (by decide +kernel) t
  rw [xp_at] at m0 m1
  rw [yp_at,xp_at] at m2
  rw [yp_at] at m3
  have c10 := m3 (tv (m2 (tu (m1 (m0 hx)))))
  have n0 := shift_meet end10 0 (xp p) 14 (by decide +kernel) t
  have n1 := shift_meet (yp p) 0 (xp q) 0 (by decide +kernel) t
  have n2 := shift_meet (yp q) 14 (xp r) 16 (by decide +kernel) t
  have n3 := shift_meet (yp r) 11 (yp root) 7 (by decide +kernel) t
  rw [xp_at] at n0
  rw [yp_at,xp_at] at n1 n2
  rw [yp_at,yp_at] at n3
  exact n3 (tr (n2 (tq (n1 (tp (n0 c10))))))
theorem r3 (t outer : Nat) (slack : Slack 512 outer ((⟨12286,24576⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨12286,24576⟩ : Prog).at t) := by
  let root : Prog := ⟨12286,24576⟩
  let end11 : Prog := ⟨531440,1062882⟩
  let end10 : Prog := ⟨177146,354294⟩
  let u : Prog := ⟨2654181,5308416⟩
  have tu := paid 512 u root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let v : Prog := ⟨331771,663552⟩
  have tv := paid 512 v root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p : Prog := ⟨147441,294912⟩
  have tp := paid 512 p root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let q : Prog := ⟨1326975,2654208⟩
  have tq := paid 512 q root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let r : Prog := ⟨1769299,3538944⟩
  have tr := paid 512 r root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 12 end11 0 (by decide +kernel) t
  have m1 := shift_meet end11 0 (xp u) 15 (by decide +kernel) t
  have m2 := shift_meet (yp u) 13 (xp v) 10 (by decide +kernel) t
  have m3 := shift_meet (yp v) 12 end10 0 (by decide +kernel) t
  rw [xp_at] at m0 m1
  rw [yp_at,xp_at] at m2
  rw [yp_at] at m3
  have c10 := m3 (tv (m2 (tu (m1 (m0 hx)))))
  have n0 := shift_meet end10 0 (xp p) 14 (by decide +kernel) t
  have n1 := shift_meet (yp p) 0 (xp q) 0 (by decide +kernel) t
  have n2 := shift_meet (yp q) 14 (xp r) 16 (by decide +kernel) t
  have n3 := shift_meet (yp r) 11 (yp root) 7 (by decide +kernel) t
  rw [xp_at] at n0
  rw [yp_at,xp_at] at n1 n2
  rw [yp_at,yp_at] at n3
  exact n3 (tr (n2 (tq (n1 (tp (n0 c10))))))
theorem r5 (t outer : Nat) (slack : Slack 512 outer ((⟨20478,24576⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨20478,24576⟩ : Prog).at t) := by
  let root : Prog := ⟨20478,24576⟩
  let end11 : Prog := ⟨885734,1062882⟩
  let end10 : Prog := ⟨295244,354294⟩
  let u : Prog := ⟨4423653,5308416⟩
  have tu := paid 512 u root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let v : Prog := ⟨552955,663552⟩
  have tv := paid 512 v root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p : Prog := ⟨655321,786432⟩
  have tp := paid 512 p root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let q : Prog := ⟨5897895,7077888⟩
  have tq := paid 512 q root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let r : Prog := ⟨2948947,3538944⟩
  have tr := paid 512 r root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 12 end11 0 (by decide +kernel) t
  have m1 := shift_meet end11 0 (xp u) 15 (by decide +kernel) t
  have m2 := shift_meet (yp u) 13 (xp v) 10 (by decide +kernel) t
  have m3 := shift_meet (yp v) 12 end10 0 (by decide +kernel) t
  rw [xp_at] at m0 m1
  rw [yp_at,xp_at] at m2
  rw [yp_at] at m3
  have c10 := m3 (tv (m2 (tu (m1 (m0 hx)))))
  have n0 := shift_meet end10 0 (xp p) 17 (by decide +kernel) t
  have n1 := shift_meet (yp p) 0 (xp q) 0 (by decide +kernel) t
  have n2 := shift_meet (yp q) 11 (xp r) 10 (by decide +kernel) t
  have n3 := shift_meet (yp r) 11 (yp root) 7 (by decide +kernel) t
  rw [xp_at] at n0
  rw [yp_at,xp_at] at n1 n2
  rw [yp_at,yp_at] at n3
  exact n3 (tr (n2 (tq (n1 (tp (n0 c10))))))
#print axioms r1
#print axioms r3
#print axioms r5
end TailVecinos12
