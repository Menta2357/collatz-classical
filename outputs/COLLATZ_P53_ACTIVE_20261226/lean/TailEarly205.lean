import Tail1917Scope
namespace TailEarly205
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



private theorem cheaper (p root : Prog) (t : Nat)
    (wt : AutoRank.high weights522 p.a p.d=1) (ba : p.a<root.a) (bd : p.d≤root.d) : newRank (p.at t)<newRank (root.at t) := by
  have hi := AutoRank.upper weights522 p.a p.d t
  rw [wt] at hi
  have hi' := Nat.mul_le_mul_right (2*p.at t+1) hi
  rw [Nat.one_mul] at hi'
  have lo := Nat.mul_le_mul_right (2*root.at t+1) (show 1≤AutoRank.wt weights522 (root.at t) from AutoRank.baseBound _ _)
  rw [Nat.one_mul] at lo
  have sb : p.at t<root.at t := Nat.add_lt_add_of_lt_of_le ba (Nat.mul_le_mul_right t bd)
  unfold newRank AutoRank.rank
  exact Nat.lt_of_le_of_lt hi' (Nat.lt_of_lt_of_le (by omega) lo)
theorem phase443 (q : Nat) (ih : ∀ j, newRank j<newRank (Base0A11443.a q) → Transfer j) : Transfer (Base0A11443.a q) := by
  let root : Prog := ⟨443,2048⟩
  let p : Prog := ⟨221,1024⟩
  exact Base0A11443.transferViaB q (ih _ (cheaper p root q (by decide +kernel) (by decide) (by decide)))
theorem even205 (q : Nat) (h : q%64≠46) (ih : ∀ j, newRank j<newRank (Base0A11Cut205.a (2*q)) → Transfer j) : Transfer (Base0A11Cut205.a (2*q)) := by
  let r := q%64
  let u := q/64
  let root : Prog := ⟨205+512*r,32768⟩
  let p : Prog := ⟨115+288*r,18432⟩
  have eq : q=r+64*u := by unfold r u; omega
  have e0 : Base0A11Cut205.a (2*q)=root.at u := by unfold Base0A11Cut205.a root Prog.at; dsimp only; omega
  have e1 : Base0A11Cut205.b (2*q)=p.at u := by unfold Base0A11Cut205.b p Prog.at; dsimp only; omega
  have w : ∀ x : Fin 64, x.val≠46 → AutoRank.high weights522 (115+288*x.val) 18432=1 := by decide +kernel
  apply Base0A11Cut205.transferViaB
  rw [e1]
  apply ih
  rw [e0]
  exact cheaper p root u (w ⟨r,Nat.mod_lt _ (by decide)⟩ h) (by unfold p root; dsimp only; omega) (by unfold p root; dsimp only; omega)

private def root259 (r : Nat) : Prog := ⟨461+1024*r,16384⟩
private def leaf519 (r : Nat) : Prog := ⟨519+1152*r,18432⟩
private theorem ordinary519 (v outer : Nat) (h : v%16≠12) (slack : Slack 32768 outer (461+1024*v)) (get : Get outer) : Transfer (519+1152*v) := by
  let r := v%16
  let u := v/16
  have eq : v=r+16*u := by unfold r u; omega
  have hr : r≠12 := h
  have ok : ∀ r : Fin 16, r.val≠12 → Q19Exact.checkLeaf (leaf519 r.val) ∧ Q19Exact.separate (leaf519 r.val) ∧ Q19Exact.neq (leaf519 r.val) 167 ∧ Q19Exact.neq (leaf519 r.val) 1021 ∧ AvoidGate (leaf519 r.val).a (leaf519 r.val).d ∧ AutoRank.high weights522 (leaf519 r.val).a (leaf519 r.val).d=1 ∧ (leaf519 r.val).a≤32768*(root259 r.val).a ∧ (leaf519 r.val).d≤32768*(root259 r.val).d := by decide +kernel
  obtain ⟨ok,sep,n167,n1021,g,w,ba,bd⟩ := ok ⟨r, Nat.mod_lt _ (by decide)⟩ hr
  have e0 : (root259 r).at u=461+1024*v := by unfold root259 Prog.at; dsimp only; omega
  have e1 : (leaf519 r).at u=519+1152*v := by unfold leaf519 Prog.at; dsimp only; omega
  rw [←e0] at slack
  rw [←e1]
  exact paid 32768 _ _ _ _ ok sep n167 n1021 g w (by decide) ba bd slack get
private theorem fixedPay (root p : Prog) (v outer : Nat) (slack : Slack 32768 outer (root.at v)) (get : Get outer)
    (ok : Q19Exact.checkLeaf p) (sep : Q19Exact.separate p) (n167 : Q19Exact.neq p 167) (n1021 : Q19Exact.neq p 1021)
    (gate : AvoidGate p.a p.d) (wt : AutoRank.high weights522 p.a p.d=1)
    (ba : p.a≤32768*root.a) (bd : p.d≤32768*root.d) : Transfer (p.at v) :=
  paid 32768 p root v outer ok sep n167 n1021 gate wt (by decide) ba bd slack get
private theorem exceptional519 (v outer : Nat) (h : v%16=12) (slack : Slack 32768 outer (461+1024*v)) (get : Get outer) : Transfer (519+1152*v) := by
  let u := v/16
  have eq : v=12+16*u := by unfold u; omega
  have ep : 519+1152*v=7+2048*(7+9*u) := by omega
  let root : Prog := ⟨12749,16384⟩
  have er : root.at u=461+1024*v := by unfold root Prog.at; dsimp only; omega
  rw [←er] at slack
  rw [ep]
  intro hx
  let p0 : Prog := ⟨2065521,2654208⟩
  have t0 := fixedPay root p0 u outer slack get (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 
  have e0 : p0.at u=1137+294912*(7+9*u) := by unfold p0 Prog.at; dsimp only; omega
  rw [e0] at t0
  let p1 : Prog := ⟨88128925,113246208⟩
  have t1 := fixedPay root p1 u outer slack get (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 
  have e1 : p1.at u=48541+12582912*(7+9*u) := by unfold p1 Prog.at; dsimp only; omega
  rw [e1] at t1
  let p2 : Prog := ⟨83653627,107495424⟩
  have t2 := fixedPay root p2 u outer slack get (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 
  have e2 : p2.at u=46075+11943936*(7+9*u) := by unfold p2 Prog.at; dsimp only; omega
  rw [e2] at t2
  let p3 : Prog := ⟨580927,746496⟩
  have t3 := fixedPay root p3 u outer slack get (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 
  have e3 : p3.at u=319+82944*(7+9*u) := by unfold p3 Prog.at; dsimp only; omega
  rw [e3] at t3
  let p4 : Prog := ⟨264386533,339738624⟩
  have t4 := fixedPay root p4 u outer slack get (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 
  have e4 : p4.at u=145381+37748736*(7+9*u) := by unfold p4 Prog.at; dsimp only; omega
  rw [e4] at t4
  let p5 : Prog := ⟨4131037,5308416⟩
  have t5 := fixedPay root p5 u outer slack get (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 
  have e5 : p5.at u=2269+589824*(7+9*u) := by unfold p5 Prog.at; dsimp only; omega
  rw [e5] at t5
  have x0 := (P53Three.meeting (P53Repair677.path0_0 (7+9*u)) (P53Repair677.path0_1 (7+9*u))).mp hx
  have x1 := (P53Three.meeting (P53Repair677.path0_2 (7+9*u)) (P53Repair677.path0_3 (7+9*u))).mp (t0 x0)
  have x2 := (P53Three.meeting (P53Repair677.path0_4 (7+9*u)) (P53Repair677.path0_5 (7+9*u))).mp (t1 x1)
  have x3 := (P53Three.meeting (P53Repair677.path0_6 (7+9*u)) (P53Repair677.path0_7 (7+9*u))).mp (t2 x2)
  have x4 := (P53Three.meeting (P53Repair677.path0_8 (7+9*u)) (P53Repair677.path0_9 (7+9*u))).mp (t3 x3)
  have x5 := (P53Three.meeting (P53Repair677.path0_10 (7+9*u)) (P53Repair677.path0_11 (7+9*u))).mp (t4 x4)
  have x6 := (P53Three.meeting (P53Repair677.path0_12 (7+9*u)) (P53Repair677.path0_13 (7+9*u))).mp (t5 x5)
  exact x6
theorem odd259 (v outer : Nat) (slack : Slack 32768 outer (Base0A11Cut205.a (1+4*v))) (get : Get outer) : Transfer (Base0A11Cut205.a (1+4*v)) := by
  let root : Prog := ⟨461,1024⟩
  have er : root.at v=Base0A11Cut205.a (1+4*v) := by unfold root Prog.at Base0A11Cut205.a; dsimp only; omega
  rw [←er] at slack
  apply Base0A11Cut205.transferViaB
  have eb : Base0A11Cut205.b (1+4*v)=259+576*v := by unfold Base0A11Cut205.b; omega
  rw [eb]
  have t0 : Transfer (519+1152*v) := by
    change Slack 32768 outer (461+1024*v) at slack
    by_cases h : v%16=12
    · exact exceptional519 v outer h slack get
    · exact ordinary519 v outer h slack get
  let p1 : Prog := ⟨9355,20736⟩
  have t1 := fixedPay root p1 v outer slack get (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 
  let p2 : Prog := ⟨7185241,15925248⟩
  have t2 := fixedPay root p2 v outer slack get (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 
  let p3 : Prog := ⟨168403,373248⟩
  have t3 := fixedPay root p3 v outer slack get (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 
  let p4 : Prog := ⟨88699,196608⟩
  have t4 := fixedPay root p4 v outer slack get (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 
  let p5 : Prog := ⟨1419193,3145728⟩
  have t5 := fixedPay root p5 v outer slack get (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 
  intro hx
  have x0 := (P53Three.meeting (P53M32.row259P00 v) (P53M32.row259P01 v)).mp hx
  have y0 := t0 x0
  have x1 := (P53Three.meeting (P53M32.row259P02 v) (P53M32.row259P03 v)).mp y0
  have y1 := t1 x1
  have x2 := (P53Three.meeting (P53M32.row259P04 v) (P53M32.row259P05 v)).mp y1
  have y2 := t2 x2
  have x3 := (P53Three.meeting (P53M32.row259P06 v) (P53M32.row259P07 v)).mp y2
  have y3 := t3 x3
  have x4 := (P53Three.meeting (P53M32.row259P08 v) (P53M32.row259P09 v)).mp y3
  have y4 := t4 x4
  have x5 := (P53Three.meeting (P53M32.row259P10 v) (P53M32.row259P11 v)).mp y4
  have y5 := t5 x5
  exact (P53Three.meeting (P53M32.row259P12 v) (P53M32.row259P13 v)).mp y5
theorem odd547 (v outer : Nat) (slack : Slack 32768 outer (Base0A11Cut205.a (3+4*v))) (get : Get outer) : Transfer (Base0A11Cut205.a (3+4*v)) := by
  let root : Prog := ⟨973,1024⟩
  have er : root.at v=Base0A11Cut205.a (3+4*v) := by unfold root Prog.at Base0A11Cut205.a; dsimp only; omega
  rw [←er] at slack
  apply Base0A11Cut205.transferViaB
  have eb : Base0A11Cut205.b (3+4*v)=547+576*v := by unfold Base0A11Cut205.b; omega
  rw [eb]
  let p0 : Prog := ⟨93499,98304⟩
  have t0 := fixedPay root p0 v outer slack get (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 
  let p1 : Prog := ⟨4487995,4718592⟩
  have t1 := fixedPay root p1 v outer slack get (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 
  let p2 : Prog := ⟨631123,663552⟩
  have t2 := fixedPay root p2 v outer slack get (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 
  let p3 : Prog := ⟨70123,73728⟩
  have t3 := fixedPay root p3 v outer slack get (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 
  let p4 : Prog := ⟨420741,442368⟩
  have t4 := fixedPay root p4 v outer slack get (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 
  let p5 : Prog := ⟨2243955,2359296⟩
  have t5 := fixedPay root p5 v outer slack get (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 
  let p6 : Prog := ⟨140241,147456⟩
  have t6 := fixedPay root p6 v outer slack get (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 
  let p7 : Prog := ⟨3786525,3981312⟩
  have t7 := fixedPay root p7 v outer slack get (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 
  let p8 : Prog := ⟨1682899,1769472⟩
  have t8 := fixedPay root p8 v outer slack get (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 
  intro hx
  have x0 := (P53Three.meeting (P53M32.row547P00 v) (P53M32.row547P01 v)).mp hx
  have y0 := t0 x0
  have x1 := (P53Three.meeting (P53M32.row547P02 v) (P53M32.row547P03 v)).mp y0
  have y1 := t1 x1
  have x2 := (P53Three.meeting (P53M32.row547P04 v) (P53M32.row547P05 v)).mp y1
  have y2 := t2 x2
  have x3 := (P53Three.meeting (P53M32.row547P06 v) (P53M32.row547P07 v)).mp y2
  have y3 := t3 x3
  have x4 := (P53Three.meeting (P53M32.row547P08 v) (P53M32.row547P09 v)).mp y3
  have y4 := t4 x4
  have x5 := (P53Three.meeting (P53M32.row547P10 v) (P53M32.row547P11 v)).mp y4
  have y5 := t5 x5
  have x6 := (P53Three.meeting (P53M32.row547P12 v) (P53M32.row547P13 v)).mp y5
  have y6 := t6 x6
  have x7 := (P53Three.meeting (P53M32.row547P14 v) (P53M32.row547P15 v)).mp y6
  have y7 := t7 x7
  have x8 := (P53Three.meeting (P53M32.row547P16 v) (P53M32.row547P17 v)).mp y7
  have y8 := t8 x8
  exact (P53Three.meeting (P53M32.row547P18 v) (P53M32.row547P19 v)).mp y8

#print axioms phase443
#print axioms even205
#print axioms odd259
#print axioms odd547
end TailEarly205
