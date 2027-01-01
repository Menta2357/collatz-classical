import TailVecinos11_10Scope
namespace TailVecinos9_8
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



theorem h9_1 (t outer : Nat) (slack : Slack 1048576 outer ((⟨510,3072⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨510,3072⟩ : Prog).at t) := by
  let root : Prog := ⟨510,3072⟩
  let end7 : Prog := ⟨2186,13122⟩
  let end8 : Prog := ⟨6560,39366⟩
  let u8_0 : Prog := ⟨49125,294912⟩
  have tu8_0 := paid 1048576 u8_0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let u8_1 : Prog := ⟨6139,36864⟩
  have tu8_1 := paid 1048576 u8_1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p0 : Prog := ⟨16345,98304⟩
  have tp0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨147111,884736⟩
  have tp1 := paid 1048576 p1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨73555,442368⟩
  have tp2 := paid 1048576 p2 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 9 end8 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c8 := m0 hx
  have u8_m0 := shift_meet end8 0 (xp u8_0) 14 (by decide +kernel) t
  rw [xp_at] at u8_m0
  have u8_m1 := shift_meet (yp u8_0) 13 (xp u8_1) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at u8_m1
  have u8_m2 := shift_meet (yp u8_1) 11 end7 0 (by decide +kernel) t
  rw [yp_at] at u8_m2
  have c7 := (u8_m2 (tu8_1 (u8_m1 (tu8_0 (u8_m0 c8)))))
  have pm0 := shift_meet end7 0 (xp p0) 14 (by decide +kernel) t
  rw [xp_at] at pm0
  have pm1 := shift_meet (yp p0) 0 (xp p1) 0 (by decide +kernel) t
  rw [yp_at,xp_at] at pm1
  have pm2 := shift_meet (yp p1) 11 (xp p2) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at pm2
  have pm3 := shift_meet (yp p2) 11 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at pm3
  have result := (pm3 (tp2 (pm2 (tp1 (pm1 (tp0 (pm0 c7)))))))
  exact result
theorem h9_9 (t outer : Nat) (slack : Slack 1048576 outer ((⟨4606,9216⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨4606,9216⟩ : Prog).at t) := by
  let root : Prog := ⟨4606,9216⟩
  let end7 : Prog := ⟨19682,39366⟩
  let end8 : Prog := ⟨59048,118098⟩
  let u8_0 : Prog := ⟨663525,1327104⟩
  have tu8_0 := paid 1048576 u8_0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let u8_1 : Prog := ⟨82939,165888⟩
  have tu8_1 := paid 1048576 u8_1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p0 : Prog := ⟨147417,294912⟩
  have tp0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨1326759,2654208⟩
  have tp1 := paid 1048576 p1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨663379,1327104⟩
  have tp2 := paid 1048576 p2 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 9 end8 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c8 := m0 hx
  have u8_m0 := shift_meet end8 0 (xp u8_0) 13 (by decide +kernel) t
  rw [xp_at] at u8_m0
  have u8_m1 := shift_meet (yp u8_0) 13 (xp u8_1) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at u8_m1
  have u8_m2 := shift_meet (yp u8_1) 10 end7 0 (by decide +kernel) t
  rw [yp_at] at u8_m2
  have c7 := (u8_m2 (tu8_1 (u8_m1 (tu8_0 (u8_m0 c8)))))
  have pm0 := shift_meet end7 0 (xp p0) 14 (by decide +kernel) t
  rw [xp_at] at pm0
  have pm1 := shift_meet (yp p0) 0 (xp p1) 0 (by decide +kernel) t
  rw [yp_at,xp_at] at pm1
  have pm2 := shift_meet (yp p1) 11 (xp p2) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at pm2
  have pm3 := shift_meet (yp p2) 11 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at pm3
  have result := (pm3 (tp2 (pm2 (tp1 (pm1 (tp0 (pm0 c7)))))))
  exact result
theorem h9_15 (t outer : Nat) (slack : Slack 1048576 outer ((⟨7678,9216⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨7678,9216⟩ : Prog).at t) := by
  let root : Prog := ⟨7678,9216⟩
  let end8 : Prog := ⟨98414,118098⟩
  let p0 : Prog := ⟨1279,1536⟩
  have tp0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨1474333,1769472⟩
  have tp1 := paid 1048576 p1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨62904921,75497472⟩
  have tp2 := paid 1048576 p2 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 9 end8 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c8 := m0 hx
  have pm0 := shift_meet end8 0 (xp p0) 8 (by decide +kernel) t
  rw [xp_at] at pm0
  have pm1 := shift_meet (yp p0) 7 (xp p1) 14 (by decide +kernel) t
  rw [yp_at,xp_at] at pm1
  have pm2 := shift_meet (yp p1) 11 (xp p2) 18 (by decide +kernel) t
  rw [yp_at,xp_at] at pm2
  have pm3 := shift_meet (yp p2) 23 (yp root) 10 (by decide +kernel) t
  rw [yp_at,yp_at] at pm3
  have result := (pm3 (tp2 (pm2 (tp1 (pm1 (tp0 (pm0 c8)))))))
  exact result
theorem h9_5 (t outer : Nat) (slack : Slack 1048576 outer ((⟨2558,9216⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨2558,9216⟩ : Prog).at t) := by
  let root : Prog := ⟨2558,9216⟩
  let end8 : Prog := ⟨32804,118098⟩
  let p0 : Prog := ⟨1705,6144⟩
  have tp0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨13645,49152⟩
  have tp1 := paid 1048576 p1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨13974571,50331648⟩
  have tp2 := paid 1048576 p2 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 9 end8 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c8 := m0 hx
  have pm0 := shift_meet end8 0 (xp p0) 10 (by decide +kernel) t
  rw [xp_at] at pm0
  have pm1 := shift_meet (yp p0) 0 (xp p1) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at pm1
  have pm2 := shift_meet (yp p1) 14 (xp p2) 24 (by decide +kernel) t
  rw [yp_at,xp_at] at pm2
  have pm3 := shift_meet (yp p2) 23 (yp root) 9 (by decide +kernel) t
  rw [yp_at,yp_at] at pm3
  have result := (pm3 (tp2 (pm2 (tp1 (pm1 (tp0 (pm0 c8)))))))
  exact result
theorem h9_11 (t outer : Nat) (slack : Slack 1048576 outer ((⟨5630,9216⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨5630,9216⟩ : Prog).at t) := by
  let root : Prog := ⟨5630,9216⟩
  let end8 : Prog := ⟨72170,118098⟩
  let p0 : Prog := ⟨1407,2304⟩
  have tp0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨7507,12288⟩
  have tp1 := paid 1048576 p1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨60061,98304⟩
  have tp2 := paid 1048576 p2 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 9 end8 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c8 := m0 hx
  have pm0 := shift_meet end8 0 (xp p0) 7 (by decide +kernel) t
  rw [xp_at] at pm0
  have pm1 := shift_meet (yp p0) 0 (xp p1) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at pm1
  have pm2 := shift_meet (yp p1) 0 (xp p2) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at pm2
  have pm3 := shift_meet (yp p2) 12 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at pm3
  have result := (pm3 (tp2 (pm2 (tp1 (pm1 (tp0 (pm0 c8)))))))
  exact result
theorem h9_17 (t outer : Nat) (slack : Slack 1048576 outer ((⟨8702,9216⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨8702,9216⟩ : Prog).at t) := by
  let root : Prog := ⟨8702,9216⟩
  let end7 : Prog := ⟨37178,39366⟩
  let end8 : Prog := ⟨111536,118098⟩
  let u8_0 : Prog := ⟨835557,884736⟩
  have tu8_0 := paid 1048576 u8_0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let u8_1 : Prog := ⟨104443,110592⟩
  have tu8_1 := paid 1048576 u8_1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p0 : Prog := ⟨185659,196608⟩
  have tp0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨234975,248832⟩
  have tp1 := paid 1048576 p1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨1253203,1327104⟩
  have tp2 := paid 1048576 p2 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 9 end8 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c8 := m0 hx
  have u8_m0 := shift_meet end8 0 (xp u8_0) 14 (by decide +kernel) t
  rw [xp_at] at u8_m0
  have u8_m1 := shift_meet (yp u8_0) 13 (xp u8_1) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at u8_m1
  have u8_m2 := shift_meet (yp u8_1) 11 end7 0 (by decide +kernel) t
  rw [yp_at] at u8_m2
  have c7 := (u8_m2 (tu8_1 (u8_m1 (tu8_0 (u8_m0 c8)))))
  have pm0 := shift_meet end7 0 (xp p0) 15 (by decide +kernel) t
  rw [xp_at] at pm0
  have pm1 := shift_meet (yp p0) 6 (xp p1) 0 (by decide +kernel) t
  rw [yp_at,xp_at] at pm1
  have pm2 := shift_meet (yp p1) 0 (xp p2) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at pm2
  have pm3 := shift_meet (yp p2) 11 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at pm3
  have result := (pm3 (tp2 (pm2 (tp1 (pm1 (tp0 (pm0 c7)))))))
  exact result
theorem h9_3 (t outer : Nat) (slack : Slack 1048576 outer ((⟨1534,27648⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨1534,27648⟩ : Prog).at t) := by
  let root : Prog := ⟨1534,27648⟩
  let end8 : Prog := ⟨19682,354294⟩
  let p0 : Prog := ⟨255,4608⟩
  have tp0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨589371,10616832⟩
  have tp1 := paid 1048576 p1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨1397023,25165824⟩
  have tp2 := paid 1048576 p2 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 9 end8 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c8 := m0 hx
  have pm0 := shift_meet end8 0 (xp p0) 8 (by decide +kernel) t
  rw [xp_at] at pm0
  have pm1 := shift_meet (yp p0) 7 (xp p1) 15 (by decide +kernel) t
  rw [yp_at,xp_at] at pm1
  have pm2 := shift_meet (yp p1) 14 (xp p2) 20 (by decide +kernel) t
  rw [yp_at,xp_at] at pm2
  have pm3 := shift_meet (yp p2) 21 (yp root) 8 (by decide +kernel) t
  rw [yp_at,yp_at] at pm3
  have result := (pm3 (tp2 (pm2 (tp1 (pm1 (tp0 (pm0 c8)))))))
  exact result
theorem h9_21 (t outer : Nat) (slack : Slack 1048576 outer ((⟨10750,27648⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨10750,27648⟩ : Prog).at t) := by
  let root : Prog := ⟨10750,27648⟩
  let end7 : Prog := ⟨45926,118098⟩
  let end8 : Prog := ⟨137780,354294⟩
  let u8_0 : Prog := ⟨1548261,3981312⟩
  have tu8_0 := paid 1048576 u8_0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let u8_1 : Prog := ⟨193531,497664⟩
  have tu8_1 := paid 1048576 u8_1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p0 : Prog := ⟨344025,884736⟩
  have tp0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨3096231,7962624⟩
  have tp1 := paid 1048576 p1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨1548115,3981312⟩
  have tp2 := paid 1048576 p2 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 9 end8 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c8 := m0 hx
  have u8_m0 := shift_meet end8 0 (xp u8_0) 13 (by decide +kernel) t
  rw [xp_at] at u8_m0
  have u8_m1 := shift_meet (yp u8_0) 13 (xp u8_1) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at u8_m1
  have u8_m2 := shift_meet (yp u8_1) 10 end7 0 (by decide +kernel) t
  rw [yp_at] at u8_m2
  have c7 := (u8_m2 (tu8_1 (u8_m1 (tu8_0 (u8_m0 c8)))))
  have pm0 := shift_meet end7 0 (xp p0) 14 (by decide +kernel) t
  rw [xp_at] at pm0
  have pm1 := shift_meet (yp p0) 0 (xp p1) 0 (by decide +kernel) t
  rw [yp_at,xp_at] at pm1
  have pm2 := shift_meet (yp p1) 11 (xp p2) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at pm2
  have pm3 := shift_meet (yp p2) 11 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at pm3
  have result := (pm3 (tp2 (pm2 (tp1 (pm1 (tp0 (pm0 c7)))))))
  exact result
theorem h9_39 (t outer : Nat) (slack : Slack 1048576 outer ((⟨19966,27648⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨19966,27648⟩ : Prog).at t) := by
  let root : Prog := ⟨19966,27648⟩
  let end8 : Prog := ⟨255878,354294⟩
  let p0 : Prog := ⟨3327,4608⟩
  have tp0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨3833629,5308416⟩
  have tp1 := paid 1048576 p1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨163568217,226492416⟩
  have tp2 := paid 1048576 p2 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 9 end8 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c8 := m0 hx
  have pm0 := shift_meet end8 0 (xp p0) 8 (by decide +kernel) t
  rw [xp_at] at pm0
  have pm1 := shift_meet (yp p0) 7 (xp p1) 14 (by decide +kernel) t
  rw [yp_at,xp_at] at pm1
  have pm2 := shift_meet (yp p1) 11 (xp p2) 18 (by decide +kernel) t
  rw [yp_at,xp_at] at pm2
  have pm3 := shift_meet (yp p2) 23 (yp root) 10 (by decide +kernel) t
  rw [yp_at,yp_at] at pm3
  have result := (pm3 (tp2 (pm2 (tp1 (pm1 (tp0 (pm0 c8)))))))
  exact result
theorem h8_7 (t outer : Nat) (slack : Slack 1048576 outer ((⟨1790,4608⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨1790,4608⟩ : Prog).at t) := by
  let root : Prog := ⟨1790,4608⟩
  let end6 : Prog := ⟨5102,13122⟩
  let end7 : Prog := ⟨15308,39366⟩
  let u7_0 : Prog := ⟨172005,442368⟩
  have tu7_0 := paid 1048576 u7_0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let u7_1 : Prog := ⟨21499,55296⟩
  have tu7_1 := paid 1048576 u7_1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p0 : Prog := ⟨38203,98304⟩
  have tp0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨48351,124416⟩
  have tp1 := paid 1048576 p1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨257875,663552⟩
  have tp2 := paid 1048576 p2 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 8 end7 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c7 := m0 hx
  have u7_m0 := shift_meet end7 0 (xp u7_0) 13 (by decide +kernel) t
  rw [xp_at] at u7_m0
  have u7_m1 := shift_meet (yp u7_0) 13 (xp u7_1) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at u7_m1
  have u7_m2 := shift_meet (yp u7_1) 10 end6 0 (by decide +kernel) t
  rw [yp_at] at u7_m2
  have c6 := (u7_m2 (tu7_1 (u7_m1 (tu7_0 (u7_m0 c7)))))
  have pm0 := shift_meet end6 0 (xp p0) 14 (by decide +kernel) t
  rw [xp_at] at pm0
  have pm1 := shift_meet (yp p0) 6 (xp p1) 0 (by decide +kernel) t
  rw [yp_at,xp_at] at pm1
  have pm2 := shift_meet (yp p1) 0 (xp p2) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at pm2
  have pm3 := shift_meet (yp p2) 11 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at pm3
  have result := (pm3 (tp2 (pm2 (tp1 (pm1 (tp0 (pm0 c6)))))))
  exact result
theorem h8_13 (t outer : Nat) (slack : Slack 1048576 outer ((⟨3326,4608⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨3326,4608⟩ : Prog).at t) := by
  let root : Prog := ⟨3326,4608⟩
  let end7 : Prog := ⟨28430,39366⟩
  let p0 : Prog := ⟨831,1152⟩
  have tp0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨4435,6144⟩
  have tp1 := paid 1048576 p1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨35485,49152⟩
  have tp2 := paid 1048576 p2 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 8 end7 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c7 := m0 hx
  have pm0 := shift_meet end7 0 (xp p0) 6 (by decide +kernel) t
  rw [xp_at] at pm0
  have pm1 := shift_meet (yp p0) 0 (xp p1) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at pm1
  have pm2 := shift_meet (yp p1) 0 (xp p2) 3 (by decide +kernel) t
  rw [yp_at,xp_at] at pm2
  have pm3 := shift_meet (yp p2) 12 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at pm3
  have result := (pm3 (tp2 (pm2 (tp1 (pm1 (tp0 (pm0 c7)))))))
  exact result
theorem h8_3 (t outer : Nat) (slack : Slack 1048576 outer ((⟨766,4608⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨766,4608⟩ : Prog).at t) := by
  let root : Prog := ⟨766,4608⟩
  let end6 : Prog := ⟨2186,13122⟩
  let end7 : Prog := ⟨6560,39366⟩
  let u7_0 : Prog := ⟨49125,294912⟩
  have tu7_0 := paid 1048576 u7_0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let u7_1 : Prog := ⟨6139,36864⟩
  have tu7_1 := paid 1048576 u7_1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p0 : Prog := ⟨24537,147456⟩
  have tp0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨130867,786432⟩
  have tp1 := paid 1048576 p1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨110419,663552⟩
  have tp2 := paid 1048576 p2 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 8 end7 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c7 := m0 hx
  have u7_m0 := shift_meet end7 0 (xp u7_0) 14 (by decide +kernel) t
  rw [xp_at] at u7_m0
  have u7_m1 := shift_meet (yp u7_0) 13 (xp u7_1) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at u7_m1
  have u7_m2 := shift_meet (yp u7_1) 11 end6 0 (by decide +kernel) t
  rw [yp_at] at u7_m2
  have c6 := (u7_m2 (tu7_1 (u7_m1 (tu7_0 (u7_m0 c7)))))
  have pm0 := shift_meet end6 0 (xp p0) 13 (by decide +kernel) t
  rw [xp_at] at pm0
  have pm1 := shift_meet (yp p0) 0 (xp p1) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at pm1
  have pm2 := shift_meet (yp p1) 5 (xp p2) 0 (by decide +kernel) t
  rw [yp_at,xp_at] at pm2
  have pm3 := shift_meet (yp p2) 11 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at pm3
  have result := (pm3 (tp2 (pm2 (tp1 (pm1 (tp0 (pm0 c6)))))))
  exact result
theorem h8_9 (t outer : Nat) (slack : Slack 1048576 outer ((⟨2302,4608⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨2302,4608⟩ : Prog).at t) := by
  let root : Prog := ⟨2302,4608⟩
  let end6 : Prog := ⟨6560,13122⟩
  let end7 : Prog := ⟨19682,39366⟩
  let u7_0 : Prog := ⟨221157,442368⟩
  have tu7_0 := paid 1048576 u7_0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let u7_1 : Prog := ⟨27643,55296⟩
  have tu7_1 := paid 1048576 u7_1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p0 : Prog := ⟨73689,147456⟩
  have tp0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨663207,1327104⟩
  have tp1 := paid 1048576 p1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨331603,663552⟩
  have tp2 := paid 1048576 p2 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 8 end7 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c7 := m0 hx
  have u7_m0 := shift_meet end7 0 (xp u7_0) 13 (by decide +kernel) t
  rw [xp_at] at u7_m0
  have u7_m1 := shift_meet (yp u7_0) 13 (xp u7_1) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at u7_m1
  have u7_m2 := shift_meet (yp u7_1) 10 end6 0 (by decide +kernel) t
  rw [yp_at] at u7_m2
  have c6 := (u7_m2 (tu7_1 (u7_m1 (tu7_0 (u7_m0 c7)))))
  have pm0 := shift_meet end6 0 (xp p0) 13 (by decide +kernel) t
  rw [xp_at] at pm0
  have pm1 := shift_meet (yp p0) 0 (xp p1) 0 (by decide +kernel) t
  rw [yp_at,xp_at] at pm1
  have pm2 := shift_meet (yp p1) 11 (xp p2) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at pm2
  have pm3 := shift_meet (yp p2) 11 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at pm3
  have result := (pm3 (tp2 (pm2 (tp1 (pm1 (tp0 (pm0 c6)))))))
  exact result
theorem h8_15 (t outer : Nat) (slack : Slack 1048576 outer ((⟨3838,4608⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨3838,4608⟩ : Prog).at t) := by
  let root : Prog := ⟨3838,4608⟩
  let end6 : Prog := ⟨10934,13122⟩
  let end7 : Prog := ⟨32804,39366⟩
  let u7_0 : Prog := ⟨245733,294912⟩
  have tu7_0 := paid 1048576 u7_0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let u7_1 : Prog := ⟨30715,36864⟩
  have tu7_1 := paid 1048576 u7_1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p0 : Prog := ⟨327577,393216⟩
  have tp0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨1474099,1769472⟩
  have tp1 := paid 1048576 p1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨552787,663552⟩
  have tp2 := paid 1048576 p2 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 8 end7 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c7 := m0 hx
  have u7_m0 := shift_meet end7 0 (xp u7_0) 14 (by decide +kernel) t
  rw [xp_at] at u7_m0
  have u7_m1 := shift_meet (yp u7_0) 13 (xp u7_1) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at u7_m1
  have u7_m2 := shift_meet (yp u7_1) 11 end6 0 (by decide +kernel) t
  rw [yp_at] at u7_m2
  have c6 := (u7_m2 (tu7_1 (u7_m1 (tu7_0 (u7_m0 c7)))))
  have pm0 := shift_meet end6 0 (xp p0) 16 (by decide +kernel) t
  rw [xp_at] at pm0
  have pm1 := shift_meet (yp p0) 5 (xp p1) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at pm1
  have pm2 := shift_meet (yp p1) 16 (xp p2) 13 (by decide +kernel) t
  rw [yp_at,xp_at] at pm2
  have pm3 := shift_meet (yp p2) 11 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at pm3
  have result := (pm3 (tp2 (pm2 (tp1 (pm1 (tp0 (pm0 c6)))))))
  exact result
theorem h8_1 (t outer : Nat) (slack : Slack 1048576 outer ((⟨254,13824⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨254,13824⟩ : Prog).at t) := by
  let root : Prog := ⟨254,13824⟩
  let end6 : Prog := ⟨728,39366⟩
  let end7 : Prog := ⟨2186,118098⟩
  let u7_0 : Prog := ⟨24549,1327104⟩
  have tu7_0 := paid 1048576 u7_0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let u7_1 : Prog := ⟨3067,165888⟩
  have tu7_1 := paid 1048576 u7_1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p0 : Prog := ⟨463873,25165824⟩
  have tp0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨37573465,2038431744⟩
  have tp1 := paid 1048576 p1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨220155,11943936⟩
  have tp2 := paid 1048576 p2 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 8 end7 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c7 := m0 hx
  have u7_m0 := shift_meet end7 0 (xp u7_0) 13 (by decide +kernel) t
  rw [xp_at] at u7_m0
  have u7_m1 := shift_meet (yp u7_0) 13 (xp u7_1) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at u7_m1
  have u7_m2 := shift_meet (yp u7_1) 10 end6 0 (by decide +kernel) t
  rw [yp_at] at u7_m2
  have c6 := (u7_m2 (tu7_1 (u7_m1 (tu7_0 (u7_m0 c7)))))
  have pm0 := shift_meet end6 0 (xp p0) 22 (by decide +kernel) t
  rw [xp_at] at pm0
  have pm1 := shift_meet (yp p0) 23 (xp p1) 23 (by decide +kernel) t
  rw [yp_at,xp_at] at pm1
  have pm2 := shift_meet (yp p1) 21 (xp p2) 12 (by decide +kernel) t
  rw [yp_at,xp_at] at pm2
  have pm3 := shift_meet (yp p2) 12 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at pm3
  have result := (pm3 (tp2 (pm2 (tp1 (pm1 (tp0 (pm0 c6)))))))
  exact result
theorem h8_19 (t outer : Nat) (slack : Slack 1048576 outer ((⟨4862,13824⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨4862,13824⟩ : Prog).at t) := by
  let root : Prog := ⟨4862,13824⟩
  let end6 : Prog := ⟨13850,39366⟩
  let end7 : Prog := ⟨41552,118098⟩
  let u7_0 : Prog := ⟨466917,1327104⟩
  have tu7_0 := paid 1048576 u7_0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let u7_1 : Prog := ⟨58363,165888⟩
  have tu7_1 := paid 1048576 u7_1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p0 : Prog := ⟨311217,884736⟩
  have tp0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨2800959,7962624⟩
  have tp1 := paid 1048576 p1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨6639315,18874368⟩
  have tp2 := paid 1048576 p2 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 8 end7 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c7 := m0 hx
  have u7_m0 := shift_meet end7 0 (xp u7_0) 13 (by decide +kernel) t
  rw [xp_at] at u7_m0
  have u7_m1 := shift_meet (yp u7_0) 13 (xp u7_1) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at u7_m1
  have u7_m2 := shift_meet (yp u7_1) 10 end6 0 (by decide +kernel) t
  rw [yp_at] at u7_m2
  have c6 := (u7_m2 (tu7_1 (u7_m1 (tu7_0 (u7_m0 c7)))))
  have pm0 := shift_meet end6 0 (xp p0) 14 (by decide +kernel) t
  rw [xp_at] at pm0
  have pm1 := shift_meet (yp p0) 0 (xp p1) 0 (by decide +kernel) t
  rw [yp_at,xp_at] at pm1
  have pm2 := shift_meet (yp p1) 15 (xp p2) 21 (by decide +kernel) t
  rw [yp_at,xp_at] at pm2
  have pm3 := shift_meet (yp p2) 15 (yp root) 3 (by decide +kernel) t
  rw [yp_at,yp_at] at pm3
  have result := (pm3 (tp2 (pm2 (tp1 (pm1 (tp0 (pm0 c6)))))))
  exact result
theorem h8_37 (t outer : Nat) (slack : Slack 1048576 outer ((⟨9470,13824⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨9470,13824⟩ : Prog).at t) := by
  let root : Prog := ⟨9470,13824⟩
  let end6 : Prog := ⟨26972,39366⟩
  let end7 : Prog := ⟨80918,118098⟩
  let u7_0 : Prog := ⟨909285,1327104⟩
  have tu7_0 := paid 1048576 u7_0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let u7_1 : Prog := ⟨113659,165888⟩
  have tu7_1 := paid 1048576 u7_1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p0 : Prog := ⟨134695,196608⟩
  have tp0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨511423,746496⟩
  have tp1 := paid 1048576 p1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨8182779,11943936⟩
  have tp2 := paid 1048576 p2 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 8 end7 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c7 := m0 hx
  have u7_m0 := shift_meet end7 0 (xp u7_0) 13 (by decide +kernel) t
  rw [xp_at] at u7_m0
  have u7_m1 := shift_meet (yp u7_0) 13 (xp u7_1) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at u7_m1
  have u7_m2 := shift_meet (yp u7_1) 10 end6 0 (by decide +kernel) t
  rw [yp_at] at u7_m2
  have c6 := (u7_m2 (tu7_1 (u7_m1 (tu7_0 (u7_m0 c7)))))
  have pm0 := shift_meet end6 0 (xp p0) 15 (by decide +kernel) t
  rw [xp_at] at pm0
  have pm1 := shift_meet (yp p0) 14 (xp p1) 8 (by decide +kernel) t
  rw [yp_at,xp_at] at pm1
  have pm2 := shift_meet (yp p1) 0 (xp p2) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at pm2
  have pm3 := shift_meet (yp p2) 12 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at pm3
  have result := (pm3 (tp2 (pm2 (tp1 (pm1 (tp0 (pm0 c6)))))))
  exact result
theorem h8_5 (t outer : Nat) (slack : Slack 1048576 outer ((⟨1278,4608⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨1278,4608⟩ : Prog).at t) := by
  let root : Prog := ⟨1278,4608⟩
  let end6 : Prog := ⟨3644,13122⟩
  let end7 : Prog := ⟨10934,39366⟩
  let u7_0 : Prog := ⟨122853,442368⟩
  have tu7_0 := paid 1048576 u7_0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let u7_1 : Prog := ⟨15355,55296⟩
  have tu7_1 := paid 1048576 u7_1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p0 : Prog := ⟨40921,147456⟩
  have tp0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨368295,1327104⟩
  have tp1 := paid 1048576 p1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨184147,663552⟩
  have tp2 := paid 1048576 p2 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 8 end7 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c7 := m0 hx
  have u7_m0 := shift_meet end7 0 (xp u7_0) 13 (by decide +kernel) t
  rw [xp_at] at u7_m0
  have u7_m1 := shift_meet (yp u7_0) 13 (xp u7_1) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at u7_m1
  have u7_m2 := shift_meet (yp u7_1) 10 end6 0 (by decide +kernel) t
  rw [yp_at] at u7_m2
  have c6 := (u7_m2 (tu7_1 (u7_m1 (tu7_0 (u7_m0 c7)))))
  have pm0 := shift_meet end6 0 (xp p0) 13 (by decide +kernel) t
  rw [xp_at] at pm0
  have pm1 := shift_meet (yp p0) 0 (xp p1) 0 (by decide +kernel) t
  rw [yp_at,xp_at] at pm1
  have pm2 := shift_meet (yp p1) 11 (xp p2) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at pm2
  have pm3 := shift_meet (yp p2) 11 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at pm3
  have result := (pm3 (tp2 (pm2 (tp1 (pm1 (tp0 (pm0 c6)))))))
  exact result
theorem h8_11 (t outer : Nat) (slack : Slack 1048576 outer ((⟨2814,4608⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨2814,4608⟩ : Prog).at t) := by
  let root : Prog := ⟨2814,4608⟩
  let end6 : Prog := ⟨8018,13122⟩
  let end7 : Prog := ⟨24056,39366⟩
  let u7_0 : Prog := ⟨270309,442368⟩
  have tu7_0 := paid 1048576 u7_0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let u7_1 : Prog := ⟨33787,55296⟩
  have tu7_1 := paid 1048576 u7_1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p0 : Prog := ⟨90073,147456⟩
  have tp0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨810663,1327104⟩
  have tp1 := paid 1048576 p1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨405331,663552⟩
  have tp2 := paid 1048576 p2 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 8 end7 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c7 := m0 hx
  have u7_m0 := shift_meet end7 0 (xp u7_0) 13 (by decide +kernel) t
  rw [xp_at] at u7_m0
  have u7_m1 := shift_meet (yp u7_0) 13 (xp u7_1) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at u7_m1
  have u7_m2 := shift_meet (yp u7_1) 10 end6 0 (by decide +kernel) t
  rw [yp_at] at u7_m2
  have c6 := (u7_m2 (tu7_1 (u7_m1 (tu7_0 (u7_m0 c7)))))
  have pm0 := shift_meet end6 0 (xp p0) 13 (by decide +kernel) t
  rw [xp_at] at pm0
  have pm1 := shift_meet (yp p0) 0 (xp p1) 0 (by decide +kernel) t
  rw [yp_at,xp_at] at pm1
  have pm2 := shift_meet (yp p1) 11 (xp p2) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at pm2
  have pm3 := shift_meet (yp p2) 11 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at pm3
  have result := (pm3 (tp2 (pm2 (tp1 (pm1 (tp0 (pm0 c6)))))))
  exact result
theorem h8_17 (t outer : Nat) (slack : Slack 1048576 outer ((⟨4350,13824⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨4350,13824⟩ : Prog).at t) := by
  let root : Prog := ⟨4350,13824⟩
  let end6 : Prog := ⟨12392,39366⟩
  let end7 : Prog := ⟨37178,118098⟩
  let u7_0 : Prog := ⟨417765,1327104⟩
  have tu7_0 := paid 1048576 u7_0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let u7_1 : Prog := ⟨26109,82944⟩
  have tu7_1 := paid 1048576 u7_1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let u7_2 : Prog := ⟨2970717,9437184⟩
  have tu7_2 := paid 1048576 u7_2 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p0 : Prog := ⟨139225,442368⟩
  have tp0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨1253031,3981312⟩
  have tp1 := paid 1048576 p1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨626515,1990656⟩
  have tp2 := paid 1048576 p2 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 8 end7 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c7 := m0 hx
  have u7_m0 := shift_meet end7 0 (xp u7_0) 13 (by decide +kernel) t
  rw [xp_at] at u7_m0
  have u7_m1 := shift_meet (yp u7_0) 13 (xp u7_1) 9 (by decide +kernel) t
  rw [yp_at,xp_at] at u7_m1
  have u7_m2 := shift_meet (yp u7_1) 7 (xp u7_2) 17 (by decide +kernel) t
  rw [yp_at,xp_at] at u7_m2
  have u7_m3 := shift_meet (yp u7_2) 19 end6 0 (by decide +kernel) t
  rw [yp_at] at u7_m3
  have c6 := (u7_m3 (tu7_2 (u7_m2 (tu7_1 (u7_m1 (tu7_0 (u7_m0 c7)))))))
  have pm0 := shift_meet end6 0 (xp p0) 13 (by decide +kernel) t
  rw [xp_at] at pm0
  have pm1 := shift_meet (yp p0) 0 (xp p1) 0 (by decide +kernel) t
  rw [yp_at,xp_at] at pm1
  have pm2 := shift_meet (yp p1) 11 (xp p2) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at pm2
  have pm3 := shift_meet (yp p2) 11 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at pm3
  have result := (pm3 (tp2 (pm2 (tp1 (pm1 (tp0 (pm0 c6)))))))
  exact result
theorem h8_35 (t outer : Nat) (slack : Slack 1048576 outer ((⟨8958,13824⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨8958,13824⟩ : Prog).at t) := by
  let root : Prog := ⟨8958,13824⟩
  let end6 : Prog := ⟨25514,39366⟩
  let end7 : Prog := ⟨76544,118098⟩
  let u7_0 : Prog := ⟨509689,786432⟩
  have tu7_0 := paid 1048576 u7_0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let u7_1 : Prog := ⟨120951,186624⟩
  have tu7_1 := paid 1048576 u7_1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let u7_2 : Prog := ⟨645075,995328⟩
  have tu7_2 := paid 1048576 u7_2 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let u7_3 : Prog := ⟨63709,98304⟩
  have tu7_3 := paid 1048576 u7_3 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p0 : Prog := ⟨286681,442368⟩
  have tp0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨2580135,3981312⟩
  have tp1 := paid 1048576 p1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨1290067,1990656⟩
  have tp2 := paid 1048576 p2 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 8 end7 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c7 := m0 hx
  have u7_m0 := shift_meet end7 0 (xp u7_0) 17 (by decide +kernel) t
  rw [xp_at] at u7_m0
  have u7_m1 := shift_meet (yp u7_0) 11 (xp u7_1) 1 (by decide +kernel) t
  rw [yp_at,xp_at] at u7_m1
  have u7_m2 := shift_meet (yp u7_1) 0 (xp u7_2) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at u7_m2
  have u7_m3 := shift_meet (yp u7_2) 9 (xp u7_3) 12 (by decide +kernel) t
  rw [yp_at,xp_at] at u7_m3
  have u7_m4 := shift_meet (yp u7_3) 14 end6 0 (by decide +kernel) t
  rw [yp_at] at u7_m4
  have c6 := (u7_m4 (tu7_3 (u7_m3 (tu7_2 (u7_m2 (tu7_1 (u7_m1 (tu7_0 (u7_m0 c7)))))))))
  have pm0 := shift_meet end6 0 (xp p0) 13 (by decide +kernel) t
  rw [xp_at] at pm0
  have pm1 := shift_meet (yp p0) 0 (xp p1) 0 (by decide +kernel) t
  rw [yp_at,xp_at] at pm1
  have pm2 := shift_meet (yp p1) 11 (xp p2) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at pm2
  have pm3 := shift_meet (yp p2) 11 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at pm3
  have result := (pm3 (tp2 (pm2 (tp1 (pm1 (tp0 (pm0 c6)))))))
  exact result
theorem h8_53 (t outer : Nat) (slack : Slack 1048576 outer ((⟨13566,13824⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨13566,13824⟩ : Prog).at t) := by
  let root : Prog := ⟨13566,13824⟩
  let end7 : Prog := ⟨115910,118098⟩
  let p0 : Prog := ⟨1302501,1327104⟩
  have tp0 := paid 1048576 p0 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨771847,786432⟩
  have tp1 := paid 1048576 p1 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨192949,196608⟩
  have tp2 := paid 1048576 p2 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 8 end7 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c7 := m0 hx
  have pm0 := shift_meet end7 0 (xp p0) 13 (by decide +kernel) t
  rw [xp_at] at pm0
  have pm1 := shift_meet (yp p0) 13 (xp p1) 17 (by decide +kernel) t
  rw [yp_at,xp_at] at pm1
  have pm2 := shift_meet (yp p1) 17 (xp p2) 15 (by decide +kernel) t
  rw [yp_at,xp_at] at pm2
  have pm3 := shift_meet (yp p2) 10 (yp root) 3 (by decide +kernel) t
  rw [yp_at,yp_at] at pm3
  have result := (pm3 (tp2 (pm2 (tp1 (pm1 (tp0 (pm0 c7)))))))
  exact result
#print axioms h9_1
#print axioms h9_9
#print axioms h9_15
#print axioms h9_5
#print axioms h9_11
#print axioms h9_17
#print axioms h9_3
#print axioms h9_21
#print axioms h9_39
#print axioms h8_7
#print axioms h8_13
#print axioms h8_3
#print axioms h8_9
#print axioms h8_15
#print axioms h8_1
#print axioms h8_19
#print axioms h8_37
#print axioms h8_5
#print axioms h8_11
#print axioms h8_17
#print axioms h8_35
#print axioms h8_53
end TailVecinos9_8
