import TailVecinos12Scope
namespace TailVecinos11_10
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



theorem h11_1 (t outer : Nat) (slack : Slack 8192 outer ((⟨2046,12288⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨2046,12288⟩ : Prog).at t) := by
  let root : Prog := ⟨2046,12288⟩
  let end9 : Prog := ⟨19682,118098⟩
  let end10 : Prog := ⟨59048,354294⟩
  let u10 : Prog := ⟨442341,2654208⟩
  have tu10 := paid 8192 u10 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let v10 : Prog := ⟨55291,331776⟩
  have tv10 := paid 8192 v10 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p : Prog := ⟨65497,393216⟩
  have tp := paid 8192 p root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let q : Prog := ⟨589479,3538944⟩
  have tq := paid 8192 q root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let r : Prog := ⟨294739,1769472⟩
  have tr := paid 8192 r root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 11 end10 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c10 := m0 hx
  have x10 := shift_meet end10 0 (xp u10) 14 (by decide +kernel) t
  have y10 := shift_meet (yp u10) 13 (xp v10) 10 (by decide +kernel) t
  have z10 := shift_meet (yp v10) 11 end9 0 (by decide +kernel) t
  rw [xp_at] at x10
  rw [yp_at,xp_at] at y10
  rw [yp_at] at z10
  have c9 := z10 (tv10 (y10 (tu10 (x10 c10))))
  have n0 := shift_meet end9 0 (xp p) 16 (by decide +kernel) t
  have n1 := shift_meet (yp p) 0 (xp q) 0 (by decide +kernel) t
  have n2 := shift_meet (yp q) 11 (xp r) 10 (by decide +kernel) t
  have n3 := shift_meet (yp r) 11 (yp root) 7 (by decide +kernel) t
  rw [xp_at] at n0
  rw [yp_at,xp_at] at n1 n2
  rw [yp_at,yp_at] at n3
  exact n3 (tr (n2 (tq (n1 (tp (n0 c9))))))
theorem h11_5 (t outer : Nat) (slack : Slack 8192 outer ((⟨10238,12288⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨10238,12288⟩ : Prog).at t) := by
  let root : Prog := ⟨10238,12288⟩
  let end8 : Prog := ⟨32804,39366⟩
  let end9 : Prog := ⟨98414,118098⟩
  let end10 : Prog := ⟨295244,354294⟩
  let u10 : Prog := ⟨2211813,2654208⟩
  have tu10 := paid 8192 u10 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let v10 : Prog := ⟨276475,331776⟩
  have tv10 := paid 8192 v10 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let u9 : Prog := ⟨1105893,1327104⟩
  have tu9 := paid 8192 u9 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let v9 : Prog := ⟨138235,165888⟩
  have tv9 := paid 8192 v9 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p : Prog := ⟨245733,294912⟩
  have tp := paid 8192 p root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let q : Prog := ⟨1965853,2359296⟩
  have tq := paid 8192 q root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let r : Prog := ⟨5242273,6291456⟩
  have tr := paid 8192 r root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 11 end10 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c10 := m0 hx
  have x10 := shift_meet end10 0 (xp u10) 14 (by decide +kernel) t
  have y10 := shift_meet (yp u10) 13 (xp v10) 10 (by decide +kernel) t
  have z10 := shift_meet (yp v10) 11 end9 0 (by decide +kernel) t
  rw [xp_at] at x10
  rw [yp_at,xp_at] at y10
  rw [yp_at] at z10
  have c9 := z10 (tv10 (y10 (tu10 (x10 c10))))
  have x9 := shift_meet end9 0 (xp u9) 13 (by decide +kernel) t
  have y9 := shift_meet (yp u9) 13 (xp v9) 10 (by decide +kernel) t
  have z9 := shift_meet (yp v9) 10 end8 0 (by decide +kernel) t
  rw [xp_at] at x9
  rw [yp_at,xp_at] at y9
  rw [yp_at] at z9
  have c8 := z9 (tv9 (y9 (tu9 (x9 c9))))
  have n0 := shift_meet end8 0 (xp p) 14 (by decide +kernel) t
  have n1 := shift_meet (yp p) 13 (xp q) 16 (by decide +kernel) t
  have n2 := shift_meet (yp q) 9 (xp r) 12 (by decide +kernel) t
  have n3 := shift_meet (yp r) 17 (yp root) 8 (by decide +kernel) t
  rw [xp_at] at n0
  rw [yp_at,xp_at] at n1 n2
  rw [yp_at,yp_at] at n3
  exact n3 (tr (n2 (tq (n1 (tp (n0 c8))))))
theorem h11_3 (t outer : Nat) (slack : Slack 8192 outer ((⟨6142,36864⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨6142,36864⟩ : Prog).at t) := by
  let root : Prog := ⟨6142,36864⟩
  let end9 : Prog := ⟨59048,354294⟩
  let end10 : Prog := ⟨177146,1062882⟩
  let u10 : Prog := ⟨1327077,7962624⟩
  have tu10 := paid 8192 u10 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let v10 : Prog := ⟨165883,995328⟩
  have tv10 := paid 8192 v10 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p : Prog := ⟨16776925,100663296⟩
  have tp := paid 8192 p root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let q : Prog := ⟨524185,3145728⟩
  have tq := paid 8192 q root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let r : Prog := ⟨2358835,14155776⟩
  have tr := paid 8192 r root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 11 end10 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c10 := m0 hx
  have x10 := shift_meet end10 0 (xp u10) 14 (by decide +kernel) t
  have y10 := shift_meet (yp u10) 13 (xp v10) 10 (by decide +kernel) t
  have z10 := shift_meet (yp v10) 11 end9 0 (by decide +kernel) t
  rw [xp_at] at x10
  rw [yp_at,xp_at] at y10
  rw [yp_at] at z10
  have c9 := z10 (tv10 (y10 (tu10 (x10 c10))))
  have n0 := shift_meet end9 0 (xp p) 24 (by decide +kernel) t
  have n1 := shift_meet (yp p) 24 (xp q) 19 (by decide +kernel) t
  have n2 := shift_meet (yp q) 5 (xp r) 4 (by decide +kernel) t
  have n3 := shift_meet (yp r) 18 (yp root) 11 (by decide +kernel) t
  rw [xp_at] at n0
  rw [yp_at,xp_at] at n1 n2
  rw [yp_at,yp_at] at n3
  exact n3 (tr (n2 (tq (n1 (tp (n0 c9))))))
theorem h11_9 (t outer : Nat) (slack : Slack 8192 outer ((⟨18430,36864⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨18430,36864⟩ : Prog).at t) := by
  let root : Prog := ⟨18430,36864⟩
  let end9 : Prog := ⟨177146,354294⟩
  let end10 : Prog := ⟨531440,1062882⟩
  let u10 : Prog := ⟨3981285,7962624⟩
  have tu10 := paid 8192 u10 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let v10 : Prog := ⟨497659,995328⟩
  have tv10 := paid 8192 v10 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p : Prog := ⟨589785,1179648⟩
  have tp := paid 8192 p root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let q : Prog := ⟨5308071,10616832⟩
  have tq := paid 8192 q root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let r : Prog := ⟨2654035,5308416⟩
  have tr := paid 8192 r root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 11 end10 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c10 := m0 hx
  have x10 := shift_meet end10 0 (xp u10) 14 (by decide +kernel) t
  have y10 := shift_meet (yp u10) 13 (xp v10) 10 (by decide +kernel) t
  have z10 := shift_meet (yp v10) 11 end9 0 (by decide +kernel) t
  rw [xp_at] at x10
  rw [yp_at,xp_at] at y10
  rw [yp_at] at z10
  have c9 := z10 (tv10 (y10 (tu10 (x10 c10))))
  have n0 := shift_meet end9 0 (xp p) 16 (by decide +kernel) t
  have n1 := shift_meet (yp p) 0 (xp q) 0 (by decide +kernel) t
  have n2 := shift_meet (yp q) 11 (xp r) 10 (by decide +kernel) t
  have n3 := shift_meet (yp r) 11 (yp root) 7 (by decide +kernel) t
  rw [xp_at] at n0
  rw [yp_at,xp_at] at n1 n2
  rw [yp_at,yp_at] at n3
  exact n3 (tr (n2 (tq (n1 (tp (n0 c9))))))
theorem h11_15 (t outer : Nat) (slack : Slack 8192 outer ((⟨30718,36864⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨30718,36864⟩ : Prog).at t) := by
  let root : Prog := ⟨30718,36864⟩
  let end10 : Prog := ⟨885734,1062882⟩
  let p : Prog := ⟨5119,6144⟩
  have tp := paid 8192 p root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let q : Prog := ⟨1658817,1990656⟩
  have tq := paid 8192 q root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let r : Prog := ⟨15728041,18874368⟩
  have tr := paid 8192 r root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 11 end10 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c10 := m0 hx
  have n0 := shift_meet end10 0 (xp p) 10 (by decide +kernel) t
  have n1 := shift_meet (yp p) 9 (xp q) 11 (by decide +kernel) t
  have n2 := shift_meet (yp q) 13 (xp r) 21 (by decide +kernel) t
  have n3 := shift_meet (yp r) 21 (yp root) 12 (by decide +kernel) t
  rw [xp_at] at n0
  rw [yp_at,xp_at] at n1 n2
  rw [yp_at,yp_at] at n3
  exact n3 (tr (n2 (tq (n1 (tp (n0 c10))))))
theorem h10_1 (t outer : Nat) (slack : Slack 8192 outer ((⟨1022,6144⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨1022,6144⟩ : Prog).at t) := by
  let root : Prog := ⟨1022,6144⟩
  let end7 : Prog := ⟨2186,13122⟩
  let end8 : Prog := ⟨6560,39366⟩
  let end9 : Prog := ⟨19682,118098⟩
  let u9 : Prog := ⟨221157,1327104⟩
  have tu9 := paid 8192 u9 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let v9 : Prog := ⟨27643,165888⟩
  have tv9 := paid 8192 v9 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let u8 : Prog := ⟨49125,294912⟩
  have tu8 := paid 8192 u8 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let v8 : Prog := ⟨6139,36864⟩
  have tv8 := paid 8192 v8 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p : Prog := ⟨24549,147456⟩
  have tp := paid 8192 p root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let q : Prog := ⟨220947,1327104⟩
  have tq := paid 8192 q root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let r : Prog := ⟨392763,2359296⟩
  have tr := paid 8192 r root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 10 end9 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c9 := m0 hx
  have x9 := shift_meet end9 0 (xp u9) 13 (by decide +kernel) t
  have y9 := shift_meet (yp u9) 13 (xp v9) 10 (by decide +kernel) t
  have z9 := shift_meet (yp v9) 10 end8 0 (by decide +kernel) t
  rw [xp_at] at x9
  rw [yp_at,xp_at] at y9
  rw [yp_at] at z9
  have c8 := z9 (tv9 (y9 (tu9 (x9 c9))))
  have x8 := shift_meet end8 0 (xp u8) 14 (by decide +kernel) t
  have y8 := shift_meet (yp u8) 13 (xp v8) 10 (by decide +kernel) t
  have z8 := shift_meet (yp v8) 11 end7 0 (by decide +kernel) t
  rw [xp_at] at x8
  rw [yp_at,xp_at] at y8
  rw [yp_at] at z8
  have c7 := z8 (tv8 (y8 (tu8 (x8 c8))))
  have n0 := shift_meet end7 0 (xp p) 13 (by decide +kernel) t
  have n1 := shift_meet (yp p) 0 (xp q) 0 (by decide +kernel) t
  have n2 := shift_meet (yp q) 13 (xp r) 17 (by decide +kernel) t
  have n3 := shift_meet (yp r) 18 (yp root) 11 (by decide +kernel) t
  rw [xp_at] at n0
  rw [yp_at,xp_at] at n1 n2
  rw [yp_at,yp_at] at n3
  exact n3 (tr (n2 (tq (n1 (tp (n0 c7))))))
theorem h10_5 (t outer : Nat) (slack : Slack 8192 outer ((⟨5118,6144⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨5118,6144⟩ : Prog).at t) := by
  let root : Prog := ⟨5118,6144⟩
  let end8 : Prog := ⟨32804,39366⟩
  let end9 : Prog := ⟨98414,118098⟩
  let u9 : Prog := ⟨1105893,1327104⟩
  have tu9 := paid 8192 u9 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let v9 : Prog := ⟨138235,165888⟩
  have tv9 := paid 8192 v9 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p : Prog := ⟨163801,196608⟩
  have tp := paid 8192 p root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let q : Prog := ⟨1474215,1769472⟩
  have tq := paid 8192 q root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let r : Prog := ⟨737107,884736⟩
  have tr := paid 8192 r root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 10 end9 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c9 := m0 hx
  have x9 := shift_meet end9 0 (xp u9) 13 (by decide +kernel) t
  have y9 := shift_meet (yp u9) 13 (xp v9) 10 (by decide +kernel) t
  have z9 := shift_meet (yp v9) 10 end8 0 (by decide +kernel) t
  rw [xp_at] at x9
  rw [yp_at,xp_at] at y9
  rw [yp_at] at z9
  have c8 := z9 (tv9 (y9 (tu9 (x9 c9))))
  have n0 := shift_meet end8 0 (xp p) 15 (by decide +kernel) t
  have n1 := shift_meet (yp p) 0 (xp q) 0 (by decide +kernel) t
  have n2 := shift_meet (yp q) 11 (xp r) 10 (by decide +kernel) t
  have n3 := shift_meet (yp r) 11 (yp root) 7 (by decide +kernel) t
  rw [xp_at] at n0
  rw [yp_at,xp_at] at n1 n2
  rw [yp_at,yp_at] at n3
  exact n3 (tr (n2 (tq (n1 (tp (n0 c8))))))
theorem h10_3 (t outer : Nat) (slack : Slack 8192 outer ((⟨3070,18432⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨3070,18432⟩ : Prog).at t) := by
  let root : Prog := ⟨3070,18432⟩
  let end9 : Prog := ⟨59048,354294⟩
  let p : Prog := ⟨511,3072⟩
  have tp := paid 8192 p root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let q : Prog := ⟨589587,3538944⟩
  have tq := paid 8192 q root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let r : Prog := ⟨1179195,7077888⟩
  have tr := paid 8192 r root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 10 end9 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c9 := m0 hx
  have n0 := shift_meet end9 0 (xp p) 9 (by decide +kernel) t
  have n1 := shift_meet (yp p) 6 (xp q) 13 (by decide +kernel) t
  have n2 := shift_meet (yp q) 14 (xp r) 15 (by decide +kernel) t
  have n3 := shift_meet (yp r) 18 (yp root) 11 (by decide +kernel) t
  rw [xp_at] at n0
  rw [yp_at,xp_at] at n1 n2
  rw [yp_at,yp_at] at n3
  exact n3 (tr (n2 (tq (n1 (tp (n0 c9))))))
theorem h10_9 (t outer : Nat) (slack : Slack 8192 outer ((⟨9214,18432⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨9214,18432⟩ : Prog).at t) := by
  let root : Prog := ⟨9214,18432⟩
  let end8 : Prog := ⟨59048,118098⟩
  let end9 : Prog := ⟨177146,354294⟩
  let u9 : Prog := ⟨1990629,3981312⟩
  have tu9 := paid 8192 u9 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let v9 : Prog := ⟨248827,497664⟩
  have tv9 := paid 8192 v9 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p : Prog := ⟨294873,589824⟩
  have tp := paid 8192 p root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let q : Prog := ⟨2653863,5308416⟩
  have tq := paid 8192 q root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let r : Prog := ⟨1326931,2654208⟩
  have tr := paid 8192 r root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 10 end9 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c9 := m0 hx
  have x9 := shift_meet end9 0 (xp u9) 13 (by decide +kernel) t
  have y9 := shift_meet (yp u9) 13 (xp v9) 10 (by decide +kernel) t
  have z9 := shift_meet (yp v9) 10 end8 0 (by decide +kernel) t
  rw [xp_at] at x9
  rw [yp_at,xp_at] at y9
  rw [yp_at] at z9
  have c8 := z9 (tv9 (y9 (tu9 (x9 c9))))
  have n0 := shift_meet end8 0 (xp p) 15 (by decide +kernel) t
  have n1 := shift_meet (yp p) 0 (xp q) 0 (by decide +kernel) t
  have n2 := shift_meet (yp q) 11 (xp r) 10 (by decide +kernel) t
  have n3 := shift_meet (yp r) 11 (yp root) 7 (by decide +kernel) t
  rw [xp_at] at n0
  rw [yp_at,xp_at] at n1 n2
  rw [yp_at,yp_at] at n3
  exact n3 (tr (n2 (tq (n1 (tp (n0 c8))))))
theorem h10_15 (t outer : Nat) (slack : Slack 8192 outer ((⟨15358,18432⟩ : Prog).at t)) (get : Get outer) :
    Transfer ((⟨15358,18432⟩ : Prog).at t) := by
  let root : Prog := ⟨15358,18432⟩
  let end7 : Prog := ⟨32804,39366⟩
  let end8 : Prog := ⟨98414,118098⟩
  let end9 : Prog := ⟨295244,354294⟩
  let u9 : Prog := ⟨3317733,3981312⟩
  have tu9 := paid 8192 u9 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let v9 : Prog := ⟨414715,497664⟩
  have tv9 := paid 8192 v9 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let u8 : Prog := ⟨1105893,1327104⟩
  have tu8 := paid 8192 u8 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let v8 : Prog := ⟨138235,165888⟩
  have tv8 := paid 8192 v8 root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p : Prog := ⟨5242717,6291456⟩
  have tp := paid 8192 p root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let q : Prog := ⟨10485013,12582912⟩
  have tq := paid 8192 q root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let r : Prog := ⟨5897787,7077888⟩
  have tr := paid 8192 r root t outer (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  intro hx
  have m0 := shift_meet (xp root) 10 end9 0 (by decide +kernel) t
  rw [xp_at] at m0
  have c9 := m0 hx
  have x9 := shift_meet end9 0 (xp u9) 13 (by decide +kernel) t
  have y9 := shift_meet (yp u9) 13 (xp v9) 10 (by decide +kernel) t
  have z9 := shift_meet (yp v9) 10 end8 0 (by decide +kernel) t
  rw [xp_at] at x9
  rw [yp_at,xp_at] at y9
  rw [yp_at] at z9
  have c8 := z9 (tv9 (y9 (tu9 (x9 c9))))
  have x8 := shift_meet end8 0 (xp u8) 13 (by decide +kernel) t
  have y8 := shift_meet (yp u8) 13 (xp v8) 10 (by decide +kernel) t
  have z8 := shift_meet (yp v8) 10 end7 0 (by decide +kernel) t
  rw [xp_at] at x8
  rw [yp_at,xp_at] at y8
  rw [yp_at] at z8
  have c7 := z8 (tv8 (y8 (tu8 (x8 c8))))
  have n0 := shift_meet end7 0 (xp p) 20 (by decide +kernel) t
  have n1 := shift_meet (yp p) 20 (xp q) 21 (by decide +kernel) t
  have n2 := shift_meet (yp q) 21 (xp r) 17 (by decide +kernel) t
  have n3 := shift_meet (yp r) 18 (yp root) 11 (by decide +kernel) t
  rw [xp_at] at n0
  rw [yp_at,xp_at] at n1 n2
  rw [yp_at,yp_at] at n3
  exact n3 (tr (n2 (tq (n1 (tp (n0 c7))))))
#print axioms h11_1
#print axioms h11_5
#print axioms h11_3
#print axioms h11_9
#print axioms h11_15
#print axioms h10_1
#print axioms h10_5
#print axioms h10_3
#print axioms h10_9
#print axioms h10_15
end TailVecinos11_10
