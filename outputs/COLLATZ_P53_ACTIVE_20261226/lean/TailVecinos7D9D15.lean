import TailVecinos7Uniform
namespace TailVecinos7D9D15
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




theorem d9r0m3 (t outer : Nat) (slack : Slack 1048576 outer ((⟨1150,6912⟩ : Prog).at t)) (get : Get outer) : Transfer ((⟨1150,6912⟩ : Prog).at t) := by
  let root : Prog := ⟨1150,6912⟩
  let p0 : Prog := ⟨73701,442368⟩
  have tp0 := paid 1048576 p0 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨9211,55296⟩
  have tp1 := paid 1048576 p1 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨36825,221184⟩
  have tp2 := paid 1048576 p2 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p3 : Prog := ⟨165715,995328⟩
  have tp3 := paid 1048576 p3 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  have m0 := shift_meet (xp root) 5 (xp p0) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at m0
  have m1 := shift_meet (yp p0) 13 (xp p1) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at m1
  have m2 := shift_meet (yp p1) 10 (xp p2) 12 (by decide +kernel) t
  rw [yp_at,xp_at] at m2
  have m3 := shift_meet (yp p2) 5 (xp p3) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at m3
  have m4 := shift_meet (yp p3) 11 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at m4
  intro hx
  exact m4 (tp3 (m3 (tp2 (m2 (tp1 (m1 (tp0 (m0 hx))))))))
#print axioms d9r0m3

theorem d9r1m3 (t outer : Nat) (slack : Slack 1048576 outer ((⟨3454,6912⟩ : Prog).at t)) (get : Get outer) : Transfer ((⟨3454,6912⟩ : Prog).at t) := by
  let root : Prog := ⟨3454,6912⟩
  let p0 : Prog := ⟨221157,442368⟩
  have tp0 := paid 1048576 p0 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨27643,55296⟩
  have tp1 := paid 1048576 p1 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨110553,221184⟩
  have tp2 := paid 1048576 p2 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p3 : Prog := ⟨497491,995328⟩
  have tp3 := paid 1048576 p3 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  have m0 := shift_meet (xp root) 5 (xp p0) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at m0
  have m1 := shift_meet (yp p0) 13 (xp p1) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at m1
  have m2 := shift_meet (yp p1) 10 (xp p2) 12 (by decide +kernel) t
  rw [yp_at,xp_at] at m2
  have m3 := shift_meet (yp p2) 5 (xp p3) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at m3
  have m4 := shift_meet (yp p3) 11 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at m4
  intro hx
  exact m4 (tp3 (m3 (tp2 (m2 (tp1 (m1 (tp0 (m0 hx))))))))
#print axioms d9r1m3

theorem d9r2m3 (t outer : Nat) (slack : Slack 1048576 outer ((⟨5758,6912⟩ : Prog).at t)) (get : Get outer) : Transfer ((⟨5758,6912⟩ : Prog).at t) := by
  let root : Prog := ⟨5758,6912⟩
  let p0 : Prog := ⟨368613,442368⟩
  let p1 : Prog := ⟨46075,55296⟩
  have tp1 := paid 1048576 p1 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨184281,221184⟩
  have tp2 := paid 1048576 p2 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p3 : Prog := ⟨829267,995328⟩
  have tp3 := paid 1048576 p3 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let a : Prog := ⟨10485013,12582912⟩
  have ta := paid 1048576 a root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  have e0 := shift_meet (xp p0) 1 (xp a) 9 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp a) 12 (yp p0) 4 (by decide +kernel) t
  rw [yp_at,yp_at] at e1
  have tp0 : Transfer (p0.at t) := fun hx => e1 (ta (e0 hx))
  have m0 := shift_meet (xp root) 5 (xp p0) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at m0
  have m1 := shift_meet (yp p0) 13 (xp p1) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at m1
  have m2 := shift_meet (yp p1) 10 (xp p2) 12 (by decide +kernel) t
  rw [yp_at,xp_at] at m2
  have m3 := shift_meet (yp p2) 5 (xp p3) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at m3
  have m4 := shift_meet (yp p3) 11 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at m4
  intro hx
  exact m4 (tp3 (m3 (tp2 (m2 (tp1 (m1 (tp0 (m0 hx))))))))
#print axioms d9r2m3

theorem full9 (t outer : Nat) (slack : Slack 1048576 outer ((⟨1150,2304⟩ : Prog).at t)) (get : Get outer) : Transfer ((⟨1150,2304⟩ : Prog).at t) := by
  have cases : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  rcases cases with h0|h1|h2
  · have eq : (⟨1150,2304⟩ : Prog).at t = (⟨1150,6912⟩ : Prog).at (t/3) := by
      dsimp [Prog.at]
      omega
    rw [eq] at slack ⊢
    exact d9r0m3 (t/3) outer slack get
  · have eq : (⟨1150,2304⟩ : Prog).at t = (⟨3454,6912⟩ : Prog).at (t/3) := by
      dsimp [Prog.at]
      omega
    rw [eq] at slack ⊢
    exact d9r1m3 (t/3) outer slack get
  · have eq : (⟨1150,2304⟩ : Prog).at t = (⟨5758,6912⟩ : Prog).at (t/3) := by
      dsimp [Prog.at]
      omega
    rw [eq] at slack ⊢
    exact d9r2m3 (t/3) outer slack get
#print axioms full9

theorem d15r1m2 (t outer : Nat) (slack : Slack 1048576 outer ((⟨4222,4608⟩ : Prog).at t)) (get : Get outer) : Transfer ((⟨4222,4608⟩ : Prog).at t) := by
  let root : Prog := ⟨4222,4608⟩
  let p0 : Prog := ⟨270309,294912⟩
  have tp0 := paid 1048576 p0 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨33787,36864⟩
  have tp1 := paid 1048576 p1 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨135129,147456⟩
  have tp2 := paid 1048576 p2 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p3 : Prog := ⟨608083,663552⟩
  have tp3 := paid 1048576 p3 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  have m0 := shift_meet (xp root) 5 (xp p0) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at m0
  have m1 := shift_meet (yp p0) 13 (xp p1) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at m1
  have m2 := shift_meet (yp p1) 10 (xp p2) 12 (by decide +kernel) t
  rw [yp_at,xp_at] at m2
  have m3 := shift_meet (yp p2) 5 (xp p3) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at m3
  have m4 := shift_meet (yp p3) 11 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at m4
  intro hx
  exact m4 (tp3 (m3 (tp2 (m2 (tp1 (m1 (tp0 (m0 hx))))))))
#print axioms d15r1m2

theorem d15r0m4 (t outer : Nat) (slack : Slack 1048576 outer ((⟨1918,9216⟩ : Prog).at t)) (get : Get outer) : Transfer ((⟨1918,9216⟩ : Prog).at t) := by
  let root : Prog := ⟨1918,9216⟩
  let p0 : Prog := ⟨122853,589824⟩
  have tp0 := paid 1048576 p0 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨15355,73728⟩
  have tp1 := paid 1048576 p1 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨61401,294912⟩
  have tp2 := paid 1048576 p2 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p3 : Prog := ⟨276307,1327104⟩
  have tp3 := paid 1048576 p3 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  have m0 := shift_meet (xp root) 5 (xp p0) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at m0
  have m1 := shift_meet (yp p0) 13 (xp p1) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at m1
  have m2 := shift_meet (yp p1) 10 (xp p2) 12 (by decide +kernel) t
  rw [yp_at,xp_at] at m2
  have m3 := shift_meet (yp p2) 5 (xp p3) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at m3
  have m4 := shift_meet (yp p3) 11 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at m4
  intro hx
  exact m4 (tp3 (m3 (tp2 (m2 (tp1 (m1 (tp0 (m0 hx))))))))
#print axioms d15r0m4

theorem d15r6m8 (t outer : Nat) (slack : Slack 1048576 outer ((⟨15742,18432⟩ : Prog).at t)) (get : Get outer) : Transfer ((⟨15742,18432⟩ : Prog).at t) := by
  let root : Prog := ⟨15742,18432⟩
  let p0 : Prog := ⟨1007589,1179648⟩
  have tp0 := paid 1048576 p0 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨125947,147456⟩
  have tp1 := paid 1048576 p1 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨503769,589824⟩
  have tp2 := paid 1048576 p2 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p3 : Prog := ⟨2266963,2654208⟩
  have tp3 := paid 1048576 p3 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  have m0 := shift_meet (xp root) 5 (xp p0) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at m0
  have m1 := shift_meet (yp p0) 13 (xp p1) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at m1
  have m2 := shift_meet (yp p1) 10 (xp p2) 12 (by decide +kernel) t
  rw [yp_at,xp_at] at m2
  have m3 := shift_meet (yp p2) 5 (xp p3) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at m3
  have m4 := shift_meet (yp p3) 11 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at m4
  intro hx
  exact m4 (tp3 (m3 (tp2 (m2 (tp1 (m1 (tp0 (m0 hx))))))))
#print axioms d15r6m8

theorem d15r10m16 (t outer : Nat) (slack : Slack 1048576 outer ((⟨24958,36864⟩ : Prog).at t)) (get : Get outer) : Transfer ((⟨24958,36864⟩ : Prog).at t) := by
  let root : Prog := ⟨24958,36864⟩
  let p0 : Prog := ⟨1597413,2359296⟩
  have tp0 := paid 1048576 p0 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨199675,294912⟩
  have tp1 := paid 1048576 p1 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨798681,1179648⟩
  have tp2 := paid 1048576 p2 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p3 : Prog := ⟨3594067,5308416⟩
  have tp3 := paid 1048576 p3 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  have m0 := shift_meet (xp root) 5 (xp p0) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at m0
  have m1 := shift_meet (yp p0) 13 (xp p1) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at m1
  have m2 := shift_meet (yp p1) 10 (xp p2) 12 (by decide +kernel) t
  rw [yp_at,xp_at] at m2
  have m3 := shift_meet (yp p2) 5 (xp p3) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at m3
  have m4 := shift_meet (yp p3) 11 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at m4
  intro hx
  exact m4 (tp3 (m3 (tp2 (m2 (tp1 (m1 (tp0 (m0 hx))))))))
#print axioms d15r10m16

theorem d15r18m32 (t outer : Nat) (slack : Slack 1048576 outer ((⟨43390,73728⟩ : Prog).at t)) (get : Get outer) : Transfer ((⟨43390,73728⟩ : Prog).at t) := by
  let root : Prog := ⟨43390,73728⟩
  let p0 : Prog := ⟨2777061,4718592⟩
  have tp0 := paid 1048576 p0 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨347131,589824⟩
  have tp1 := paid 1048576 p1 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨1388505,2359296⟩
  have tp2 := paid 1048576 p2 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p3 : Prog := ⟨6248275,10616832⟩
  have tp3 := paid 1048576 p3 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  have m0 := shift_meet (xp root) 5 (xp p0) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at m0
  have m1 := shift_meet (yp p0) 13 (xp p1) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at m1
  have m2 := shift_meet (yp p1) 10 (xp p2) 12 (by decide +kernel) t
  rw [yp_at,xp_at] at m2
  have m3 := shift_meet (yp p2) 5 (xp p3) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at m3
  have m4 := shift_meet (yp p3) 11 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at m4
  intro hx
  exact m4 (tp3 (m3 (tp2 (m2 (tp1 (m1 (tp0 (m0 hx))))))))
#print axioms d15r18m32

theorem d15r34m96 (t outer : Nat) (slack : Slack 1048576 outer ((⟨80254,221184⟩ : Prog).at t)) (get : Get outer) : Transfer ((⟨80254,221184⟩ : Prog).at t) := by
  let root : Prog := ⟨80254,221184⟩
  let p0 : Prog := ⟨5136357,14155776⟩
  have tp0 := paid 1048576 p0 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨642043,1769472⟩
  have tp1 := paid 1048576 p1 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨2568153,7077888⟩
  have tp2 := paid 1048576 p2 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p3 : Prog := ⟨11556691,31850496⟩
  have tp3 := paid 1048576 p3 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  have m0 := shift_meet (xp root) 5 (xp p0) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at m0
  have m1 := shift_meet (yp p0) 13 (xp p1) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at m1
  have m2 := shift_meet (yp p1) 10 (xp p2) 12 (by decide +kernel) t
  rw [yp_at,xp_at] at m2
  have m3 := shift_meet (yp p2) 5 (xp p3) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at m3
  have m4 := shift_meet (yp p3) 11 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at m4
  intro hx
  exact m4 (tp3 (m3 (tp2 (m2 (tp1 (m1 (tp0 (m0 hx))))))))
#print axioms d15r34m96

theorem d15r66m96 (t outer : Nat) (slack : Slack 1048576 outer ((⟨153982,221184⟩ : Prog).at t)) (get : Get outer) : Transfer ((⟨153982,221184⟩ : Prog).at t) := by
  let root : Prog := ⟨153982,221184⟩
  let p0 : Prog := ⟨9854949,14155776⟩
  have tp0 := paid 1048576 p0 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨1231867,1769472⟩
  have tp1 := paid 1048576 p1 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p2 : Prog := ⟨4927449,7077888⟩
  have tp2 := paid 1048576 p2 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p3 : Prog := ⟨22173523,31850496⟩
  have tp3 := paid 1048576 p3 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  have m0 := shift_meet (xp root) 5 (xp p0) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at m0
  have m1 := shift_meet (yp p0) 13 (xp p1) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at m1
  have m2 := shift_meet (yp p1) 10 (xp p2) 12 (by decide +kernel) t
  rw [yp_at,xp_at] at m2
  have m3 := shift_meet (yp p2) 5 (xp p3) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at m3
  have m4 := shift_meet (yp p3) 11 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at m4
  intro hx
  exact m4 (tp3 (m3 (tp2 (m2 (tp1 (m1 (tp0 (m0 hx))))))))
#print axioms d15r66m96

theorem d15r2m96 (t outer : Nat) (slack : Slack 1048576 outer ((⟨6526,221184⟩ : Prog).at t)) (get : Get outer) : Transfer ((⟨6526,221184⟩ : Prog).at t) := by
  let root : Prog := ⟨6526,221184⟩
  let p0 : Prog := ⟨417765,14155776⟩
  have tp0 := paid 1048576 p0 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p1 : Prog := ⟨52219,1769472⟩
  let p2 : Prog := ⟨208857,7077888⟩
  have tp2 := paid 1048576 p2 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let p3 : Prog := ⟨939859,31850496⟩
  have tp3 := paid 1048576 p3 root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  let a : Prog := ⟨2899,98304⟩
  have ta := paid 1048576 a root t outer  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) slack get
  have e0 := shift_meet (xp p1) 16 (xp a) 15 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp a) 11 (yp p1) 12 (by decide +kernel) t
  rw [yp_at,yp_at] at e1
  have tp1 : Transfer (p1.at t) := fun hx => e1 (ta (e0 hx))
  have m0 := shift_meet (xp root) 5 (xp p0) 11 (by decide +kernel) t
  rw [xp_at,xp_at] at m0
  have m1 := shift_meet (yp p0) 13 (xp p1) 10 (by decide +kernel) t
  rw [yp_at,xp_at] at m1
  have m2 := shift_meet (yp p1) 10 (xp p2) 12 (by decide +kernel) t
  rw [yp_at,xp_at] at m2
  have m3 := shift_meet (yp p2) 5 (xp p3) 4 (by decide +kernel) t
  rw [yp_at,xp_at] at m3
  have m4 := shift_meet (yp p3) 11 (yp root) 7 (by decide +kernel) t
  rw [yp_at,yp_at] at m4
  intro hx
  exact m4 (tp3 (m3 (tp2 (m2 (tp1 (m1 (tp0 (m0 hx))))))))
#print axioms d15r2m96

theorem full15 (t outer : Nat) (slack : Slack 1048576 outer ((⟨1918,2304⟩ : Prog).at t)) (get : Get outer) : Transfer ((⟨1918,2304⟩ : Prog).at t) := by
  have cases : t%2=1 ∨ t%4=0 ∨ t%8=6 ∨ t%16=10 ∨ t%32=18 ∨ t%96=34 ∨ t%96=66 ∨ t%96=2 := by omega
  rcases cases with h0|h1|h2|h3|h4|h5|h6|h7
  · have eq : (⟨1918,2304⟩ : Prog).at t = (⟨4222,4608⟩ : Prog).at (t/2) := by
      dsimp [Prog.at]
      omega
    rw [eq] at slack ⊢
    exact d15r1m2 (t/2) outer slack get
  · have eq : (⟨1918,2304⟩ : Prog).at t = (⟨1918,9216⟩ : Prog).at (t/4) := by
      dsimp [Prog.at]
      omega
    rw [eq] at slack ⊢
    exact d15r0m4 (t/4) outer slack get
  · have eq : (⟨1918,2304⟩ : Prog).at t = (⟨15742,18432⟩ : Prog).at (t/8) := by
      dsimp [Prog.at]
      omega
    rw [eq] at slack ⊢
    exact d15r6m8 (t/8) outer slack get
  · have eq : (⟨1918,2304⟩ : Prog).at t = (⟨24958,36864⟩ : Prog).at (t/16) := by
      dsimp [Prog.at]
      omega
    rw [eq] at slack ⊢
    exact d15r10m16 (t/16) outer slack get
  · have eq : (⟨1918,2304⟩ : Prog).at t = (⟨43390,73728⟩ : Prog).at (t/32) := by
      dsimp [Prog.at]
      omega
    rw [eq] at slack ⊢
    exact d15r18m32 (t/32) outer slack get
  · have eq : (⟨1918,2304⟩ : Prog).at t = (⟨80254,221184⟩ : Prog).at (t/96) := by
      dsimp [Prog.at]
      omega
    rw [eq] at slack ⊢
    exact d15r34m96 (t/96) outer slack get
  · have eq : (⟨1918,2304⟩ : Prog).at t = (⟨153982,221184⟩ : Prog).at (t/96) := by
      dsimp [Prog.at]
      omega
    rw [eq] at slack ⊢
    exact d15r66m96 (t/96) outer slack get
  · have eq : (⟨1918,2304⟩ : Prog).at t = (⟨6526,221184⟩ : Prog).at (t/96) := by
      dsimp [Prog.at]
      omega
    rw [eq] at slack ⊢
    exact d15r2m96 (t/96) outer slack get
#print axioms full15
end TailVecinos7D9D15
