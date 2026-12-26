import TailBudgetScope
namespace TailFlattenBudget
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
open TailBudget (Slack)
open JointGate92V7Last22Guard (AvoidGate)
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


private theorem bridge_n51_r0 (u : Nat) (p1 : Transfer (Phase51RouteBooks.r0_s1 u)) (p2 : Transfer (Phase51RouteBooks.r0_s2 u)) (p3 : Transfer (Phase51RouteBooks.r0_s3 u)) (p4 : Transfer (Phase51RouteBooks.r0_s4 u)) : Transfer (Phase51RouteBooks.r0_a u) := by
  intro hx
  have h1 := (P53Three.meeting (Phase51RouteBooks.r0_p0 u) (Phase51RouteBooks.r0_p1 u)).mp hx
  have h2 := p1 h1
  have h3 := (P53Three.meeting (Phase51RouteBooks.r0_p2 u) (Phase51RouteBooks.r0_p3 u)).mp h2
  have h4 := p2 h3
  have h5 := (P53Three.meeting (Phase51RouteBooks.r0_p4 u) (Phase51RouteBooks.r0_p5 u)).mp h4
  have h6 := p3 h5
  have h7 := (P53Three.meeting (Phase51RouteBooks.r0_p6 u) (Phase51RouteBooks.r0_p7 u)).mp h6
  have h8 := p4 h7
  exact (P53Three.meeting (Phase51RouteBooks.r0_p8 u) (Phase51RouteBooks.r0_p9 u)).mp h8

private theorem bridge_n51_r2 (u : Nat) (p1 : Transfer (Phase51RouteBooks.r2_s1 u)) (p2 : Transfer (Phase51RouteBooks.r2_s2 u)) (p3 : Transfer (Phase51RouteBooks.r2_s3 u)) (p4 : Transfer (Phase51RouteBooks.r2_s4 u)) (p5 : Transfer (Phase51RouteBooks.r2_s5 u)) (p6 : Transfer (Phase51RouteBooks.r2_s6 u)) : Transfer (Phase51RouteBooks.r2_a u) := by
  intro hx
  have h1 := (P53Three.meeting (Phase51RouteBooks.r2_p0 u) (Phase51RouteBooks.r2_p1 u)).mp hx
  have h2 := p1 h1
  have h3 := (P53Three.meeting (Phase51RouteBooks.r2_p2 u) (Phase51RouteBooks.r2_p3 u)).mp h2
  have h4 := p2 h3
  have h5 := (P53Three.meeting (Phase51RouteBooks.r2_p4 u) (Phase51RouteBooks.r2_p5 u)).mp h4
  have h6 := p3 h5
  have h7 := (P53Three.meeting (Phase51RouteBooks.r2_p6 u) (Phase51RouteBooks.r2_p7 u)).mp h6
  have h8 := p4 h7
  have h9 := (P53Three.meeting (Phase51RouteBooks.r2_p8 u) (Phase51RouteBooks.r2_p9 u)).mp h8
  have h10 := p5 h9
  have h11 := (P53Three.meeting (Phase51RouteBooks.r2_p10 u) (Phase51RouteBooks.r2_p11 u)).mp h10
  have h12 := p6 h11
  exact (P53Three.meeting (Phase51RouteBooks.r2_p12 u) (Phase51RouteBooks.r2_p13 u)).mp h12

private theorem bridge_n1569_r0 (u : Nat) (p1 : Transfer (Phase1569RouteBooks.r0_s1 u)) (p2 : Transfer (Phase1569RouteBooks.r0_s2 u)) (p3 : Transfer (Phase1569RouteBooks.r0_s3 u)) (p4 : Transfer (Phase1569RouteBooks.r0_s4 u)) : Transfer (Phase1569RouteBooks.r0_a u) := by
  intro hx
  have h1 := (P53Three.meeting (Phase1569RouteBooks.r0_p0 u) (Phase1569RouteBooks.r0_p1 u)).mp hx
  have h2 := p1 h1
  have h3 := (P53Three.meeting (Phase1569RouteBooks.r0_p2 u) (Phase1569RouteBooks.r0_p3 u)).mp h2
  have h4 := p2 h3
  have h5 := (P53Three.meeting (Phase1569RouteBooks.r0_p4 u) (Phase1569RouteBooks.r0_p5 u)).mp h4
  have h6 := p3 h5
  have h7 := (P53Three.meeting (Phase1569RouteBooks.r0_p6 u) (Phase1569RouteBooks.r0_p7 u)).mp h6
  have h8 := p4 h7
  exact (P53Three.meeting (Phase1569RouteBooks.r0_p8 u) (Phase1569RouteBooks.r0_p9 u)).mp h8

private theorem bridge_n1569_r2 (u : Nat) (p1 : Transfer (Phase1569RouteBooks.r2_s1 u)) (p2 : Transfer (Phase1569RouteBooks.r2_s2 u)) (p3 : Transfer (Phase1569RouteBooks.r2_s3 u)) (p4 : Transfer (Phase1569RouteBooks.r2_s4 u)) (p5 : Transfer (Phase1569RouteBooks.r2_s5 u)) (p6 : Transfer (Phase1569RouteBooks.r2_s6 u)) (p7 : Transfer (Phase1569RouteBooks.r2_s7 u)) (p8 : Transfer (Phase1569RouteBooks.r2_s8 u)) (p9 : Transfer (Phase1569RouteBooks.r2_s9 u)) (p10 : Transfer (Phase1569RouteBooks.r2_s10 u)) (p11 : Transfer (Phase1569RouteBooks.r2_s11 u)) (p12 : Transfer (Phase1569RouteBooks.r2_s12 u)) (p13 : Transfer (Phase1569RouteBooks.r2_s13 u)) (p14 : Transfer (Phase1569RouteBooks.r2_s14 u)) : Transfer (Phase1569RouteBooks.r2_a u) := by
  intro hx
  have h1 := (P53Three.meeting (Phase1569RouteBooks.r2_p0 u) (Phase1569RouteBooks.r2_p1 u)).mp hx
  have h2 := p1 h1
  have h3 := (P53Three.meeting (Phase1569RouteBooks.r2_p2 u) (Phase1569RouteBooks.r2_p3 u)).mp h2
  have h4 := p2 h3
  have h5 := (P53Three.meeting (Phase1569RouteBooks.r2_p4 u) (Phase1569RouteBooks.r2_p5 u)).mp h4
  have h6 := p3 h5
  have h7 := (P53Three.meeting (Phase1569RouteBooks.r2_p6 u) (Phase1569RouteBooks.r2_p7 u)).mp h6
  have h8 := p4 h7
  have h9 := (P53Three.meeting (Phase1569RouteBooks.r2_p8 u) (Phase1569RouteBooks.r2_p9 u)).mp h8
  have h10 := p5 h9
  have h11 := (P53Three.meeting (Phase1569RouteBooks.r2_p10 u) (Phase1569RouteBooks.r2_p11 u)).mp h10
  have h12 := p6 h11
  have h13 := (P53Three.meeting (Phase1569RouteBooks.r2_p12 u) (Phase1569RouteBooks.r2_p13 u)).mp h12
  have h14 := p7 h13
  have h15 := (P53Three.meeting (Phase1569RouteBooks.r2_p14 u) (Phase1569RouteBooks.r2_p15 u)).mp h14
  have h16 := p8 h15
  have h17 := (P53Three.meeting (Phase1569RouteBooks.r2_p16 u) (Phase1569RouteBooks.r2_p17 u)).mp h16
  have h18 := p9 h17
  have h19 := (P53Three.meeting (Phase1569RouteBooks.r2_p18 u) (Phase1569RouteBooks.r2_p19 u)).mp h18
  have h20 := p10 h19
  have h21 := (P53Three.meeting (Phase1569RouteBooks.r2_p20 u) (Phase1569RouteBooks.r2_p21 u)).mp h20
  have h22 := p11 h21
  have h23 := (P53Three.meeting (Phase1569RouteBooks.r2_p22 u) (Phase1569RouteBooks.r2_p23 u)).mp h22
  have h24 := p12 h23
  have h25 := (P53Three.meeting (Phase1569RouteBooks.r2_p24 u) (Phase1569RouteBooks.r2_p25 u)).mp h24
  have h26 := p13 h25
  have h27 := (P53Three.meeting (Phase1569RouteBooks.r2_p26 u) (Phase1569RouteBooks.r2_p27 u)).mp h26
  have h28 := p14 h27
  exact (P53Three.meeting (Phase1569RouteBooks.r2_p28 u) (Phase1569RouteBooks.r2_p29 u)).mp h28

private theorem bridge_n829_r0 (u : Nat) (p1 : Transfer (Phase829Books.r0_s1 u)) (p2 : Transfer (Phase829Books.r0_s2 u)) (p3 : Transfer (Phase829Books.r0_s3 u)) (p4 : Transfer (Phase829Books.r0_s4 u)) (p5 : Transfer (Phase829Books.r0_s5 u)) (p6 : Transfer (Phase829Books.r0_s6 u)) : Transfer (Phase829Books.r0_a u) := by
  intro hx
  have h1 := (P53Three.meeting (Phase829Books.r0_p0 u) (Phase829Books.r0_p1 u)).mp hx
  have h2 := p1 h1
  have h3 := (P53Three.meeting (Phase829Books.r0_p2 u) (Phase829Books.r0_p3 u)).mp h2
  have h4 := p2 h3
  have h5 := (P53Three.meeting (Phase829Books.r0_p4 u) (Phase829Books.r0_p5 u)).mp h4
  have h6 := p3 h5
  have h7 := (P53Three.meeting (Phase829Books.r0_p6 u) (Phase829Books.r0_p7 u)).mp h6
  have h8 := p4 h7
  have h9 := (P53Three.meeting (Phase829Books.r0_p8 u) (Phase829Books.r0_p9 u)).mp h8
  have h10 := p5 h9
  have h11 := (P53Three.meeting (Phase829Books.r0_p10 u) (Phase829Books.r0_p11 u)).mp h10
  have h12 := p6 h11
  exact (P53Three.meeting (Phase829Books.r0_p12 u) (Phase829Books.r0_p13 u)).mp h12

private theorem bridge_n829_r1 (u : Nat) (p1 : Transfer (Phase829Books.r1_s1 u)) (p2 : Transfer (Phase829Books.r1_s2 u)) : Transfer (Phase829Books.r1_a u) := by
  intro hx
  have h1 := (P53Three.meeting (Phase829Books.r1_p0 u) (Phase829Books.r1_p1 u)).mp hx
  have h2 := p1 h1
  have h3 := (P53Three.meeting (Phase829Books.r1_p2 u) (Phase829Books.r1_p3 u)).mp h2
  have h4 := p2 h3
  exact (P53Three.meeting (Phase829Books.r1_p4 u) (Phase829Books.r1_p5 u)).mp h4

private theorem bridge_multi_r2041 (u : Nat) (p1 : Transfer (MultiPhaseBooks.r2041_s1 u)) (p2 : Transfer (MultiPhaseBooks.r2041_s2 u)) (p3 : Transfer (MultiPhaseBooks.r2041_s3 u)) (p4 : Transfer (MultiPhaseBooks.r2041_s4 u)) (p5 : Transfer (MultiPhaseBooks.r2041_s5 u)) : Transfer (MultiPhaseBooks.r2041_a u) := by
  intro hx
  have h1 := (P53Three.meeting (MultiPhaseBooks.r2041_p0 u) (MultiPhaseBooks.r2041_p1 u)).mp hx
  have h2 := p1 h1
  have h3 := (P53Three.meeting (MultiPhaseBooks.r2041_p2 u) (MultiPhaseBooks.r2041_p3 u)).mp h2
  have h4 := p2 h3
  have h5 := (P53Three.meeting (MultiPhaseBooks.r2041_p4 u) (MultiPhaseBooks.r2041_p5 u)).mp h4
  have h6 := p3 h5
  have h7 := (P53Three.meeting (MultiPhaseBooks.r2041_p6 u) (MultiPhaseBooks.r2041_p7 u)).mp h6
  have h8 := p4 h7
  have h9 := (P53Three.meeting (MultiPhaseBooks.r2041_p8 u) (MultiPhaseBooks.r2041_p9 u)).mp h8
  have h10 := p5 h9
  exact (P53Three.meeting (MultiPhaseBooks.r2041_p10 u) (MultiPhaseBooks.r2041_p11 u)).mp h10

private theorem bridge_multi_r555 (u : Nat) (p1 : Transfer (MultiPhaseBooks.r555_s1 u)) (p2 : Transfer (MultiPhaseBooks.r555_s2 u)) (p3 : Transfer (MultiPhaseBooks.r555_s3 u)) (p4 : Transfer (MultiPhaseBooks.r555_s4 u)) (p5 : Transfer (MultiPhaseBooks.r555_s5 u)) (p6 : Transfer (MultiPhaseBooks.r555_s6 u)) : Transfer (MultiPhaseBooks.r555_a u) := by
  intro hx
  have h1 := (P53Three.meeting (MultiPhaseBooks.r555_p0 u) (MultiPhaseBooks.r555_p1 u)).mp hx
  have h2 := p1 h1
  have h3 := (P53Three.meeting (MultiPhaseBooks.r555_p2 u) (MultiPhaseBooks.r555_p3 u)).mp h2
  have h4 := p2 h3
  have h5 := (P53Three.meeting (MultiPhaseBooks.r555_p4 u) (MultiPhaseBooks.r555_p5 u)).mp h4
  have h6 := p3 h5
  have h7 := (P53Three.meeting (MultiPhaseBooks.r555_p6 u) (MultiPhaseBooks.r555_p7 u)).mp h6
  have h8 := p4 h7
  have h9 := (P53Three.meeting (MultiPhaseBooks.r555_p8 u) (MultiPhaseBooks.r555_p9 u)).mp h8
  have h10 := p5 h9
  have h11 := (P53Three.meeting (MultiPhaseBooks.r555_p10 u) (MultiPhaseBooks.r555_p11 u)).mp h10
  have h12 := p6 h11
  exact (P53Three.meeting (MultiPhaseBooks.r555_p12 u) (MultiPhaseBooks.r555_p13 u)).mp h12

private theorem bridge_multi_r1239a (u : Nat) (p1 : Transfer (MultiPhaseBooks.r1239a_s1 u)) (p2 : Transfer (MultiPhaseBooks.r1239a_s2 u)) (p3 : Transfer (MultiPhaseBooks.r1239a_s3 u)) : Transfer (MultiPhaseBooks.r1239a_a u) := by
  intro hx
  have h1 := (P53Three.meeting (MultiPhaseBooks.r1239a_p0 u) (MultiPhaseBooks.r1239a_p1 u)).mp hx
  have h2 := p1 h1
  have h3 := (P53Three.meeting (MultiPhaseBooks.r1239a_p2 u) (MultiPhaseBooks.r1239a_p3 u)).mp h2
  have h4 := p2 h3
  have h5 := (P53Three.meeting (MultiPhaseBooks.r1239a_p4 u) (MultiPhaseBooks.r1239a_p5 u)).mp h4
  have h6 := p3 h5
  exact (P53Three.meeting (MultiPhaseBooks.r1239a_p6 u) (MultiPhaseBooks.r1239a_p7 u)).mp h6

private theorem bridge_multi_r1239b (u : Nat) (p1 : Transfer (MultiPhaseBooks.r1239b_s1 u)) (p2 : Transfer (MultiPhaseBooks.r1239b_s2 u)) (p3 : Transfer (MultiPhaseBooks.r1239b_s3 u)) (p4 : Transfer (MultiPhaseBooks.r1239b_s4 u)) : Transfer (MultiPhaseBooks.r1239b_a u) := by
  intro hx
  have h1 := (P53Three.meeting (MultiPhaseBooks.r1239b_p0 u) (MultiPhaseBooks.r1239b_p1 u)).mp hx
  have h2 := p1 h1
  have h3 := (P53Three.meeting (MultiPhaseBooks.r1239b_p2 u) (MultiPhaseBooks.r1239b_p3 u)).mp h2
  have h4 := p2 h3
  have h5 := (P53Three.meeting (MultiPhaseBooks.r1239b_p4 u) (MultiPhaseBooks.r1239b_p5 u)).mp h4
  have h6 := p3 h5
  have h7 := (P53Three.meeting (MultiPhaseBooks.r1239b_p6 u) (MultiPhaseBooks.r1239b_p7 u)).mp h6
  have h8 := p4 h7
  exact (P53Three.meeting (MultiPhaseBooks.r1239b_p8 u) (MultiPhaseBooks.r1239b_p9 u)).mp h8

private theorem bridge_multi_r405a (u : Nat) (p1 : Transfer (MultiPhaseBooks.r405a_s1 u)) (p2 : Transfer (MultiPhaseBooks.r405a_s2 u)) (p3 : Transfer (MultiPhaseBooks.r405a_s3 u)) (p4 : Transfer (MultiPhaseBooks.r405a_s4 u)) : Transfer (MultiPhaseBooks.r405a_a u) := by
  intro hx
  have h1 := (P53Three.meeting (MultiPhaseBooks.r405a_p0 u) (MultiPhaseBooks.r405a_p1 u)).mp hx
  have h2 := p1 h1
  have h3 := (P53Three.meeting (MultiPhaseBooks.r405a_p2 u) (MultiPhaseBooks.r405a_p3 u)).mp h2
  have h4 := p2 h3
  have h5 := (P53Three.meeting (MultiPhaseBooks.r405a_p4 u) (MultiPhaseBooks.r405a_p5 u)).mp h4
  have h6 := p3 h5
  have h7 := (P53Three.meeting (MultiPhaseBooks.r405a_p6 u) (MultiPhaseBooks.r405a_p7 u)).mp h6
  have h8 := p4 h7
  exact (P53Three.meeting (MultiPhaseBooks.r405a_p8 u) (MultiPhaseBooks.r405a_p9 u)).mp h8

private theorem bridge_multi_r405b (u : Nat) (p1 : Transfer (MultiPhaseBooks.r405b_s1 u)) (p2 : Transfer (MultiPhaseBooks.r405b_s2 u)) (p3 : Transfer (MultiPhaseBooks.r405b_s3 u)) (p4 : Transfer (MultiPhaseBooks.r405b_s4 u)) (p5 : Transfer (MultiPhaseBooks.r405b_s5 u)) : Transfer (MultiPhaseBooks.r405b_a u) := by
  intro hx
  have h1 := (P53Three.meeting (MultiPhaseBooks.r405b_p0 u) (MultiPhaseBooks.r405b_p1 u)).mp hx
  have h2 := p1 h1
  have h3 := (P53Three.meeting (MultiPhaseBooks.r405b_p2 u) (MultiPhaseBooks.r405b_p3 u)).mp h2
  have h4 := p2 h3
  have h5 := (P53Three.meeting (MultiPhaseBooks.r405b_p4 u) (MultiPhaseBooks.r405b_p5 u)).mp h4
  have h6 := p3 h5
  have h7 := (P53Three.meeting (MultiPhaseBooks.r405b_p6 u) (MultiPhaseBooks.r405b_p7 u)).mp h6
  have h8 := p4 h7
  have h9 := (P53Three.meeting (MultiPhaseBooks.r405b_p8 u) (MultiPhaseBooks.r405b_p9 u)).mp h8
  have h10 := p5 h9
  exact (P53Three.meeting (MultiPhaseBooks.r405b_p10 u) (MultiPhaseBooks.r405b_p11 u)).mp h10

private theorem noThreeOfLive {i : Nat} (hl : P53Balance.Live i) :
    ¬3 ∣ i+1 := by
  have hneed : P53Weighted.Need i := ((P53Local521.liveSpec i).mp hl.1).1
  have hadmitted : A11OrderedRestoration.Admitted i := hneed.1.1
  have hprior : CollatzResidualBase0Rank0A11Favorable.PriorAdmitted i := hadmitted.1
  have helig : VecinosResiduals.Eligible0 i := hprior.2.1
  exact helig.1

theorem restore_multi_r2041 (B u outer : Nat) (hb : 131072≤B)
    (slack : Slack B outer (MultiPhaseBooks.r2041_a u)) (get : Get outer)  :
    Transfer (MultiPhaseBooks.r2041_a u) := by
  let root : Prog := ⟨2041,2048⟩
  have hs : Slack B outer (root.at u) := by exact slack
  have q1 : Transfer (MultiPhaseBooks.r2041_s1 (0+1*u)) := by
    have pp := paid B ⟨49009,49152⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 49009≤131072*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 49152≤131072*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r2041_s1 (0+1*u)=49009+49152*u by unfold MultiPhaseBooks.r2041_s1; omega] using pp
  have q2 : Transfer (MultiPhaseBooks.r2041_s2 (0+1*u)) := by
    have pp := paid B ⟨200743909,201326592⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 200743909≤131072*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 201326592≤131072*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r2041_s2 (0+1*u)=200743909+201326592*u by unfold MultiPhaseBooks.r2041_s2; omega] using pp
  have q3 : Transfer (MultiPhaseBooks.r2041_s3 (0+1*u)) := by
    have pp := paid B ⟨1488669,1492992⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 1488669≤131072*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 1492992≤131072*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r2041_s3 (0+1*u)=1488669+1492992*u by unfold MultiPhaseBooks.r2041_s3; omega] using pp
  have q4 : Transfer (MultiPhaseBooks.r2041_s4 (0+1*u)) := by
    have pp := paid B ⟨1176231,1179648⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 1176231≤131072*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 1179648≤131072*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r2041_s4 (0+1*u)=1176231+1179648*u by unfold MultiPhaseBooks.r2041_s4; omega] using pp
  have q5 : Transfer (MultiPhaseBooks.r2041_s5 (0+1*u)) := by
    have pp := paid B ⟨49003,49152⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 49003≤131072*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 49152≤131072*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r2041_s5 (0+1*u)=49003+49152*u by unfold MultiPhaseBooks.r2041_s5; omega] using pp
  have node6 := bridge_multi_r2041 (0+1*u) q1 q2 q3 q4 q5
  simpa only [Nat.zero_add,Nat.one_mul] using node6

theorem restore_multi_r555 (B u outer : Nat) (hb : 65536≤B)
    (slack : Slack B outer (MultiPhaseBooks.r555_a u)) (get : Get outer)  :
    Transfer (MultiPhaseBooks.r555_a u) := by
  let root : Prog := ⟨555,2048⟩
  have hs : Slack B outer (root.at u) := by exact slack
  have q1 : Transfer (MultiPhaseBooks.r555_s1 (0+1*u)) := by
    have pp := paid B ⟨6673,24576⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 6673≤65536*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 24576≤65536*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r555_s1 (0+1*u)=6673+24576*u by unfold MultiPhaseBooks.r555_s1; omega] using pp
  have q2 : Transfer (MultiPhaseBooks.r555_s2 (0+1*u)) := by
    have pp := paid B ⟨53389,196608⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 53389≤65536*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 196608≤65536*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r555_s2 (0+1*u)=53389+196608*u by unfold MultiPhaseBooks.r555_s2; omega] using pp
  have q3 : Transfer (MultiPhaseBooks.r555_s3 (0+1*u)) := by
    have pp := paid B ⟨240253,884736⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 240253≤65536*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 884736≤65536*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r555_s3 (0+1*u)=240253+884736*u by unfold MultiPhaseBooks.r555_s3; omega] using pp
  have q4 : Transfer (MultiPhaseBooks.r555_s4 (0+1*u)) := by
    have pp := paid B ⟨1081141,3981312⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 1081141≤65536*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 3981312≤65536*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r555_s4 (0+1*u)=1081141+3981312*u by unfold MultiPhaseBooks.r555_s4; omega] using pp
  have q5 : Transfer (MultiPhaseBooks.r555_s5 (0+1*u)) := by
    have pp := paid B ⟨30752475,113246208⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 30752475≤65536*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 113246208≤65536*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r555_s5 (0+1*u)=30752475+113246208*u by unfold MultiPhaseBooks.r555_s5; omega] using pp
  have q6 : Transfer (MultiPhaseBooks.r555_s6 (0+1*u)) := by
    have pp := paid B ⟨10005,36864⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 10005≤65536*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 36864≤65536*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r555_s6 (0+1*u)=10005+36864*u by unfold MultiPhaseBooks.r555_s6; omega] using pp
  have node7 := bridge_multi_r555 (0+1*u) q1 q2 q3 q4 q5 q6
  simpa only [Nat.zero_add,Nat.one_mul] using node7

theorem restore_multi_r1239a (B u outer : Nat) (hb : 2048≤B)
    (slack : Slack B outer (MultiPhaseBooks.r1239a_a u)) (get : Get outer)  :
    Transfer (MultiPhaseBooks.r1239a_a u) := by
  let root : Prog := ⟨1239,6144⟩
  have hs : Slack B outer (root.at u) := by exact slack
  have q1 : Transfer (MultiPhaseBooks.r1239a_s1 (0+1*u)) := by
    have pp := paid B ⟨79345,393216⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 79345≤2048*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 393216≤2048*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r1239a_s1 (0+1*u)=79345+393216*u by unfold MultiPhaseBooks.r1239a_s1; omega] using pp
  have q2 : Transfer (MultiPhaseBooks.r1239a_s2 (0+1*u)) := by
    have pp := paid B ⟨1904289,9437184⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 1904289≤2048*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 9437184≤2048*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r1239a_s2 (0+1*u)=1904289+9437184*u by unfold MultiPhaseBooks.r1239a_s2; omega] using pp
  have q3 : Transfer (MultiPhaseBooks.r1239a_s3 (0+1*u)) := by
    have pp := paid B ⟨238035,1179648⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 238035≤2048*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 1179648≤2048*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r1239a_s3 (0+1*u)=238035+1179648*u by unfold MultiPhaseBooks.r1239a_s3; omega] using pp
  have node4 := bridge_multi_r1239a (0+1*u) q1 q2 q3
  simpa only [Nat.zero_add,Nat.one_mul] using node4

theorem restore_multi_r1239b (B u outer : Nat) (hb : 1024≤B)
    (slack : Slack B outer (MultiPhaseBooks.r1239b_a u)) (get : Get outer)  :
    Transfer (MultiPhaseBooks.r1239b_a u) := by
  let root : Prog := ⟨5335,6144⟩
  have hs : Slack B outer (root.at u) := by exact slack
  have q1 : Transfer (MultiPhaseBooks.r1239b_s1 (0+1*u)) := by
    have pp := paid B ⟨2732005,3145728⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 2732005≤1024*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 3145728≤1024*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r1239b_s1 (0+1*u)=2732005+3145728*u by unfold MultiPhaseBooks.r1239b_s1; omega] using pp
  have q2 : Transfer (MultiPhaseBooks.r1239b_s2 (0+1*u)) := by
    have pp := paid B ⟨432211,497664⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 432211≤1024*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 497664≤1024*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r1239b_s2 (0+1*u)=432211+497664*u by unfold MultiPhaseBooks.r1239b_s2; omega] using pp
  have q3 : Transfer (MultiPhaseBooks.r1239b_s3 (0+1*u)) := by
    have pp := paid B ⟨682981,786432⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 682981≤1024*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 786432≤1024*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r1239b_s3 (0+1*u)=682981+786432*u by unfold MultiPhaseBooks.r1239b_s3; omega] using pp
  have q4 : Transfer (MultiPhaseBooks.r1239b_s4 (0+1*u)) := by
    have pp := paid B ⟨1024467,1179648⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 1024467≤1024*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 1179648≤1024*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r1239b_s4 (0+1*u)=1024467+1179648*u by unfold MultiPhaseBooks.r1239b_s4; omega] using pp
  have node5 := bridge_multi_r1239b (0+1*u) q1 q2 q3 q4
  simpa only [Nat.zero_add,Nat.one_mul] using node5

theorem restore_multi_r405a (B u outer : Nat) (hb : 16777216≤B)
    (slack : Slack B outer (MultiPhaseBooks.r405a_a u)) (get : Get outer)  :
    Transfer (MultiPhaseBooks.r405a_a u) := by
  let root : Prog := ⟨405,6144⟩
  have hs : Slack B outer (root.at u) := by exact slack
  have q1 : Transfer (MultiPhaseBooks.r405a_s1 (0+1*u)) := by
    have pp := paid B ⟨811,12288⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 811≤16777216*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 12288≤16777216*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r405a_s1 (0+1*u)=811+12288*u by unfold MultiPhaseBooks.r405a_s1; omega] using pp
  have q2 : Transfer (MultiPhaseBooks.r405a_s2 (0+1*u)) := by
    have pp := paid B ⟨311737,4718592⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 311737≤16777216*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 4718592≤16777216*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r405a_s2 (0+1*u)=311737+4718592*u by unfold MultiPhaseBooks.r405a_s2; omega] using pp
  have q4 : Transfer (Phase829Books.r0_s1 (7+108*u)) := by
    have pp := paid B ⟨1052113,15925248⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 1052113≤16777216*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 15925248≤16777216*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase829Books.r0_s1 (7+108*u)=1052113+15925248*u by unfold Phase829Books.r0_s1; omega] using pp
  have q5 : Transfer (Phase829Books.r0_s2 (7+108*u)) := by
    have pp := paid B ⟨359121517,5435817984⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 359121517≤16777216*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 5435817984≤16777216*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase829Books.r0_s2 (7+108*u)=359121517+5435817984*u by unfold Phase829Books.r0_s2; omega] using pp
  have q6 : Transfer (Phase829Books.r0_s3 (7+108*u)) := by
    have pp := paid B ⟨2367253,35831808⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 2367253≤16777216*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 35831808≤16777216*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase829Books.r0_s3 (7+108*u)=2367253+35831808*u by unfold Phase829Books.r0_s3; omega] using pp
  have q7 : Transfer (Phase829Books.r0_s4 (7+108*u)) := by
    have pp := paid B ⟨134670309,2038431744⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 134670309≤16777216*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 2038431744≤16777216*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase829Books.r0_s4 (7+108*u)=134670309+2038431744*u by unfold Phase829Books.r0_s4; omega] using pp
  have q8 : Transfer (Phase829Books.r0_s5 (7+108*u)) := by
    have pp := paid B ⟨170442121,2579890176⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 170442121≤16777216*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 2579890176≤16777216*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase829Books.r0_s5 (7+108*u)=170442121+2579890176*u by unfold Phase829Books.r0_s5; omega] using pp
  have q9 : Transfer (Phase829Books.r0_s6 (7+108*u)) := by
    have pp := paid B ⟨4309450195,65229815808⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 4309450195≤16777216*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 65229815808≤16777216*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase829Books.r0_s6 (7+108*u)=4309450195+65229815808*u by unfold Phase829Books.r0_s6; omega] using pp
  have node10 := bridge_n829_r0 (7+108*u) q4 q5 q6 q7 q8 q9
  have q3 : Transfer (MultiPhaseBooks.r405a_s3 (0+1*u)) := by
    rw [show MultiPhaseBooks.r405a_s3 (0+1*u)=Phase829Books.r0_a (7+108*u) by unfold MultiPhaseBooks.r405a_s3 Phase829Books.r0_a; omega]
    exact node10
  have q11 : Transfer (MultiPhaseBooks.r405a_s4 (0+1*u)) := by
    have pp := paid B ⟨155863,2359296⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 155863≤16777216*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 2359296≤16777216*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r405a_s4 (0+1*u)=155863+2359296*u by unfold MultiPhaseBooks.r405a_s4; omega] using pp
  have node12 := bridge_multi_r405a (0+1*u) q1 q2 q3 q11
  simpa only [Nat.zero_add,Nat.one_mul] using node12

theorem restore_multi_r405b (B u outer : Nat) (hb : 16777216≤B)
    (slack : Slack B outer (MultiPhaseBooks.r405b_a u)) (get : Get outer)  :
    Transfer (MultiPhaseBooks.r405b_a u) := by
  let root : Prog := ⟨4501,6144⟩
  have hs : Slack B outer (root.at u) := by exact slack
  have q1 : Transfer (MultiPhaseBooks.r405b_s1 (0+1*u)) := by
    have pp := paid B ⟨576241,786432⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 576241≤16777216*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 786432≤16777216*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r405b_s1 (0+1*u)=576241+786432*u by unfold MultiPhaseBooks.r405b_s1; omega] using pp
  have q2 : Transfer (MultiPhaseBooks.r405b_s2 (0+1*u)) := by
    have pp := paid B ⟨2593087,3538944⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 2593087≤16777216*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 3538944≤16777216*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r405b_s2 (0+1*u)=2593087+3538944*u by unfold MultiPhaseBooks.r405b_s2; omega] using pp
  have q3 : Transfer (MultiPhaseBooks.r405b_s3 (0+1*u)) := by
    have pp := paid B ⟨1728723,2359296⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 1728723≤16777216*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 2359296≤16777216*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r405b_s3 (0+1*u)=1728723+2359296*u by unfold MultiPhaseBooks.r405b_s3; omega] using pp
  have q5 : Transfer (Phase829Books.r0_s1 (79+108*u)) := by
    have pp := paid B ⟨11668945,15925248⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 11668945≤16777216*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 15925248≤16777216*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase829Books.r0_s1 (79+108*u)=11668945+15925248*u by unfold Phase829Books.r0_s1; omega] using pp
  have q6 : Transfer (Phase829Books.r0_s2 (79+108*u)) := by
    have pp := paid B ⟨3983000173,5435817984⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 3983000173≤16777216*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 5435817984≤16777216*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase829Books.r0_s2 (79+108*u)=3983000173+5435817984*u by unfold Phase829Books.r0_s2; omega] using pp
  have q7 : Transfer (Phase829Books.r0_s3 (79+108*u)) := by
    have pp := paid B ⟨26255125,35831808⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 26255125≤16777216*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 35831808≤16777216*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase829Books.r0_s3 (79+108*u)=26255125+35831808*u by unfold Phase829Books.r0_s3; omega] using pp
  have q8 : Transfer (Phase829Books.r0_s4 (79+108*u)) := by
    have pp := paid B ⟨1493624805,2038431744⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 1493624805≤16777216*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 2038431744≤16777216*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase829Books.r0_s4 (79+108*u)=1493624805+2038431744*u by unfold Phase829Books.r0_s4; omega] using pp
  have q9 : Transfer (Phase829Books.r0_s5 (79+108*u)) := by
    have pp := paid B ⟨1890368905,2579890176⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 1890368905≤16777216*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 2579890176≤16777216*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase829Books.r0_s5 (79+108*u)=1890368905+2579890176*u by unfold Phase829Books.r0_s5; omega] using pp
  have q10 : Transfer (Phase829Books.r0_s6 (79+108*u)) := by
    have pp := paid B ⟨47795994067,65229815808⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 47795994067≤16777216*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 65229815808≤16777216*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase829Books.r0_s6 (79+108*u)=47795994067+65229815808*u by unfold Phase829Books.r0_s6; omega] using pp
  have node11 := bridge_n829_r0 (79+108*u) q5 q6 q7 q8 q9 q10
  have q4 : Transfer (MultiPhaseBooks.r405b_s4 (0+1*u)) := by
    rw [show MultiPhaseBooks.r405b_s4 (0+1*u)=Phase829Books.r0_a (79+108*u) by unfold MultiPhaseBooks.r405b_s4 Phase829Books.r0_a; omega]
    exact node11
  have q12 : Transfer (MultiPhaseBooks.r405b_s5 (0+1*u)) := by
    have pp := paid B ⟨864363,1179648⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 864363≤16777216*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 1179648≤16777216*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r405b_s5 (0+1*u)=864363+1179648*u by unfold MultiPhaseBooks.r405b_s5; omega] using pp
  have node13 := bridge_multi_r405b (0+1*u) q1 q2 q3 q4 q12
  simpa only [Nat.zero_add,Nat.one_mul] using node13

theorem restore_n1569_r0 (B u outer : Nat) (hb : 1073741824≤B)
    (slack : Slack B outer (Phase1569RouteBooks.r0_a u)) (get : Get outer)  :
    Transfer (Phase1569RouteBooks.r0_a u) := by
  let root : Prog := ⟨1569,6144⟩
  have hs : Slack B outer (root.at u) := by exact slack
  have q1 : Transfer (Phase1569RouteBooks.r0_s1 (0+1*u)) := by
    have pp := paid B ⟨100465,393216⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 100465≤1073741824*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 393216≤1073741824*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase1569RouteBooks.r0_s1 (0+1*u)=100465+393216*u by unfold Phase1569RouteBooks.r0_s1; omega] using pp
  have q3 : Transfer (MultiPhaseBooks.r2041_s1 (7063+27648*u)) := by
    have pp := paid B ⟨347209585,1358954496⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 347209585≤1073741824*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 1358954496≤1073741824*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r2041_s1 (7063+27648*u)=347209585+1358954496*u by unfold MultiPhaseBooks.r2041_s1; omega] using pp
  have q4 : Transfer (MultiPhaseBooks.r2041_s2 (7063+27648*u)) := by
    have pp := paid B ⟨1422170463205,5566277615616⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 1422170463205≤1073741824*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 5566277615616≤1073741824*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r2041_s2 (7063+27648*u)=1422170463205+5566277615616*u by unfold MultiPhaseBooks.r2041_s2; omega] using pp
  have q5 : Transfer (MultiPhaseBooks.r2041_s3 (7063+27648*u)) := by
    have pp := paid B ⟨10546491165,41278242816⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 10546491165≤1073741824*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 41278242816≤1073741824*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r2041_s3 (7063+27648*u)=10546491165+41278242816*u by unfold MultiPhaseBooks.r2041_s3; omega] using pp
  have q6 : Transfer (MultiPhaseBooks.r2041_s4 (7063+27648*u)) := by
    have pp := paid B ⟨8333030055,32614907904⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 8333030055≤1073741824*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 32614907904≤1073741824*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r2041_s4 (7063+27648*u)=8333030055+32614907904*u by unfold MultiPhaseBooks.r2041_s4; omega] using pp
  have q7 : Transfer (MultiPhaseBooks.r2041_s5 (7063+27648*u)) := by
    have pp := paid B ⟨347209579,1358954496⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 347209579≤1073741824*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 1358954496≤1073741824*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r2041_s5 (7063+27648*u)=347209579+1358954496*u by unfold MultiPhaseBooks.r2041_s5; omega] using pp
  have node8 := bridge_multi_r2041 (7063+27648*u) q3 q4 q5 q6 q7
  have q2 : Transfer (Phase1569RouteBooks.r0_s2 (0+1*u)) := by
    rw [show Phase1569RouteBooks.r0_s2 (0+1*u)=MultiPhaseBooks.r2041_a (7063+27648*u) by unfold Phase1569RouteBooks.r0_s2 MultiPhaseBooks.r2041_a; omega]
    exact node8
  have q9 : Transfer (Phase1569RouteBooks.r0_s3 (0+1*u)) := by
    have pp := paid B ⟨2411169,9437184⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 2411169≤1073741824*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 9437184≤1073741824*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase1569RouteBooks.r0_s3 (0+1*u)=2411169+9437184*u by unfold Phase1569RouteBooks.r0_s3; omega] using pp
  have q10 : Transfer (Phase1569RouteBooks.r0_s4 (0+1*u)) := by
    have pp := paid B ⟨602791,2359296⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 602791≤1073741824*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 2359296≤1073741824*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase1569RouteBooks.r0_s4 (0+1*u)=602791+2359296*u by unfold Phase1569RouteBooks.r0_s4; omega] using pp
  have node11 := bridge_n1569_r0 (0+1*u) q1 q2 q9 q10
  simpa only [Nat.zero_add,Nat.one_mul] using node11

theorem restore_n1569_r2 (B u outer : Nat) (hb : 134217728≤B)
    (slack : Slack B outer (Phase1569RouteBooks.r2_a u)) (get : Get outer) (pending1 : Transfer (26111059+28311552*u)) :
    Transfer (Phase1569RouteBooks.r2_a u) := by
  let root : Prog := ⟨5665,6144⟩
  have hs : Slack B outer (root.at u) := by exact slack
  have q2 : Transfer (MultiPhaseBooks.r555_s1 (44+48*u)) := by
    have pp := paid B ⟨1088017,1179648⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 1088017≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 1179648≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r555_s1 (44+48*u)=1088017+1179648*u by unfold MultiPhaseBooks.r555_s1; omega] using pp
  have q3 : Transfer (MultiPhaseBooks.r555_s2 (44+48*u)) := by
    have pp := paid B ⟨8704141,9437184⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 8704141≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 9437184≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r555_s2 (44+48*u)=8704141+9437184*u by unfold MultiPhaseBooks.r555_s2; omega] using pp
  have q4 : Transfer (MultiPhaseBooks.r555_s3 (44+48*u)) := by
    have pp := paid B ⟨39168637,42467328⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 39168637≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 42467328≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r555_s3 (44+48*u)=39168637+42467328*u by unfold MultiPhaseBooks.r555_s3; omega] using pp
  have q5 : Transfer (MultiPhaseBooks.r555_s4 (44+48*u)) := by
    have pp := paid B ⟨176258869,191102976⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 176258869≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 191102976≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r555_s4 (44+48*u)=176258869+191102976*u by unfold MultiPhaseBooks.r555_s4; omega] using pp
  have q6 : Transfer (MultiPhaseBooks.r555_s5 (44+48*u)) := by
    have pp := paid B ⟨5013585627,5435817984⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 5013585627≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 5435817984≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r555_s5 (44+48*u)=5013585627+5435817984*u by unfold MultiPhaseBooks.r555_s5; omega] using pp
  have q7 : Transfer (MultiPhaseBooks.r555_s6 (44+48*u)) := by
    have pp := paid B ⟨1632021,1769472⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 1632021≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 1769472≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r555_s6 (44+48*u)=1632021+1769472*u by unfold MultiPhaseBooks.r555_s6; omega] using pp
  have node8 := bridge_multi_r555 (44+48*u) q2 q3 q4 q5 q6 q7
  have q1 : Transfer (Phase1569RouteBooks.r2_s1 (0+1*u)) := by
    rw [show Phase1569RouteBooks.r2_s1 (0+1*u)=MultiPhaseBooks.r555_a (44+48*u) by unfold Phase1569RouteBooks.r2_s1 MultiPhaseBooks.r555_a; omega]
    exact node8
  have q9 : Transfer (Phase1569RouteBooks.r2_s2 (0+1*u)) := by
    have pp := paid B ⟨306003,331776⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 306003≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 331776≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase1569RouteBooks.r2_s2 (0+1*u)=306003+331776*u by unfold Phase1569RouteBooks.r2_s2; omega] using pp
  have q10 : Transfer (Phase1569RouteBooks.r2_s3 (0+1*u)) := by
    have pp := paid B ⟨1450681,1572864⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 1450681≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 1572864≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase1569RouteBooks.r2_s3 (0+1*u)=1450681+1572864*u by unfold Phase1569RouteBooks.r2_s3; omega] using pp
  have q11 : Transfer (Phase1569RouteBooks.r2_s4 (0+1*u)) := by
    have pp := paid B ⟨5802457,6291456⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 5802457≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 6291456≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase1569RouteBooks.r2_s4 (0+1*u)=5802457+6291456*u by unfold Phase1569RouteBooks.r2_s4; omega] using pp
  have q12 : Transfer (Phase1569RouteBooks.r2_s5 (0+1*u)) := by
    simpa only [show Phase1569RouteBooks.r2_s5 (0+1*u)=26111059+28311552*u by unfold Phase1569RouteBooks.r2_s5; omega] using pending1
  have q14 : Transfer (MultiPhaseBooks.r1239a_s1 (33+36*u)) := by
    have pp := paid B ⟨13055473,14155776⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 13055473≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 14155776≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r1239a_s1 (33+36*u)=13055473+14155776*u by unfold MultiPhaseBooks.r1239a_s1; omega] using pp
  have q15 : Transfer (MultiPhaseBooks.r1239a_s2 (33+36*u)) := by
    have pp := paid B ⟨313331361,339738624⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 313331361≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 339738624≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r1239a_s2 (33+36*u)=313331361+339738624*u by unfold MultiPhaseBooks.r1239a_s2; omega] using pp
  have q16 : Transfer (MultiPhaseBooks.r1239a_s3 (33+36*u)) := by
    have pp := paid B ⟨39166419,42467328⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 39166419≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 42467328≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r1239a_s3 (33+36*u)=39166419+42467328*u by unfold MultiPhaseBooks.r1239a_s3; omega] using pp
  have node17 := bridge_multi_r1239a (33+36*u) q14 q15 q16
  have q13 : Transfer (Phase1569RouteBooks.r2_s6 (0+1*u)) := by
    rw [show Phase1569RouteBooks.r2_s6 (0+1*u)=MultiPhaseBooks.r1239a_a (33+36*u) by unfold Phase1569RouteBooks.r2_s6 MultiPhaseBooks.r1239a_a; omega]
    exact node17
  have q18 : Transfer (Phase1569RouteBooks.r2_s7 (0+1*u)) := by
    have pp := paid B ⟨1223947,1327104⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 1223947≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 1327104≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase1569RouteBooks.r2_s7 (0+1*u)=1223947+1327104*u by unfold Phase1569RouteBooks.r2_s7; omega] using pp
  have q19 : Transfer (Phase1569RouteBooks.r2_s8 (0+1*u)) := by
    have pp := paid B ⟨271987,294912⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 271987≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 294912≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase1569RouteBooks.r2_s8 (0+1*u)=271987+294912*u by unfold Phase1569RouteBooks.r2_s8; omega] using pp
  have q20 : Transfer (Phase1569RouteBooks.r2_s9 (0+1*u)) := by
    have pp := paid B ⟨22663,24576⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 22663≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 24576≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase1569RouteBooks.r2_s9 (0+1*u)=22663+24576*u by unfold Phase1569RouteBooks.r2_s9; omega] using pp
  have q21 : Transfer (Phase1569RouteBooks.r2_s10 (0+1*u)) := by
    have pp := paid B ⟨181309,196608⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 181309≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 196608≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase1569RouteBooks.r2_s10 (0+1*u)=181309+196608*u by unfold Phase1569RouteBooks.r2_s10; omega] using pp
  have q23 : Transfer (MultiPhaseBooks.r405a_s1 (11+12*u)) := by
    have pp := paid B ⟨135979,147456⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 135979≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 147456≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r405a_s1 (11+12*u)=135979+147456*u by unfold MultiPhaseBooks.r405a_s1; omega] using pp
  have q24 : Transfer (MultiPhaseBooks.r405a_s2 (11+12*u)) := by
    have pp := paid B ⟨52216249,56623104⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 52216249≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 56623104≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r405a_s2 (11+12*u)=52216249+56623104*u by unfold MultiPhaseBooks.r405a_s2; omega] using pp
  have q26 : Transfer (Phase829Books.r0_s1 (1195+1296*u)) := by
    have pp := paid B ⟨176229841,191102976⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 176229841≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 191102976≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase829Books.r0_s1 (1195+1296*u)=176229841+191102976*u by unfold Phase829Books.r0_s1; omega] using pp
  have q27 : Transfer (Phase829Books.r0_s2 (1195+1296*u)) := by
    have pp := paid B ⟨60153119341,65229815808⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 60153119341≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 65229815808≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase829Books.r0_s2 (1195+1296*u)=60153119341+65229815808*u by unfold Phase829Books.r0_s2; omega] using pp
  have q28 : Transfer (Phase829Books.r0_s3 (1195+1296*u)) := by
    have pp := paid B ⟨396517141,429981696⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 396517141≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 429981696≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase829Books.r0_s3 (1195+1296*u)=396517141+429981696*u by unfold Phase829Books.r0_s3; omega] using pp
  have q29 : Transfer (Phase829Books.r0_s4 (1195+1296*u)) := by
    have pp := paid B ⟨22557419493,24461180928⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 22557419493≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 24461180928≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase829Books.r0_s4 (1195+1296*u)=22557419493+24461180928*u by unfold Phase829Books.r0_s4; omega] using pp
  have q30 : Transfer (Phase829Books.r0_s5 (1195+1296*u)) := by
    have pp := paid B ⟨28549234057,30958682112⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 28549234057≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 30958682112≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase829Books.r0_s5 (1195+1296*u)=28549234057+30958682112*u by unfold Phase829Books.r0_s5; omega] using pp
  have q31 : Transfer (Phase829Books.r0_s6 (1195+1296*u)) := by
    have pp := paid B ⟨721837424083,782757789696⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 721837424083≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 782757789696≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase829Books.r0_s6 (1195+1296*u)=721837424083+782757789696*u by unfold Phase829Books.r0_s6; omega] using pp
  have node32 := bridge_n829_r0 (1195+1296*u) q26 q27 q28 q29 q30 q31
  have q25 : Transfer (MultiPhaseBooks.r405a_s3 (11+12*u)) := by
    rw [show MultiPhaseBooks.r405a_s3 (11+12*u)=Phase829Books.r0_a (1195+1296*u) by unfold MultiPhaseBooks.r405a_s3 Phase829Books.r0_a; omega]
    exact node32
  have q33 : Transfer (MultiPhaseBooks.r405a_s4 (11+12*u)) := by
    have pp := paid B ⟨26108119,28311552⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 26108119≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 28311552≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show MultiPhaseBooks.r405a_s4 (11+12*u)=26108119+28311552*u by unfold MultiPhaseBooks.r405a_s4; omega] using pp
  have node34 := bridge_multi_r405a (11+12*u) q23 q24 q25 q33
  have q22 : Transfer (Phase1569RouteBooks.r2_s11 (0+1*u)) := by
    rw [show Phase1569RouteBooks.r2_s11 (0+1*u)=MultiPhaseBooks.r405a_a (11+12*u) by unfold Phase1569RouteBooks.r2_s11 MultiPhaseBooks.r405a_a; omega]
    exact node34
  have q35 : Transfer (Phase1569RouteBooks.r2_s12 (0+1*u)) := by
    have pp := paid B ⟨362611,393216⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 362611≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 393216≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase1569RouteBooks.r2_s12 (0+1*u)=362611+393216*u by unfold Phase1569RouteBooks.r2_s12; omega] using pp
  have q36 : Transfer (Phase1569RouteBooks.r2_s13 (0+1*u)) := by
    have pp := paid B ⟨2900881,3145728⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 2900881≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 3145728≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase1569RouteBooks.r2_s13 (0+1*u)=2900881+3145728*u by unfold Phase1569RouteBooks.r2_s13; omega] using pp
  have q37 : Transfer (Phase1569RouteBooks.r2_s14 (0+1*u)) := by
    have pp := paid B ⟨34810579,37748736⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 34810579≤134217728*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 37748736≤134217728*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase1569RouteBooks.r2_s14 (0+1*u)=34810579+37748736*u by unfold Phase1569RouteBooks.r2_s14; omega] using pp
  have node38 := bridge_n1569_r2 (0+1*u) q1 q9 q10 q11 q12 q13 q18 q19 q20 q21 q22 q35 q36 q37
  simpa only [Nat.zero_add,Nat.one_mul] using node38

theorem restore_n51_r0 (B u outer : Nat) (hb : 512≤B)
    (slack : Slack B outer (Phase51RouteBooks.r0_a u)) (get : Get outer) (pending1 : Transfer (415+49152*u)) :
    Transfer (Phase51RouteBooks.r0_a u) := by
  let root : Prog := ⟨51,6144⟩
  have hs : Slack B outer (root.at u) := by exact slack
  have q1 : Transfer (Phase51RouteBooks.r0_s1 (0+1*u)) := by
    have pp := paid B ⟨22501,2654208⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 22501≤512*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 2654208≤512*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase51RouteBooks.r0_s1 (0+1*u)=22501+2654208*u by unfold Phase51RouteBooks.r0_s1; omega] using pp
  have q2 : Transfer (Phase51RouteBooks.r0_s2 (0+1*u)) := by
    have pp := paid B ⟨2811,331776⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 2811≤512*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 331776≤512*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase51RouteBooks.r0_s2 (0+1*u)=2811+331776*u by unfold Phase51RouteBooks.r0_s2; omega] using pp
  have q3 : Transfer (Phase51RouteBooks.r0_s3 (0+1*u)) := by
    have pp := paid B ⟨3745,442368⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 3745≤512*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 442368≤512*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase51RouteBooks.r0_s3 (0+1*u)=3745+442368*u by unfold Phase51RouteBooks.r0_s3; omega] using pp
  have q4 : Transfer (Phase51RouteBooks.r0_s4 (0+1*u)) := by
    simpa only [show Phase51RouteBooks.r0_s4 (0+1*u)=415+49152*u by unfold Phase51RouteBooks.r0_s4; omega] using pending1
  have node5 := bridge_n51_r0 (0+1*u) q1 q2 q3 q4
  simpa only [Nat.zero_add,Nat.one_mul] using node5

theorem restore_n51_r2 (B u outer : Nat) (hb : 16384≤B)
    (slack : Slack B outer (Phase51RouteBooks.r2_a u)) (get : Get outer) (pending1 : Transfer (50969683+75497472*u)) :
    Transfer (Phase51RouteBooks.r2_a u) := by
  let root : Prog := ⟨4147,6144⟩
  have hs : Slack B outer (root.at u) := by exact slack
  have q1 : Transfer (Phase51RouteBooks.r2_s1 (0+1*u)) := by
    have pp := paid B ⟨4247473,6291456⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 4247473≤16384*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 6291456≤16384*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase51RouteBooks.r2_s1 (0+1*u)=4247473+6291456*u by unfold Phase51RouteBooks.r2_s1; omega] using pp
  have q2 : Transfer (Phase51RouteBooks.r2_s2 (0+1*u)) := by
    simpa only [show Phase51RouteBooks.r2_s2 (0+1*u)=50969683+75497472*u by unfold Phase51RouteBooks.r2_s2; omega] using pending1
  have q3 : Transfer (Phase51RouteBooks.r2_s3 (0+1*u)) := by
    have pp := paid B ⟨12742411,18874368⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 12742411≤16384*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 18874368≤16384*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase51RouteBooks.r2_s3 (0+1*u)=12742411+18874368*u by unfold Phase51RouteBooks.r2_s3; omega] using pp
  have q4 : Transfer (Phase51RouteBooks.r2_s4 (0+1*u)) := by
    have pp := paid B ⟨2687833,3981312⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 2687833≤16384*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 3981312≤16384*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase51RouteBooks.r2_s4 (0+1*u)=2687833+3981312*u by unfold Phase51RouteBooks.r2_s4; omega] using pp
  have q5 : Transfer (Phase51RouteBooks.r2_s5 (0+1*u)) := by
    have pp := paid B ⟨298647,442368⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 298647≤16384*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 442368≤16384*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase51RouteBooks.r2_s5 (0+1*u)=298647+442368*u by unfold Phase51RouteBooks.r2_s5; omega] using pp
  have q6 : Transfer (Phase51RouteBooks.r2_s6 (0+1*u)) := by
    have pp := paid B ⟨1592787,2359296⟩ root u outer (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by omega) (Nat.le_trans (by decide +kernel : 1592787≤16384*root.a) (Nat.mul_le_mul_right root.a hb))
      (Nat.le_trans (by decide +kernel : 2359296≤16384*root.d) (Nat.mul_le_mul_right root.d hb)) hs get
    simpa only [Prog.at,show Phase51RouteBooks.r2_s6 (0+1*u)=1592787+2359296*u by unfold Phase51RouteBooks.r2_s6; omega] using pp
  have node7 := bridge_n51_r2 (0+1*u) q1 q2 q3 q4 q5 q6
  simpa only [Nat.zero_add,Nat.one_mul] using node7

#print axioms restore_multi_r2041
#print axioms restore_multi_r555
#print axioms restore_multi_r1239a
#print axioms restore_multi_r1239b
#print axioms restore_multi_r405a
#print axioms restore_multi_r405b
#print axioms restore_n1569_r0
#print axioms restore_n1569_r2
#print axioms restore_n51_r0
#print axioms restore_n51_r2
end TailFlattenBudget
