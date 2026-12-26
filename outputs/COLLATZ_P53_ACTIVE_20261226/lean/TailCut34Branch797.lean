import TailEarlyScope
namespace TailCut34Branch797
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



theorem branch (s outer : Nat)
    (slack : Slack 16384 outer (A1563Cut34.a (188+256*s))) (get : Get outer) :
    Transfer (A1563Cut34.a (188+256*s)) := by
  let root : Prog := ⟨3240808986139,4398046511104⟩
  have hre : A1563Cut34.a (188+256*s)=root.at s := by
    change A1563Cut34.a (188+256*s)=3240808986139+4398046511104*s
    unfold A1563Cut34.a
    omega
  have hs : Slack 16384 outer (root.at s) := hre ▸ slack
  let z := 8120329598+11019960576*s
  have hj : Transfer (A1563Cut34.j797 s) := by
    rw [show A1563Cut34.j797 s=547+576*z by unfold A1563Cut34.j797 z; omega]
    intro hx
    have x0 := (P53Three.meeting (P53M32.row547P00 z) (P53M32.row547P01 z)).mp hx
    have hp0 : Transfer (93499+98304*z) := by
      rw [show 93499+98304*z=798260880895291+1083306204463104*s by unfold z; omega]
      exact paid 16384 ⟨798260880895291,1083306204463104⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y0 := hp0 x0
    have x1 := (P53Three.meeting (P53M32.row547P02 z) (P53M32.row547P03 z)).mp y0
    have hp1 : Transfer (4487995+4718592*z) := by
      rw [show 4487995+4718592*z=38316522282974011+51998697814228992*s by unfold z; omega]
      exact paid 16384 ⟨38316522282974011,51998697814228992⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y1 := hp1 x1
    have x2 := (P53Three.meeting (P53M32.row547P04 z) (P53M32.row547P05 z)).mp y1
    have hp2 : Transfer (631123+663552*z) := by
      rw [show 631123+663552*z=5388260946043219+7312316880125952*s by unfold z; omega]
      exact paid 16384 ⟨5388260946043219,7312316880125952⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y2 := hp2 x2
    have x3 := (P53Three.meeting (P53M32.row547P06 z) (P53M32.row547P07 z)).mp y2
    have hp3 : Transfer (70123+73728*z) := by
      rw [show 70123+73728*z=598695660671467+812479653347328*s by unfold z; omega]
      exact paid 16384 ⟨598695660671467,812479653347328⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y3 := hp3 x3
    have x4 := (P53Three.meeting (P53M32.row547P08 z) (P53M32.row547P09 z)).mp y3
    have hp4 : Transfer (420741+442368*z) := by
      rw [show 420741+442368*z=3592173964028805+4874877920083968*s by unfold z; omega]
      exact paid 16384 ⟨3592173964028805,4874877920083968⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y4 := hp4 x4
    have x5 := (P53Three.meeting (P53M32.row547P10 z) (P53M32.row547P11 z)).mp y4
    have hp5 : Transfer (2243955+2359296*z) := by
      rw [show 2243955+2359296*z=19158261141486963+25999348907114496*s by unfold z; omega]
      exact paid 16384 ⟨19158261141486963,25999348907114496⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y5 := hp5 x5
    have x6 := (P53Three.meeting (P53M32.row547P12 z) (P53M32.row547P13 z)).mp y5
    have hp6 : Transfer (140241+147456*z) := by
      rw [show 140241+147456*z=1197391321342929+1624959306694656*s by unfold z; omega]
      exact paid 16384 ⟨1197391321342929,1624959306694656⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y6 := hp6 x6
    have x7 := (P53Three.meeting (P53M32.row547P14 z) (P53M32.row547P15 z)).mp y6
    have hp7 : Transfer (3786525+3981312*z) := by
      rw [show 3786525+3981312*z=32329565676259101+43873901280755712*s by unfold z; omega]
      exact paid 16384 ⟨32329565676259101,43873901280755712⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y7 := hp7 x7
    have x8 := (P53Three.meeting (P53M32.row547P16 z) (P53M32.row547P17 z)).mp y7
    have hp8 : Transfer (1682899+1769472*z) := by
      rw [show 1682899+1769472*z=14368695856115155+19499511680335872*s by unfold z; omega]
      exact paid 16384 ⟨14368695856115155,19499511680335872⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y8 := hp8 x8
    exact (P53Three.meeting (P53M32.row547P18 z) (P53M32.row547P19 z)).mp y8
  have hi : Transfer (A1563Cut34.i797 s) := by
    exact paid 16384 ⟨12472826263989,16926659444736⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
  apply A1563Cut34.transport
  · rw [show A1563Cut34.u (188+256*s)=A1563Cut34.w s by unfold A1563Cut34.u A1563Cut34.w; omega]
    obtain ⟨l,m,r⟩ := A1563Cut34.books797 s
    intro hx
    have h := (converges_shift _ 6).mpr hx
    rw [l] at h
    have y := hi ((converges_shift _ 12).mp h)
    have x := (converges_shift _ 10).mpr y
    rw [m] at x
    have last := (converges_shift _ 12).mpr (hj ((converges_shift _ 7).mp x))
    rw [r] at last
    exact (converges_shift _ 9).mp last
  · rw [show A1563Cut34.v (188+256*s)=31146896130043+42268920643584*s by unfold A1563Cut34.v; omega]
    exact paid 16384 ⟨31146896130043,42268920643584⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
#print axioms branch
end TailCut34Branch797
