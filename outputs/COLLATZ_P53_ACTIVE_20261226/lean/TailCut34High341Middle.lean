import TailCut34LowRank
namespace TailCut34High341Middle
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



private theorem rankOneLe (B : Nat) (p root : Prog) (t : Nat)
    (wt : AutoRank.high weights522 p.a p.d=1)
    (pos : 1≤B) (ba : p.a≤B*root.a) (bd : p.d≤B*root.d) :
    newRank (p.at t)≤B*newRank (root.at t) := by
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
  unfold newRank AutoRank.rank
  exact Nat.le_trans hi (Nat.le_trans small (Nat.mul_le_mul_left B lo))

private theorem scale (B C D outer j root : Nat)
    (slack : Slack B outer root) (rank : newRank j≤D*newRank root)
    (fit : C*D≤B) : Slack C outer j := by
  unfold Slack at slack ⊢
  apply Nat.lt_of_le_of_lt _ slack
  calc
    _ ≤ (4096*C)*(D*newRank root) := Nat.mul_le_mul_left _ rank
    _ = (4096*(C*D))*newRank root := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ fit)

theorem row3mod4 (s outer : Nat)
    (slack : Slack 524288 outer (A1563Cut34.a (833+1024*s))) (get : Get outer) 
    (ih : ∀ j, newRank j<newRank (A1563Cut34.a (833+1024*s)) → Transfer j) :
    Transfer (A1563Cut34.a (833+1024*s)) := by
  let root : Prog := ⟨14321824609819,17592186044416⟩
  have hre : A1563Cut34.a (833+1024*s)=root.at s := by
    change A1563Cut34.a (833+1024*s)=14321824609819+17592186044416*s
    unfold A1563Cut34.a
    omega
  have hs : Slack 524288 outer (root.at s) := hre ▸ slack
  let p := 946198774+1162261467*s
  apply A1563Cut34.transport
  · rw [show A1563Cut34.u (833+1024*s)=6485+8192*p by unfold A1563Cut34.u p; omega]
    intro hx
    have x0 := (P53Three.meeting (P53Phase341.row3mod4P00 p) (P53Phase341.row3mod4P01 p)).mp hx
    have hp0 : Transfer (8209+10368*p) := by
      rw [show 8209+10368*p=9810188897041+12050326889856*s by unfold p; omega]
      apply ih
      rw [hre]
      have hi := AutoRank.upper weights522 9810188897041 12050326889856 s
      rw [show AutoRank.high weights522 9810188897041 12050326889856=1 by decide +kernel] at hi
      have hi' := Nat.mul_le_mul_right (2*(9810188897041+12050326889856*s)+1) hi
      rw [Nat.one_mul] at hi'
      have lo := Nat.mul_le_mul_right (2*root.at s+1)
        (show 1≤AutoRank.wt weights522 (root.at s) from AutoRank.baseBound _ _)
      rw [Nat.one_mul] at lo
      have sb : 2*(9810188897041+12050326889856*s)+1<2*root.at s+1 := by
        change 2*(9810188897041+12050326889856*s)+1<2*(14321824609819+17592186044416*s)+1
        omega
      unfold newRank AutoRank.rank
      exact Nat.lt_of_le_of_lt hi' (Nat.lt_of_lt_of_le sb lo)
    have y0 := hp0 x0
    have x1 := (P53Three.meeting (P53Phase341.row3mod4P02 p) (P53Phase341.row3mod4P03 p)).mp y0
    have hp1 : Transfer (131355+165888*p) := by
      rw [show 131355+165888*p=156963022352667+192805230237696*s by unfold p; omega]
      exact paid 524288 ⟨156963022352667,192805230237696⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y1 := hp1 x1
    have x2 := (P53Three.meeting (P53Phase341.row3mod4P04 p) (P53Phase341.row3mod4P05 p)).mp y1
    have hp2 : Transfer (1401127+1769472*p) := by
      rw [show 1401127+1769472*p=1674272238428455+2056589122535424*s by unfold p; omega]
      exact paid 524288 ⟨1674272238428455,2056589122535424⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y2 := hp2 x2
    have x3 := (P53Three.meeting (P53Phase341.row3mod4P06 p) (P53Phase341.row3mod4P07 p)).mp y2
    have hp3 : Transfer (58377+73728*p) := by
      rw [show 58377+73728*p=69761343267849+85691213438976*s by unfold p; omega]
      exact paid 524288 ⟨69761343267849,85691213438976⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y3 := hp3 x3
    have x4 := (P53Three.meeting (P53Phase341.row3mod4P08 p) (P53Phase341.row3mod4P09 p)).mp y3
    have hp4 : Transfer (311347+393216*p) := by
      rw [show 311347+393216*p=372060497428531+457019805007872*s by unfold p; omega]
      let q := 60556721586+74384733888*s
      have rank := rankOneLe 32 ⟨372060497428531,457019805007872⟩ root s (by decide +kernel) (by decide) (by decide) (by decide)
      have sl := scale 524288 16384 32 outer (372060497428531+457019805007872*s) (root.at s) hs rank (by decide)
      have he : 372060497428531+457019805007872*s=Phase51RouteBooks.r2_a q := by unfold Phase51RouteBooks.r2_a q; omega
      rw [he] at sl ⊢
      exact TailExactPoint.restore51r2 16384 q outer (by decide) sl get
    have y4 := hp4 x4
    exact (P53Three.meeting (P53Phase341.row3mod4P10 p) (P53Phase341.row3mod4P11 p)).mp y4
  · rw [show A1563Cut34.v (833+1024*s)=137644762595323+169075682574336*s by unfold A1563Cut34.v; omega]
    exact paid 524288 ⟨137644762595323,169075682574336⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
#print axioms row3mod4
theorem row25mod96 (s outer : Nat)
    (slack : Slack 4194304 outer (A1563Cut34.a (7489+8192*s))) (get : Get outer) :
    Transfer (A1563Cut34.a (7489+8192*s)) := by
  let root : Prog := ⟨128671033898523,140737488355328⟩
  have hre : A1563Cut34.a (7489+8192*s)=root.at s := by
    change A1563Cut34.a (7489+8192*s)=128671033898523+140737488355328*s
    unfold A1563Cut34.a
    omega
  have hs : Slack 4194304 outer (root.at s) := hre ▸ slack
  let p := 354204096+387420489*s
  apply A1563Cut34.transport
  · rw [show A1563Cut34.u (7489+8192*s)=51541+196608*p by unfold A1563Cut34.u p; omega]
    intro hx
    have x0 := (P53Three.meeting (P53Phase341.row25mod96P00 p) (P53Phase341.row25mod96P01 p)).mp hx
    have hp0 : Transfer (57985+221184*p) := by
      rw [show 57985+221184*p=78344278827649+85691213438976*s by unfold p; omega]
      exact paid 4194304 ⟨78344278827649,85691213438976⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y0 := hp0 x0
    have x1 := (P53Three.meeting (P53Phase341.row25mod96P02 p) (P53Phase341.row25mod96P03 p)).mp y0
    have hp1 : Transfer (824665+3145728*p) := by
      rw [show 824665+3145728*p=1114229743326553+1218719480020992*s by unfold p; omega]
      exact paid 4194304 ⟨1114229743326553,1218719480020992⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y1 := hp1 x1
    have x2 := (P53Three.meeting (P53Phase341.row25mod96P04 p) (P53Phase341.row25mod96P05 p)).mp y1
    have hp2 : Transfer (7421991+28311552*p) := by
      rw [show 7421991+28311552*p=10028067689938983+10968475320188928*s by unfold p; omega]
      let z := 4896517426728+5355700839936*s
      rw [show 10028067689938983+10968475320188928*s=39+2048*z by unfold z; omega]
      intro h39
      have a0 := (P53Three.meeting (P53Local353.path0 z) (P53Local353.path1 z)).mp h39
      have h0 : Transfer (2881+147456*z) := by
        rw [show 2881+147456*z=722020873675606849+789730223053602816*s by unfold z; omega]
        exact paid 4194304 ⟨722020873675606849,789730223053602816⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have c0 := h0 a0
      have a1 := (P53Three.meeting (P53Local353.path2 z) (P53Local353.path3 z)).mp c0
      have h1 : Transfer (23053+1179648*z) := by
        rw [show 23053+1179648*z=5776166989404854797+6317841784428822528*s by unfold z; omega]
        exact paid 4194304 ⟨5776166989404854797,6317841784428822528⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have c1 := h1 a1
      have a2 := (P53Three.meeting (P53Local353.path4 z) (P53Local353.path5 z)).mp c1
      have h2 : Transfer (2877+147456*z) := by
        rw [show 2877+147456*z=722020873675606845+789730223053602816*s by unfold z; omega]
        let q := 117516418241472+128536820158464*s
        have rank := rankOneLe 8192 ⟨722020873675606845,789730223053602816⟩ root s (by decide +kernel) (by decide) (by decide) (by decide)
        have sl := scale 4194304 512 8192 outer (722020873675606845+789730223053602816*s) (root.at s) hs rank (by decide)
        have he : 722020873675606845+789730223053602816*s=Phase829Books.r1_a q := by unfold Phase829Books.r1_a q; omega
        rw [he] at sl ⊢
        exact TailOld829Budget.r1 512 q outer (by decide) sl get
      have c2 := h2 a2
      have a3 := (P53Three.meeting (P53Local353.path6 z) (P53Local353.path7 z)).mp c2
      have h3 : Transfer (61369+3145728*z) := by
        rw [show 61369+3145728*z=15403111971746279353+16847578091810193408*s by unfold z; omega]
        exact paid 4194304 ⟨15403111971746279353,16847578091810193408⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have c3 := h3 a3
      exact (P53Three.meeting (P53Local353.path8 z) (P53Local353.path9 z)).mp c3
    have y2 := hp2 x2
    have x3 := (P53Three.meeting (P53Phase341.row25mod96P06 p) (P53Phase341.row25mod96P07 p)).mp y2
    have hp3 : Transfer (4831+18432*p) := by
      rw [show 4831+18432*p=6528689902303+7140934453248*s by unfold p; omega]
      exact paid 4194304 ⟨6528689902303,7140934453248⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y3 := hp3 x3
    have x4 := (P53Three.meeting (P53Phase341.row25mod96P08 p) (P53Phase341.row25mod96P09 p)).mp y3
    have hp4 : Transfer (38653+147456*p) := by
      rw [show 38653+147456*p=52229519218429+57127475625984*s by unfold p; omega]
      exact paid 4194304 ⟨52229519218429,57127475625984⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y4 := hp4 x4
    have x5 := (P53Three.meeting (P53Phase341.row25mod96P10 p) (P53Phase341.row25mod96P11 p)).mp y4
    have hp5 : Transfer (12883+49152*p) := by
      rw [show 12883+49152*p=17409839739475+19042491875328*s by unfold p; omega]
      exact paid 4194304 ⟨17409839739475,19042491875328⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y5 := hp5 x5
    exact (P53Three.meeting (P53Phase341.row25mod96P12 p) (P53Phase341.row25mod96P13 p)).mp y5
  · rw [show A1563Cut34.v (7489+8192*s)=1236636699328507+1352605460594688*s by unfold A1563Cut34.v; omega]
    exact paid 4194304 ⟨1236636699328507,1352605460594688⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
#print axioms row25mod96
end TailCut34High341Middle
