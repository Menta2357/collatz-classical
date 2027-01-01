import TailCut34LowRank
namespace TailCut34High1557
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



private theorem leaf (s outer : Nat)
    (slack : Slack 131072 outer (A1563Cut34.a (137+256*s))) (get : Get outer)
    (ih : ∀ j, newRank j<newRank (A1563Cut34.a (137+256*s)) → Transfer j) :
    Transfer (6478929356371+12050326889856*s) := by
  let root : Prog := ⟨2364635657755,4398046511104⟩
  let b : Prog := ⟨6478929356371,12050326889856⟩
  have hre : A1563Cut34.a (137+256*s)=root.at s := by
    change A1563Cut34.a (137+256*s)=2364635657755+4398046511104*s
    unfold A1563Cut34.a
    omega
  have hs : Slack 131072 outer (root.at s) := hre ▸ slack
  have rank : newRank (b.at s)≤3*newRank (root.at s) := by
    have hi := AutoRank.upper weights522 6478929356371 12050326889856 s
    rw [show AutoRank.high weights522 6478929356371 12050326889856=1 by decide +kernel] at hi
    have hi' := Nat.mul_le_mul_right (2*(6478929356371+12050326889856*s)+1) hi
    rw [Nat.one_mul] at hi'
    have low := Nat.mul_le_mul_right (2*root.at s+1)
      (show 1≤AutoRank.wt weights522 (root.at s) from AutoRank.baseBound _ _)
    rw [Nat.one_mul] at low
    have sb : 2*(6478929356371+12050326889856*s)+1≤3*(2*root.at s+1) := by
      change 2*(6478929356371+12050326889856*s)+1≤3*(2*(2364635657755+4398046511104*s)+1)
      omega
    unfold newRank AutoRank.rank
    exact Nat.le_trans hi' (Nat.le_trans sb (Nat.mul_le_mul_left 3 low))
  have bd : NewDown outer (b.at s) := by
    apply TailBudget.payDetour 131072 outer (root.at s) (b.at s) hs
    exact Nat.le_trans rank (by omega)
  change Transfer (b.at s)
  by_cases hit : ∃ q, b.at s=11239179347+17179869184*q
  · obtain ⟨q,eq⟩ := hit
    rw [eq]
    apply Phase1107DoubleWide.transfer
    intro j _ _ _ _ _ down
    apply ih
    rw [hre]
    rw [eq] at rank
    unfold NewDown at down
    have h := Nat.mul_le_mul_left 729 rank
    omega
  · have fresh : TailExactPoint.PointFresh (b.at s) := by
      refine ⟨?_,?_,?_,?_⟩
      · intro hn
        obtain ⟨z,hz,q,eq⟩ := PortNightSeparation.old_in _ hn
        have all : PortNightSeparation.oldRows.all (fun z=>decide
          (b.a%Nat.gcd b.d z.2 ≠ z.1%Nat.gcd b.d z.2))=true := by decide +kernel
        have bad := TailPointFilter.pointAvoid b s z.2 z.1 (of_decide_eq_true (List.all_eq_true.mp all z hz))
        apply bad
        rw [eq,Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod]
      · rintro ⟨q,eq,_⟩
        exact hit ⟨q,eq⟩
      · rintro ⟨r,hr,q,eq,_⟩
        have all : Phase1107AdaptiveDirect.rows.all (fun r=>decide
          (b.a%Nat.gcd b.d r.d ≠ r.a%Nat.gcd b.d r.d))=true := by decide +kernel
        have bad := TailPointFilter.pointAvoid b s r.d r.a (of_decide_eq_true (List.all_eq_true.mp all r hr))
        apply bad
        rw [eq]
        unfold Phase1107AdaptiveNet.val
        rw [Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod]
      · rintro ⟨q,_,_,eq⟩
        have bad := TailPointFilter.pointAvoid b s 219122084616339456 88448257512461395 (by decide)
        apply bad
        unfold NineCRT.origin NineCRT.idx at eq
        rw [show b.at s=88448257512461395+219122084616339456*q by omega,
            Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod]
    exact TailExactPoint.payExact (p:=b) (w:=s) (by decide +kernel) (by decide +kernel) fresh bd
      ⟨Q19Exact.notPhase s (by decide),Q19Exact.notPhase s (by decide)⟩ (by decide +kernel) get

theorem branch (s outer : Nat)
    (slack : Slack 131072 outer (A1563Cut34.a (137+256*s))) (get : Get outer)
    (ih : ∀ j, newRank j<newRank (A1563Cut34.a (137+256*s)) → Transfer j) :
    Transfer (A1563Cut34.a (137+256*s)) := by
  let root : Prog := ⟨2364635657755,4398046511104⟩
  have hre : A1563Cut34.a (137+256*s)=root.at s := by
    change A1563Cut34.a (137+256*s)=2364635657755+4398046511104*s
    unfold A1563Cut34.a
    omega
  have hs : Slack 131072 outer (root.at s) := hre ▸ slack
  let p := 624896735+1162261467*s
  apply A1563Cut34.transport
  · rw [show A1563Cut34.u (137+256*s)=1557+2048*p by unfold A1563Cut34.u p; omega]
    intro hx
    have x0 := (P53Three.meeting (P53Local376.path1557_0 p) (P53Local376.path1557_1 p)).mp hx
    have hp0 : Transfer (74827+98304*p) := by
      rw [show 74827+98304*p=61429848712267+114254951251968*s by unfold p; omega]
      exact paid 131072 ⟨61429848712267,114254951251968⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y0 := hp0 x0
    have x1 := (P53Three.meeting (P53Local376.path1557_2 p) (P53Local376.path1557_3 p)).mp y0
    have hp1 : Transfer (126271+165888*p) := by
      rw [show 126271+165888*p=103662869701951+192805230237696*s by unfold p; omega]
      exact paid 131072 ⟨103662869701951,192805230237696⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y1 := hp1 x1
    have x2 := (P53Three.meeting (P53Local376.path1557_4 p) (P53Local376.path1557_5 p)).mp y1
    have hp2 : Transfer (153246763+201326592*p) := by
      rw [show 153246763+201326592*p=125808330162723883+233994140164030464*s by unfold p; omega]
      exact paid 131072 ⟨125808330162723883,233994140164030464⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y2 := hp2 x2
    have x3 := (P53Three.meeting (P53Local376.path1557_6 p) (P53Local376.path1557_7 p)).mp y2
    have hp3 : Transfer (2394475+3145728*p) := by
      rw [show 2394475+3145728*p=1965755158792555+3656158440062976*s by unfold p; omega]
      exact paid 131072 ⟨1965755158792555,3656158440062976⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y3 := hp3 x3
    have x4 := (P53Three.meeting (P53Local376.path1557_8 p) (P53Local376.path1557_9 p)).mp y3
    have hp4 : Transfer (7891+10368*p) := by
      rw [show 7891+10368*p=6478929356371+12050326889856*s by unfold p; omega]
      exact leaf s outer slack get ih
    have y4 := hp4 x4
    have x5 := (P53Three.meeting (P53Local376.path1557_10 p) (P53Local376.path1557_11 p)).mp y4
    have hp5 : Transfer (9349+12288*p) := by
      rw [show 9349+12288*p=7678731089029+14281868906496*s by unfold p; omega]
      exact paid 131072 ⟨7678731089029,14281868906496⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y5 := hp5 x5
    have x6 := (P53Three.meeting (P53Local376.path1557_12 p) (P53Local376.path1557_13 p)).mp y5
    have hp6 : Transfer (74797+98304*p) := by
      rw [show 74797+98304*p=61429848712237+114254951251968*s by unfold p; omega]
      exact paid 131072 ⟨61429848712237,114254951251968⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y6 := hp6 x6
    have x7 := (P53Three.meeting (P53Local376.path1557_14 p) (P53Local376.path1557_15 p)).mp y6
    have hp7 : Transfer (27263833+35831808*p) := by
      rw [show 27263833+35831808*p=22391179855610713+41645929731342336*s by unfold p; omega]
      exact paid 131072 ⟨22391179855610713,41645929731342336⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y7 := hp7 x7
    have x8 := (P53Three.meeting (P53Local376.path1557_16 p) (P53Local376.path1557_17 p)).mp y7
    have hp8 : Transfer (2692723+3538944*p) := by
      rw [show 2692723+3538944*p=2211474553640563+4113178245070848*s by unfold p; omega]
      exact paid 131072 ⟨2211474553640563,4113178245070848⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y8 := hp8 x8
    have x9 := (P53Three.meeting (P53Local376.path1557_18 p) (P53Local376.path1557_19 p)).mp y8
    have hp9 : Transfer (448779+589824*p) := by
      rw [show 448779+589824*p=368579092273419+685529707511808*s by unfold p; omega]
      exact paid 131072 ⟨368579092273419,685529707511808⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y9 := hp9 x9
    have x10 := (P53Three.meeting (P53Local376.path1557_20 p) (P53Local376.path1557_21 p)).mp y9
    have hp10 : Transfer (897559+1179648*p) := by
      rw [show 897559+1179648*p=737158184546839+1371059415023616*s by unfold p; omega]
      exact paid 131072 ⟨737158184546839,1371059415023616⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y10 := hp10 x10
    have x11 := (P53Three.meeting (P53Local376.path1557_22 p) (P53Local376.path1557_23 p)).mp y10
    have hp11 : Transfer (224385+294912*p) := by
      rw [show 224385+294912*p=184289546136705+342764853755904*s by unfold p; omega]
      exact paid 131072 ⟨184289546136705,342764853755904⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y11 := hp11 x11
    have x12 := (P53Three.meeting (P53Local376.path1557_24 p) (P53Local376.path1557_25 p)).mp y11
    have hp12 : Transfer (2692615+3538944*p) := by
      rw [show 2692615+3538944*p=2211474553640455+4113178245070848*s by unfold p; omega]
      exact paid 131072 ⟨2211474553640455,4113178245070848⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y12 := hp12 x12
    have x13 := (P53Three.meeting (P53Local376.path1557_26 p) (P53Local376.path1557_27 p)).mp y12
    have hp13 : Transfer (5385217+7077888*p) := by
      rw [show 5385217+7077888*p=4422949107280897+8226356490141696*s by unfold p; omega]
      exact paid 131072 ⟨4422949107280897,8226356490141696⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y13 := hp13 x13
    have x14 := (P53Three.meeting (P53Local376.path1557_28 p) (P53Local376.path1557_29 p)).mp y13
    have hp14 : Transfer (72700437+95551488*p) := by
      rw [show 72700437+95551488*p=59709812948292117+111055812616912896*s by unfold p; omega]
      exact paid 131072 ⟨59709812948292117,111055812616912896⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y14 := hp14 x14
    have x15 := (P53Three.meeting (P53Local376.path1557_30 p) (P53Local376.path1557_31 p)).mp y14
    have hp15 : Transfer (229769275+301989888*p) := by
      rw [show 229769275+301989888*p=188712495243984955+350991210246045696*s by unfold p; omega]
      exact paid 131072 ⟨188712495243984955,350991210246045696⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y15 := hp15 x15
    have x16 := (P53Three.meeting (P53Local376.path1557_32 p) (P53Local376.path1557_33 p)).mp y15
    have hp16 : Transfer (378645+497664*p) := by
      rw [show 378645+497664*p=310988609105685+578415690713088*s by unfold p; omega]
      exact paid 131072 ⟨310988609105685,578415690713088⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y16 := hp16 x16
    have x17 := (P53Three.meeting (P53Local376.path1557_34 p) (P53Local376.path1557_35 p)).mp y16
    have hp17 : Transfer (72699915+95551488*p) := by
      rw [show 72699915+95551488*p=59709812948291595+111055812616912896*s by unfold p; omega]
      exact paid 131072 ⟨59709812948291595,111055812616912896⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y17 := hp17 x17
    have x18 := (P53Three.meeting (P53Local376.path1557_36 p) (P53Local376.path1557_37 p)).mp y17
    have hp18 : Transfer (64622137+84934656*p) := by
      rw [show 64622137+84934656*p=53075389287370297+98716277881700352*s by unfold p; omega]
      exact paid 131072 ⟨53075389287370297,98716277881700352⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y18 := hp18 x18
    have x19 := (P53Three.meeting (P53Local376.path1557_38 p) (P53Local376.path1557_39 p)).mp y18
    have hp19 : Transfer (149587+196608*p) := by
      rw [show 149587+196608*p=122859697424467+228509902503936*s by unfold p; omega]
      exact paid 131072 ⟨122859697424467,228509902503936⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y19 := hp19 x19
    exact (P53Three.meeting (P53Local376.path1557_40 p) (P53Local376.path1557_41 p)).mp y19
  · rw [show A1563Cut34.v (137+256*s)=22726134595579+42268920643584*s by unfold A1563Cut34.v; omega]
    exact paid 131072 ⟨22726134595579,42268920643584⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
#print axioms branch
end TailCut34High1557
