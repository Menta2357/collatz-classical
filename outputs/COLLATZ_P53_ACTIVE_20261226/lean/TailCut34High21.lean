import TailCut34LowRank
import TailExact167
namespace TailCut34High21
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
open TailBudget (Slack)
open JointGate92V7Last22Guard (AvoidGate)
open GapSeven205Compose (masks)
open PortNightSeparation (oldRows)
set_option maxHeartbeats 20000000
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

open Base0Variable620 (Path)
open CollatzResidualBase0W768Complete (liftAffine)
private theorem path0_0 (t : Nat) : Path (X (11239179347+17179869184*t)) 22 (1424064806+2176782336*t) 11 361703 "OOEOOEOOOOEOOEEOEEEEEE" := by
  have book : Path 33717538043 22 1424064806 11 361703 "OOEOOEOOOOEOOEEOEEEEEE" := by unfold Path; decide +kernel
  rw [show X (11239179347+17179869184*t)=33717538043+51539607552*t by unfold X; omega]
  exact liftAffine (z:=12288) book (by decide) (by decide) t

private theorem path0_1 (t : Nat) : Path (X (1778073289+2717908992*t)) 13 (1424064806+2176782336*t) 7 37249 "OEEOOEEEEOOOO" := by
  have book : Path 5334219869 13 1424064806 7 37249 "OEEOOEEEEOOOO" := by unfold Path; decide +kernel
  rw [show X (1778073289+2717908992*t)=5334219869+8153726976*t by unfold X; omega]
  exact liftAffine (z:=995328) book (by decide) (by decide) t

private theorem path1_0 (t : Nat) : Path (Y (1778073289+2717908992*t)) 25 (760358819+1162261467*t) 12 14061865 "OOOEOEOOOEEEEEOOOEEEEOOEE" := by
  have book : Path 48007978823 25 760358819 12 14061865 "OOOEOEOOOEEEEEOOOEEEEOOEE" := by unfold Path; decide +kernel
  rw [show Y (1778073289+2717908992*t)=48007978823+73383542784*t by unfold Y; omega]
  exact liftAffine (z:=2187) book (by decide) (by decide) t

private theorem path1_1 (t : Nat) : Path (X (562593499+859963392*t)) 17 (760358819+1162261467*t) 10 438517 "OOEEOOEEOOEOEOOEO" := by
  have book : Path 1687780499 17 760358819 10 438517 "OOEEOOEEOOEOEOOEO" := by unfold Path; decide +kernel
  rw [show X (562593499+859963392*t)=1687780499+2579890176*t by unfold X; omega]
  exact liftAffine (z:=19683) book (by decide) (by decide) t

private theorem path2_0 (t : Nat) : Path (Y (562593499+859963392*t)) 17 (9387146+14348907*t) 4 16579 "OEEOEOEEEEEEEEOEE" := by
  have book : Path 15190024493 17 9387146 4 16579 "OEEOEOEEEEEEEEOEE" := by unfold Path; decide +kernel
  rw [show Y (562593499+859963392*t)=15190024493+23219011584*t by unfold Y; omega]
  exact liftAffine (z:=177147) book (by decide) (by decide) t

private theorem path2_1 (t : Nat) : Path (X (3086931+4718592*t)) 19 (9387146+14348907*t) 12 1846453 "OOEOOEOOOEEOEOOEOEO" := by
  have book : Path 9260795 19 9387146 12 1846453 "OOEOOEOOOEEOEOOEOEO" := by unfold Path; decide +kernel
  rw [show X (3086931+4718592*t)=9260795+14155776*t by unfold X; omega]
  exact liftAffine (z:=27) book (by decide) (by decide) t

private theorem path3_0 (t : Nat) : Path (Y (3086931+4718592*t)) 10 (2197631+3359232*t) 3 905 "OEEEEEEOEO" := by
  have book : Path 83347157 10 2197631 3 905 "OEEEEEEOEO" := by unfold Path; decide +kernel
  rw [show Y (3086931+4718592*t)=83347157+127401984*t by unfold Y; omega]
  exact liftAffine (z:=124416) book (by decide) (by decide) t

private theorem path3_1 (t : Nat) : Path (X (83347185+127401984*t)) 10 (2197631+3359232*t) 2 131 "OEEEEEEOEE" := by
  have book : Path 250041557 10 2197631 2 131 "OEEEEEEOEE" := by unfold Path; decide +kernel
  rw [show X (83347185+127401984*t)=250041557+382205952*t by unfold X; omega]
  exact liftAffine (z:=373248) book (by decide) (by decide) t

private theorem path4_0 (t : Nat) : Path (Y (83347185+127401984*t)) 0 (2250374015+3439853568*t) 0 0 "" := by
  have book : Path 2250374015 0 2250374015 0 0 "" := by unfold Path; decide +kernel
  rw [show Y (83347185+127401984*t)=2250374015+3439853568*t by unfold Y; omega]
  exact liftAffine (z:=3439853568) book (by decide) (by decide) t

private theorem path4_1 (t : Nat) : Path (Y (11239179347+17179869184*t)) 15 (2250374015+3439853568*t) 5 22993 "OEEEEEEOEEOOOEE" := by
  have book : Path 303457842389 15 2250374015 5 22993 "OEEEEEEOEEOOOEE" := by unfold Path; decide +kernel
  rw [show Y (11239179347+17179869184*t)=303457842389+463856467968*t by unfold Y; omega]
  exact liftAffine (z:=14155776) book (by decide) (by decide) t


private theorem leaf1107 (s outer : Nat)
    (slack : Slack 16384 outer (A1563Cut34.a (73+256*s))) (get : Get outer)
    (ih : ∀ j, newRank j<newRank (A1563Cut34.a (73+256*s)) → Transfer j) :
    Transfer (10399042901715+36150980669568*s) := by
  let root : Prog := ⟨1265124029979,4398046511104⟩
  let b : Prog := ⟨10399042901715,36150980669568⟩
  have hre : A1563Cut34.a (73+256*s)=root.at s := by
    change A1563Cut34.a (73+256*s)=1265124029979+4398046511104*s
    unfold A1563Cut34.a
    omega
  have hs : Slack 16384 outer (root.at s) := hre ▸ slack
  have rank : newRank (b.at s)≤9*newRank (root.at s) := by
    have hi := AutoRank.upper weights522 10399042901715 36150980669568 s
    rw [show AutoRank.high weights522 10399042901715 36150980669568=1 by decide +kernel] at hi
    have hi' := Nat.mul_le_mul_right (2*(10399042901715+36150980669568*s)+1) hi
    rw [Nat.one_mul] at hi'
    have low := Nat.mul_le_mul_right (2*root.at s+1)
      (show 1≤AutoRank.wt weights522 (root.at s) from AutoRank.baseBound _ _)
    rw [Nat.one_mul] at low
    have sb : 2*(10399042901715+36150980669568*s)+1≤9*(2*root.at s+1) := by
      change 2*(10399042901715+36150980669568*s)+1≤9*(2*(1265124029979+4398046511104*s)+1)
      omega
    unfold newRank AutoRank.rank
    exact Nat.le_trans hi' (Nat.le_trans sb (Nat.mul_le_mul_left 9 low))
  have bd : NewDown outer (b.at s) := by
    apply TailBudget.payDetour 16384 outer (root.at s) (b.at s) hs
    exact Nat.le_trans rank (by omega)
  change Transfer (b.at s)
  by_cases old : ∃ q, b.at s=Ports45.target .p2 q
  · obtain ⟨q,eq⟩ := old
    rw [eq]
    apply Ports45.bridge2 q
    apply ih
    rw [hre]
    have hb : 12*Ports45.F1021 q+375=b.at s := by
      rw [eq]
      change 12*Ports45.F1021 q+375=16213665190227+178120883699712*q
      unfold Ports45.F1021; omega
    have hi := AutoRank.upper weights522 1351138765821 14843406974976 q
    rw [show AutoRank.high weights522 1351138765821 14843406974976=1 by decide +kernel] at hi
    have hi' := Nat.mul_le_mul_right (2*Ports45.F1021 q+1) hi
    rw [Nat.one_mul] at hi'
    have lo := Nat.mul_le_mul_right (2*root.at s+1)
      (show 1≤AutoRank.wt weights522 (root.at s) from AutoRank.baseBound _ _)
    rw [Nat.one_mul] at lo
    have sb : 2*Ports45.F1021 q+1<2*root.at s+1 := by
      change 12*Ports45.F1021 q+375=10399042901715+36150980669568*s at hb
      change 2*Ports45.F1021 q+1<2*(1265124029979+4398046511104*s)+1
      omega
    unfold newRank AutoRank.rank
    exact Nat.lt_of_le_of_lt hi' (Nat.lt_of_lt_of_le sb lo)
  · by_cases hit : ∃ q, b.at s=11239179347+17179869184*q
    · obtain ⟨q,eq⟩ := hit
      have sl := scale 16384 1024 9 outer (b.at s) (root.at s) hs rank (by decide)
      let r : Prog := ⟨11239179347,17179869184⟩
      have he : b.at s=r.at q := eq
      rw [he] at sl ⊢
      change Transfer (11239179347+17179869184*q)
      have h1 : Transfer (1778073289+2717908992*q) := by
        exact paid 1024 ⟨1778073289,2717908992⟩ r q outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) sl get
      have h2 : Transfer (562593499+859963392*q) := by
        exact paid 1024 ⟨562593499,859963392⟩ r q outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) sl get
      have h3 : Transfer (3086931+4718592*q) := by
        exact paid 1024 ⟨3086931,4718592⟩ r q outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) sl get
      have h4 : Transfer (83347185+127401984*q) := by
        exact paid 1024 ⟨83347185,127401984⟩ r q outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) sl get
      intro hx
      have t0 := (P53Three.meeting (path0_0 q) (path0_1 q)).mp hx
      have t1 := (P53Three.meeting (path1_0 q) (path1_1 q)).mp (h1 t0)
      have t2 := (P53Three.meeting (path2_0 q) (path2_1 q)).mp (h2 t1)
      have t3 := (P53Three.meeting (path3_0 q) (path3_1 q)).mp (h3 t2)
      exact (P53Three.meeting (path4_0 q) (path4_1 q)).mp (h4 t3)
    · by_cases adapt : Phase1107AdaptiveNet.Cut (b.at s)
      · obtain ⟨r,hr,q,eq,_⟩ := adapt
        rw [eq]
        exact Phase1107AdaptiveDirect.direct r q hr
      · have fresh : TailExactPoint.PointFresh (b.at s) := by
          refine ⟨?_,?_,?_,?_⟩
          · intro hn
            obtain ⟨z,hz,q,eq⟩ := PortNightSeparation.old_in _ hn
            have all : PortNightSeparation.oldRows.all (fun z=>decide
              (b.a%Nat.gcd b.d z.2 ≠ z.1%Nat.gcd b.d z.2 ∨ z=(16213665190227,178120883699712)))=true := by decide +kernel
            rcases of_decide_eq_true (List.all_eq_true.mp all z hz) with dis|hit
            · have bad := TailPointFilter.pointAvoid b s z.2 z.1 dis
              apply bad
              rw [eq,Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod]
            · apply old
              refine ⟨q,?_⟩
              rw [hit] at eq
              exact eq
          · rintro ⟨q,eq,_⟩
            exact hit ⟨q,eq⟩
          · exact adapt
          · rintro ⟨q,_,_,eq⟩
            have bad := TailPointFilter.pointAvoid b s 219122084616339456 88448257512461395 (by decide)
            apply bad
            unfold NineCRT.origin NineCRT.idx at eq
            rw [show b.at s=88448257512461395+219122084616339456*q by omega,
                Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod]
        exact TailExactPoint.payExact (p:=b) (w:=s) (by decide +kernel) (by decide +kernel) fresh bd
          ⟨Q19Exact.notPhase s (by decide),Q19Exact.notPhase s (by decide)⟩ (by decide +kernel) get
private theorem leaf167 (s outer : Nat)
    (hs : Slack 16384 outer (A1563Cut34.a (73+256*s))) (get : Get outer) : Transfer (187182772230823+650717652052224*s) := by
  let root : Prog := ⟨1265124029979,4398046511104⟩
  let b : Prog := ⟨187182772230823,650717652052224⟩
  have he : A1563Cut34.a (73+256*s)=root.at s := by
    change A1563Cut34.a (73+256*s)=1265124029979+4398046511104*s
    unfold A1563Cut34.a; omega
  rw [he] at hs
  have rank := rankOneLe 16384 b root s (by decide +kernel) (by decide) (by decide) (by decide)
  have fresh : TailExact167.PointFresh (b.at s) := by
    apply TailExact167.fresh b s (by decide +kernel) ?_ (by decide) (by decide +kernel) (by decide)
    rintro ⟨q,eq⟩
    have bad := TailPointFilter.pointAvoid b s 5066549580791808 461188698735007 (by decide)
    apply bad
    rw [show b.at s=461188698735007+5066549580791808*q by simpa [HostMulti.J415] using eq,
      Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod]
  exact TailExact167.payExact (p:=b) (w:=s) (by decide +kernel) (by decide +kernel) fresh
    (TailBudget.payDetour 16384 outer (root.at s) (b.at s) hs rank)
    ⟨TailPointFilter.pointAvoid b s 1594323 199290 (by decide),Q19Exact.notPhase s (by decide)⟩ (by decide +kernel) get
theorem branch (s outer : Nat) (slack : Slack 16384 outer (A1563Cut34.a (73+256*s))) (get : Get outer)
    (ih : ∀ j, newRank j<newRank (A1563Cut34.a (73+256*s)) → Transfer j) : Transfer (A1563Cut34.a (73+256*s)) := by
  let root : Prog := ⟨1265124029979,4398046511104⟩
  have hre : A1563Cut34.a (73+256*s)=root.at s := by
    change A1563Cut34.a (73+256*s)=1265124029979+4398046511104*s
    unfold A1563Cut34.a; omega
  have hs : Slack 16384 outer (root.at s) := hre ▸ slack
  let p := 334331369+1162261467*s
  apply A1563Cut34.transport
  · rw [show A1563Cut34.u (73+256*s)=21+2048*p by unfold A1563Cut34.u p; omega]
    intro hx
    have x0 := (P53Three.meeting (Phase21.p00 p) (Phase21.p01 p)).mp hx
    have hp0 : Transfer (2161+196608*p) := by
      rw [show 2161+196608*p=65732221798513+228509902503936*s by unfold p; omega]
      exact paid 16384 ⟨65732221798513,228509902503936⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y0 := hp0 x0
    have x1 := (P53Three.meeting (Phase21.p02 p) (P53Local376.path21_3 p)).mp y0
    have hp1 : Transfer (9727+884736*p) := by
      rw [show 9727+884736*p=295794998093311+1028294561267712*s by unfold p; omega]
      exact paid 16384 ⟨295794998093311,1028294561267712⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y1 := hp1 x1
    have x2 := (P53Three.meeting (P53Local376.path21_4 p) (P53Local376.path21_5 p)).mp y1
    have hp2 : Transfer (175099+15925248*p) := by
      rw [show 175099+15925248*p=5324309965679611+18509302102818816*s by unfold p; omega]
      exact paid 16384 ⟨5324309965679611,18509302102818816⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y2 := hp2 x2
    have x3 := (P53Three.meeting (P53Local376.path21_6 p) (P53Local376.path21_7 p)).mp y2
    have hp3 : Transfer (276691+25165824*p) := by
      rw [show 276691+25165824*p=8413724390209747+29249267520503808*s by unfold p; omega]
      exact paid 16384 ⟨8413724390209747,29249267520503808⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y3 := hp3 x3
    have x4 := (P53Three.meeting (P53Local376.path21_8 p) (Phase21.p05 p)).mp y3
    have hp4 : Transfer (32829+2985984*p) := by
      rw [show 32829+2985984*p=998308118564925+3470494144278528*s by unfold p; omega]
      exact paid 16384 ⟨998308118564925,3470494144278528⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y4 := hp4 x4
    have x5 := (P53Three.meeting (Phase21.p06 p) (Phase21.p07 p)).mp y4
    have hp5 : Transfer (12967+1179648*p) := by
      rw [show 12967+1179648*p=394393330791079+1371059415023616*s by unfold p; omega]
      exact paid 16384 ⟨394393330791079,1371059415023616⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y5 := hp5 x5
    have x6 := (P53Three.meeting (Phase21.p08 p) (Phase21.p09 p)).mp y5
    have hp6 : Transfer (1617+147456*p) := by
      rw [show 1617+147456*p=49299166348881+171382426877952*s by unfold p; omega]
      exact paid 16384 ⟨49299166348881,171382426877952⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y6 := hp6 x6
    have x7 := (P53Three.meeting (Phase21.p10 p) (Phase21.p11 p)).mp y6
    have hp7 : Transfer (14559+1327104*p) := by
      rw [show 14559+1327104*p=443692497139935+1542441841901568*s by unfold p; omega]
      exact paid 16384 ⟨443692497139935,1542441841901568⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y7 := hp7 x7
    have x8 := (P53Three.meeting (Phase21.p12 p) (Phase21.p13 p)).mp y7
    have hp8 : Transfer (807+73728*p) := by
      rw [show 807+73728*p=24649583174439+85691213438976*s by unfold p; omega]
      exact paid 16384 ⟨24649583174439,85691213438976⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y8 := hp8 x8
    have x9 := (P53Three.meeting (Phase21.p14 p) (Phase21.p15 p)).mp y8
    have hp9 : Transfer (9693+884736*p) := by
      rw [show 9693+884736*p=295794998093277+1028294561267712*s by unfold p; omega]
      exact paid 16384 ⟨295794998093277,1028294561267712⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y9 := hp9 x9
    have x10 := (P53Three.meeting (Phase21.p16 p) (Phase21.p17 p)).mp y9
    have hp10 : Transfer (1813+165888*p) := by
      rw [show 1813+165888*p=55461562142485+192805230237696*s by unfold p; omega]
      exact paid 16384 ⟨55461562142485,192805230237696⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y10 := hp10 x10
    have x11 := (P53Three.meeting (Phase21.p18 p) (Phase21.p19 p)).mp y10
    have hp11 : Transfer (339+31104*p) := by
      rw [show 339+31104*p=10399042901715+36150980669568*s by unfold p; omega]
      exact leaf1107 s outer slack get ih
    have y11 := hp11 x11
    have x12 := (P53Three.meeting (Phase21.p20 p) (Phase21.p21 p)).mp y11
    have hp12 : Transfer (265+24576*p) := by
      rw [show 265+24576*p=8216527724809+28563737812992*s by unfold p; omega]
      exact paid 16384 ⟨8216527724809,28563737812992⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y12 := hp12 x12
    have x13 := (P53Three.meeting (Phase21.p22 p) (Phase21.p23 p)).mp y12
    have hp13 : Transfer (16149+1492992*p) := by
      rw [show 16149+1492992*p=499154059282197+1735247072139264*s by unfold p; omega]
      exact paid 16384 ⟨499154059282197,1735247072139264⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y13 := hp13 x13
    have x14 := (P53Three.meeting (Phase21.p24 p) (P53Local376.path21_29 p)).mp y13
    have hp14 : Transfer (6055+559872*p) := by
      rw [show 6055+559872*p=187182772230823+650717652052224*s by unfold p; omega]
      exact leaf167 s outer slack get
    have y14 := hp14 x14
    have x15 := (P53Three.meeting (P53Local376.path21_30 p) (P53Local376.path21_31 p)).mp y14
    have hp15 : Transfer (48445+4478976*p) := by
      rw [show 48445+4478976*p=1497462177846589+5205741216417792*s by unfold p; omega]
      exact paid 16384 ⟨1497462177846589,5205741216417792⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y15 := hp15 x15
    have x16 := (P53Three.meeting (P53Local376.path21_32 p) (P53Local376.path21_33 p)).mp y15
    have hp16 : Transfer (17011+1572864*p) := by
      rw [show 17011+1572864*p=525857774387827+1828079220031488*s by unfold p; omega]
      exact paid 16384 ⟨525857774387827,1828079220031488⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y16 := hp16 x16
    exact (P53Three.meeting (Phase21.p28 p) (Phase21.p29 p)).mp y16
  · rw [show A1563Cut34.v (73+256*s)=12158904434683+42268920643584*s by unfold A1563Cut34.v; omega]
    exact paid 16384 ⟨12158904434683,42268920643584⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
#print axioms branch
end TailCut34High21
