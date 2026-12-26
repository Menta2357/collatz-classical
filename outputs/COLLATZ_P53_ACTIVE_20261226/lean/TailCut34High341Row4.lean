import TailCut34LowRank
import TailExact149
namespace TailCut34High341Row4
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
    (slack : Slack 4194304 outer (A1563Cut34.a (577+1024*s))) (get : Get outer) :
    Transfer (81571286094931+144603922678272*s) := by
  let root : Prog := ⟨9923778098715,17592186044416⟩
  let b : Prog := ⟨81571286094931,144603922678272⟩
  have hre : A1563Cut34.a (577+1024*s)=root.at s := by
    change A1563Cut34.a (577+1024*s)=9923778098715+17592186044416*s
    unfold A1563Cut34.a
    omega
  have hs : Slack 4194304 outer (root.at s) := hre ▸ slack
  have rank : newRank (b.at s)≤9*newRank (root.at s) := by
    have hi := AutoRank.upper weights522 81571286094931 144603922678272 s
    rw [show AutoRank.high weights522 81571286094931 144603922678272=1 by decide +kernel] at hi
    have hi' := Nat.mul_le_mul_right (2*(81571286094931+144603922678272*s)+1) hi
    rw [Nat.one_mul] at hi'
    have low := Nat.mul_le_mul_right (2*root.at s+1)
      (show 1≤AutoRank.wt weights522 (root.at s) from AutoRank.baseBound _ _)
    rw [Nat.one_mul] at low
    have sb : 2*(81571286094931+144603922678272*s)+1≤9*(2*root.at s+1) := by
      change 2*(81571286094931+144603922678272*s)+1≤9*(2*(9923778098715+17592186044416*s)+1)
      omega
    unfold newRank AutoRank.rank
    exact Nat.le_trans hi' (Nat.le_trans sb (Nat.mul_le_mul_left 9 low))
  have bd : NewDown outer (b.at s) := by
    apply TailBudget.payDetour 4194304 outer (root.at s) (b.at s) hs
    exact Nat.le_trans rank (by omega)
  change Transfer (b.at s)
  by_cases hit : ∃ q, b.at s=11239179347+17179869184*q
  · obtain ⟨q,eq⟩ := hit
    have sl := scale 4194304 262144 9 outer (b.at s) (root.at s) hs rank (by decide)
    let r : Prog := ⟨11239179347,17179869184⟩
    have he : b.at s=r.at q := eq
    rw [he] at sl ⊢
    change Transfer (11239179347+17179869184*q)
    have h1 : Transfer (1778073289+2717908992*q) := by
      exact paid 262144 ⟨1778073289,2717908992⟩ r q outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) sl get
    have h2 : Transfer (562593499+859963392*q) := by
      exact paid 262144 ⟨562593499,859963392⟩ r q outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) sl get
    have h3 : Transfer (3086931+4718592*q) := by
      exact paid 262144 ⟨3086931,4718592⟩ r q outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) sl get
    have h4 : Transfer (83347185+127401984*q) := by
      exact paid 262144 ⟨83347185,127401984⟩ r q outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) sl get
    intro hx
    have t0 := (P53Three.meeting (path0_0 q) (path0_1 q)).mp hx
    have t1 := (P53Three.meeting (path1_0 q) (path1_1 q)).mp (h1 t0)
    have t2 := (P53Three.meeting (path2_0 q) (path2_1 q)).mp (h2 t1)
    have t3 := (P53Three.meeting (path3_0 q) (path3_1 q)).mp (h3 t2)
    exact (P53Three.meeting (path4_0 q) (path4_1 q)).mp (h4 t3)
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
private theorem leaf149 (s outer : Nat)
    (hs : Slack 4194304 outer (A1563Cut34.a (577+1024*s))) (get : Get outer) :
    Transfer (2062444369412245+3656158440062976*s) := by
  let root : Prog := ⟨9923778098715,17592186044416⟩
  let b : Prog := ⟨2062444369412245,3656158440062976⟩
  have he : A1563Cut34.a (577+1024*s)=root.at s := by
    change A1563Cut34.a (577+1024*s)=9923778098715+17592186044416*s
    unfold A1563Cut34.a; omega
  rw [he] at hs
  have rank := rankOneLe 4194304 b root s (by decide +kernel) (by decide) (by decide) (by decide)
  have fresh : TailExact149.PointFresh (b.at s) := by
    apply TailExact149.fresh b s (by decide +kernel) ?_ (by decide) (by decide +kernel) (by decide)
    rintro ⟨q,eq⟩
    have bad := TailPointFilter.pointAvoid b s 5066549580791808 461188698735007 (by decide)
    apply bad
    rw [show b.at s=461188698735007+5066549580791808*q by simpa [HostMulti.J415] using eq,
      Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod]
  exact TailExact149.payExact (p:=b) (w:=s) (by decide +kernel) (by decide +kernel) fresh
    (TailBudget.payDetour 4194304 outer (root.at s) (b.at s) hs rank)
    ⟨Q19Exact.notPhase s (by decide),Q19Exact.notPhase s (by decide)⟩ (by decide +kernel) get
private def mixRoot (r : Nat) : Prog := ⟨9923778098715+17592186044416*r,1125899906842624⟩
private def mixChild (r : Nat) : Prog := ⟨412954635855525+732057358558752*r,46851670947760128⟩
private def mixOK (r : Nat) : Prop := let p := mixChild r; let root := mixRoot r
  Q19Exact.checkLeaf p ∧ Q19Exact.separate p ∧ Q19Exact.neq p 167 ∧ Q19Exact.neq p 1021 ∧
  AvoidGate p.a p.d ∧ AutoRank.high weights522 p.a p.d=1 ∧ p.a≤4194304*root.a ∧ p.d≤4194304*root.d
private instance (r : Nat) : Decidable (mixOK r) := by unfold mixOK; infer_instance
private theorem mixTable : (List.range 64).all (fun r => decide (r=12 ∨ r=32 ∨ r=29 ∨ mixOK r))=true := by decide +kernel
private theorem mix12 (s outer : Nat) (hs : Slack 4194304 outer ((mixRoot 12).at s)) (get : Get outer) :
    Transfer ((mixChild 12).at s) := by
  let root : Prog := mixRoot 12
  let z := 1497012197031+7625597484987*s
  change Transfer (9197642938560549+46851670947760128*s)
  rw [show 9197642938560549+46851670947760128*s=2085+6144*z by unfold z; omega]
  intro hx
  have x0 := (P53Three.meeting (Holdout37.path0 z) (Holdout37.path1 z)).mp hx
  have h0 : Transfer (4171+12288*z) := by
    rw [show 4171+12288*z=18395285877121099+93703341895520256*s by unfold z; omega]
    exact paid 4194304 ⟨18395285877121099,93703341895520256⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
  have y0 := h0 x0
  have x1 := (P53Three.meeting (Holdout37.path2 z) (Holdout37.path3 z)).mp y0
  have h1 : Transfer (14079+41472*z) := by
    rw [show 14079+41472*z=62084089835283711+316248778897380864*s by unfold z; omega]
    exact paid 4194304 ⟨62084089835283711,316248778897380864⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
  have y1 := h1 x1
  have x2 := (P53Three.meeting (Holdout37.path4 z) (Holdout37.path5 z)).mp y1
  have h2 : Transfer (4271893+12582912*z) := by
    rw [show 4271893+12582912*z=18836772738172006165+95952222101012742144*s by unfold z; omega]
    exact paid 4194304 ⟨18836772738172006165,95952222101012742144⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
  have y2 := h2 x2
  have x3 := (P53Three.meeting (Holdout37.path6 z) (Holdout37.path7 z)).mp y2
  have h3 : Transfer (100117+294912*z) := by
    rw [show 100117+294912*z=441486861050906389+2248880205492486144*s by unfold z; omega]
    exact paid 4194304 ⟨441486861050906389,2248880205492486144⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
  have y3 := h3 x3
  exact (P53Three.meeting (Holdout37.path8 z) (Holdout37.path9 z)).mp y3
private theorem mix32 (s outer : Nat) (hs : Slack 4194304 outer ((mixRoot 32).at s)) (get : Get outer) :
    Transfer ((mixChild 32).at s) := by
  let root : Prog := mixRoot 32
  let z := 3880011411089+7625597484987*s
  change Transfer (23838790109735589+46851670947760128*s)
  rw [show 23838790109735589+46851670947760128*s=4773+6144*z by unfold z; omega]
  intro hx
  have x0 := (P53Three.meeting (P53Repair677.path2_0 z) (P53Repair677.path2_1 z)).mp hx
  have h0 : Transfer (9547+12288*z) := by
    rw [show 9547+12288*z=47677580219471179+93703341895520256*s by unfold z; omega]
    exact paid 4194304 ⟨47677580219471179,93703341895520256⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
  have y0 := h0 x0
  have x1 := (P53Three.meeting (P53Repair677.path2_2 z) (P53Repair677.path2_3 z)).mp y0
  have h1 : Transfer (76381+98304*z) := by
    rw [show 76381+98304*z=381420641755769437+749626735164162048*s by unfold z; omega]
    exact paid 4194304 ⟨381420641755769437,749626735164162048⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
  have y1 := h1 x1
  have x2 := (P53Three.meeting (P53Repair677.path2_4 z) (P53Repair677.path2_5 z)).mp y1
  have h2 : Transfer (229141+294912*z) := by
    rw [show 229141+294912*z=1144261925267308309+2248880205492486144*s by unfold z; omega]
    exact paid 4194304 ⟨1144261925267308309,2248880205492486144⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
  have y2 := h2 x2
  exact (P53Three.meeting (P53Repair677.path2_6 z) (P53Repair677.path2_7 z)).mp y2
private theorem mix29 (s outer : Nat) (hs : Slack 4194304 outer ((mixRoot 29).at s)) (get : Get outer) :
    Transfer ((mixChild 29).at s) := by
  let root : Prog := mixRoot 29
  let z := 3522561528981+7625597484987*s
  change Transfer (21642618034059333+46851670947760128*s)
  rw [show 21642618034059333+46851670947760128*s=69+6144*z by unfold z; omega]
  intro hx
  have x0 := (P53Three.meeting (P53Local521.path69_0 z) (P53Local521.path69_1 z)).mp hx
  have h0 : Transfer (139+12288*z) := by
    rw [show 139+12288*z=43285236068118667+93703341895520256*s by unfold z; omega]
    exact paid 4194304 ⟨43285236068118667,93703341895520256⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
  have y0 := h0 x0
  have x1 := (P53Three.meeting (P53Local521.path69_2 z) (P53Local521.path69_3 z)).mp y0
  have h1 : Transfer (1117+98304*z) := by
    rw [show 1117+98304*z=346281888544949341+749626735164162048*s by unfold z; omega]
    exact paid 4194304 ⟨346281888544949341,749626735164162048⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
  have y1 := h1 x1
  have x2 := (P53Three.meeting (P53Local521.path69_4 z) (P53Local521.path69_5 z)).mp y1
  have h2 : Transfer (3349+294912*z) := by
    rw [show 3349+294912*z=1038845665634848021+2248880205492486144*s by unfold z; omega]
    exact paid 4194304 ⟨1038845665634848021,2248880205492486144⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
  have y2 := h2 x2
  exact (P53Three.meeting (P53Local521.path69_6 z) (P53Local521.path69_7 z)).mp y2
private theorem leafMix (s outer : Nat) (hs : Slack 4194304 outer (A1563Cut34.a (577+1024*s))) (get : Get outer) : Transfer (412954635855525+732057358558752*s) := by
  let r := s%64
  let q := s/64
  have h : s=r+64*q := by unfold r q; omega
  have hr : r<64 := Nat.mod_lt _ (by decide)
  have hc : 412954635855525+732057358558752*s=(mixChild r).at q := by unfold mixChild Prog.at; dsimp; omega
  have ha : A1563Cut34.a (577+1024*s)=(mixRoot r).at q := by unfold A1563Cut34.a mixRoot Prog.at; dsimp; omega
  rw [ha] at hs
  rw [hc]
  have g := of_decide_eq_true (List.all_eq_true.mp mixTable r (List.mem_range.mpr hr))
  rcases g with h12|h32|h29|ok
  · rw [h12] at hs ⊢; exact mix12 q outer hs get
  · rw [h32] at hs ⊢; exact mix32 q outer hs get
  · rw [h29] at hs ⊢; exact mix29 q outer hs get
  · rcases ok with ⟨a,b,c,d,e,f,g,h⟩
    exact paid 4194304 (mixChild r) (mixRoot r) q outer a b c d e f (by decide) g h hs get
theorem branch (s outer : Nat) (slack : Slack 4194304 outer (A1563Cut34.a (577+1024*s))) (get : Get outer) : Transfer (A1563Cut34.a (577+1024*s)) := by
  let root : Prog := ⟨9923778098715,17592186044416⟩
  have hre : A1563Cut34.a (577+1024*s)=root.at s := by
    change A1563Cut34.a (577+1024*s)=9923778098715+17592186044416*s
    unfold A1563Cut34.a; omega
  have hs : Slack 4194304 outer (root.at s) := hre ▸ slack
  let p := 218544469+387420489*s
  apply A1563Cut34.transport
  · rw [show A1563Cut34.u (577+1024*s)=8533+24576*p by unfold A1563Cut34.u p; omega]
    intro hx
    have x0 := (P53Three.meeting (P53Pair.row4mod12P00 p) (P53Pair.row4mod12P01 p)).mp hx
    have hp0 : Transfer (51207+147456*p) := by
      rw [show 51207+147456*p=32225693272071+57127475625984*s by unfold p; omega]
      let z := 15735201793+27894275208*s
      rw [show 32225693272071+57127475625984*s=7+2048*z by unfold z; omega]
      intro hstart
      have x0 := (P53Three.meeting (P53Repair677.path0_0 z) (P53Repair677.path0_1 z)).mp hstart
      have h0 : Transfer (1137+294912*z) := by
        rw [show 1137+294912*z=4640499831178353+8226356490141696*s by unfold z; omega]
        exact paid 4194304 ⟨4640499831178353,8226356490141696⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y0 := h0 x0
      have x1 := (P53Three.meeting (P53Repair677.path0_2 z) (P53Repair677.path0_3 z)).mp y0
      have h1 : Transfer (48541+12582912*z) := by
        rw [show 48541+12582912*z=197994659463609757+350991210246045696*s by unfold z; omega]
        exact paid 4194304 ⟨197994659463609757,350991210246045696⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y1 := h1 x1
      have x2 := (P53Three.meeting (P53Repair677.path0_4 z) (P53Repair677.path0_5 z)).mp y1
      have h2 : Transfer (46075+11943936*z) := by
        rw [show 46075+11943936*z=187940243162723323+333167437850738688*s by unfold z; omega]
        exact paid 4194304 ⟨187940243162723323,333167437850738688⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y2 := h2 x2
      have x3 := (P53Three.meeting (P53Repair677.path0_6 z) (P53Repair677.path0_7 z)).mp y2
      have h3 : Transfer (319+82944*z) := by
        rw [show 319+82944*z=1305140577518911+2313662762852352*s by unfold z; omega]
        exact paid 4194304 ⟨1305140577518911,2313662762852352⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y3 := h3 x3
      have x4 := (P53Three.meeting (P53Repair677.path0_8 z) (P53Repair677.path0_9 z)).mp y3
      have h4 : Transfer (145381+37748736*z) := by
        rw [show 145381+37748736*z=593983978390829029+1052973630738137088*s by unfold z; omega]
        exact paid 4194304 ⟨593983978390829029,1052973630738137088⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y4 := h4 x4
      have x5 := (P53Three.meeting (P53Repair677.path0_10 z) (P53Repair677.path0_11 z)).mp y4
      have h5 : Transfer (2269+589824*z) := by
        rw [show 2269+589824*z=9280999662356701+16452712980283392*s by unfold z; omega]
        exact paid 4194304 ⟨9280999662356701,16452712980283392⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y5 := h5 x5
      exact (P53Three.meeting (P53Repair677.path0_12 z) (P53Repair677.path0_13 z)).mp y5
    have y0 := hp0 x0
    have x1 := (P53Three.meeting (P53Pair.row4mod12P02 p) (P53Pair.row4mod12P03 p)).mp y0
    have hp1 : Transfer (129619+373248*p) := by
      rw [show 129619+373248*p=81571286094931+144603922678272*s by unfold p; omega]
      exact leaf1107 s outer slack get
    have y1 := hp1 x1
    have x2 := (P53Three.meeting (P53Pair.row4mod12P04 p) (P53Pair.row4mod12P05 p)).mp y1
    have hp2 : Transfer (1843467+5308416*p) := by
      rw [show 1843467+5308416*p=1160124957794571+2056589122535424*s by unfold p; omega]
      exact paid 4194304 ⟨1160124957794571,2056589122535424⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y2 := hp2 x2
    have x3 := (P53Three.meeting (P53Pair.row4mod12P06 p) (P53Pair.row4mod12P07 p)).mp y2
    have hp3 : Transfer (4369675+12582912*p) := by
      rw [show 4369675+12582912*p=2749925825883403+4874877920083968*s by unfold p; omega]
      exact paid 4194304 ⟨2749925825883403,4874877920083968⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y3 := hp3 x3
    have x4 := (P53Three.meeting (P53Pair.row4mod12P08 p) (P53Pair.row4mod12P09 p)).mp y3
    have hp4 : Transfer (38401+110592*p) := by
      rw [show 38401+110592*p=24169269954049+42845606719488*s by unfold p; omega]
      exact paid 4194304 ⟨24169269954049,42845606719488⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y4 := hp4 x4
    have x5 := (P53Three.meeting (P53Pair.row4mod12P10 p) (P53Pair.row4mod12P11 p)).mp y4
    have hp5 : Transfer (3276949+9437184*p) := by
      rw [show 3276949+9437184*p=2062444369412245+3656158440062976*s by unfold p; omega]
      exact leaf149 s outer slack get
    have y5 := hp5 x5
    have x6 := (P53Three.meeting (P53Pair.row4mod12P12 p) (P53Pair.row4mod12P13 p)).mp y5
    have hp6 : Transfer (4915453+14155776*p) := by
      rw [show 4915453+14155776*p=3093666554118397+5484237660094464*s by unfold p; omega]
      exact paid 4194304 ⟨3093666554118397,5484237660094464⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y6 := hp6 x6
    have x7 := (P53Three.meeting (P53Pair.row4mod12P14 p) (P53Pair.row4mod12P15 p)).mp y6
    have hp7 : Transfer (656133+1889568*p) := by
      rw [show 656133+1889568*p=412954635855525+732057358558752*s by unfold p; omega]
      exact leafMix s outer slack get
    have y7 := hp7 x7
    have x8 := (P53Three.meeting (P53Pair.row4mod12P16 p) (P53Pair.row4mod12P17 p)).mp y7
    have hp8 : Transfer (1638483+4718592*p) := by
      rw [show 1638483+4718592*p=1031222184706131+1828079220031488*s by unfold p; omega]
      exact paid 4194304 ⟨1031222184706131,1828079220031488⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y8 := hp8 x8
    exact (P53Three.meeting (P53Pair.row4mod12P18 p) (P53Pair.row4mod12P19 p)).mp y8
  · rw [show A1563Cut34.v (577+1024*s)=95375841951739+169075682574336*s by unfold A1563Cut34.v; omega]
    exact paid 4194304 ⟨95375841951739,169075682574336⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
#print axioms branch
end TailCut34High341Row4
