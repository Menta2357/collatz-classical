import TailCut34LowRank
namespace TailCut34High341Row10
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

private theorem leaf (s outer : Nat)
    (slack : Slack 2097152 outer (A1563Cut34.a (65+1024*s))) (get : Get outer)
    (ih : ∀ j, newRank j<newRank (A1563Cut34.a (65+1024*s)) → Transfer j) :
    Transfer (2317331188947+36150980669568*s) := by
  let root : Prog := ⟨1127685076507,17592186044416⟩
  let b : Prog := ⟨2317331188947,36150980669568⟩
  have hre : A1563Cut34.a (65+1024*s)=root.at s := by
    change A1563Cut34.a (65+1024*s)=1127685076507+17592186044416*s
    unfold A1563Cut34.a
    omega
  have hs : Slack 2097152 outer (root.at s) := hre ▸ slack
  have rank : newRank (b.at s)≤3*newRank (root.at s) := by
    have hi := AutoRank.upper weights522 2317331188947 36150980669568 s
    rw [show AutoRank.high weights522 2317331188947 36150980669568=1 by decide +kernel] at hi
    have hi' := Nat.mul_le_mul_right (2*(2317331188947+36150980669568*s)+1) hi
    rw [Nat.one_mul] at hi'
    have low := Nat.mul_le_mul_right (2*root.at s+1)
      (show 1≤AutoRank.wt weights522 (root.at s) from AutoRank.baseBound _ _)
    rw [Nat.one_mul] at low
    have sb : 2*(2317331188947+36150980669568*s)+1≤3*(2*root.at s+1) := by
      change 2*(2317331188947+36150980669568*s)+1≤3*(2*(1127685076507+17592186044416*s)+1)
      omega
    unfold newRank AutoRank.rank
    exact Nat.le_trans hi' (Nat.le_trans sb (Nat.mul_le_mul_left 3 low))
  have bd : NewDown outer (b.at s) := by
    apply TailBudget.payDetour 2097152 outer (root.at s) (b.at s) hs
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
  · by_cases adapt : Phase1107AdaptiveNet.Cut (b.at s)
    · obtain ⟨r,hr,q,eq,_⟩ := adapt
      rw [eq]
      exact Phase1107AdaptiveDirect.direct r q hr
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
        · exact adapt
        · rintro ⟨q,_,_,eq⟩
          have bad := TailPointFilter.pointAvoid b s 219122084616339456 88448257512461395 (by decide)
          apply bad
          unfold NineCRT.origin NineCRT.idx at eq
          rw [show b.at s=88448257512461395+219122084616339456*q by omega,
              Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod]
      exact TailExactPoint.payExact (p:=b) (w:=s) (by decide +kernel) (by decide +kernel) fresh bd
        ⟨Q19Exact.notPhase s (by decide),Q19Exact.notPhase s (by decide)⟩ (by decide +kernel) get
theorem branch (s outer : Nat)
    (slack : Slack 2097152 outer (A1563Cut34.a (65+1024*s))) (get : Get outer)
    (ih : ∀ j, newRank j<newRank (A1563Cut34.a (65+1024*s)) → Transfer j) :
    Transfer (A1563Cut34.a (65+1024*s)) := by
  let root : Prog := ⟨1127685076507,17592186044416⟩
  have hre : A1563Cut34.a (65+1024*s)=root.at s := by
    change A1563Cut34.a (65+1024*s)=1127685076507+17592186044416*s
    unfold A1563Cut34.a
    omega
  have hs : Slack 2097152 outer (root.at s) := hre ▸ slack
  let p := 24834224+387420489*s
  apply A1563Cut34.transport
  · rw [show A1563Cut34.u (65+1024*s)=20821+24576*p by unfold A1563Cut34.u p; omega]
    intro hx
    have x0 := (P53Three.meeting (P53Pair.row10mod12P00 p) (P53Pair.row10mod12P01 p)).mp hx
    have hp0 : Transfer (124935+147456*p) := by
      rw [show 124935+147456*p=3661955459079+57127475625984*s by unfold p; omega]
      let z := 1788064189+27894275208*s
      rw [show 3661955459079+57127475625984*s=7+2048*z by unfold z; omega]
      intro hstart
      have x0 := (P53Three.meeting (P53Repair677.path0_0 z) (P53Repair677.path0_1 z)).mp hstart
      have h0 : Transfer (1137+294912*z) := by
        rw [show 1137+294912*z=527321586107505+8226356490141696*s by unfold z; omega]
        exact paid 2097152 ⟨527321586107505,8226356490141696⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y0 := h0 x0
      have x1 := (P53Three.meeting (P53Repair677.path0_2 z) (P53Repair677.path0_3 z)).mp y0
      have h1 : Transfer (48541+12582912*z) := by
        rw [show 48541+12582912*z=22499054340586909+350991210246045696*s by unfold z; omega]
        exact paid 2097152 ⟨22499054340586909,350991210246045696⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y1 := h1 x1
      have x2 := (P53Three.meeting (P53Repair677.path0_4 z) (P53Repair677.path0_5 z)).mp y1
      have h2 : Transfer (46075+11943936*z) := by
        rw [show 46075+11943936*z=21356524237353979+333167437850738688*s by unfold z; omega]
        exact paid 2097152 ⟨21356524237353979,333167437850738688⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y2 := h2 x2
      have x3 := (P53Three.meeting (P53Repair677.path0_6 z) (P53Repair677.path0_7 z)).mp y2
      have h3 : Transfer (319+82944*z) := by
        rw [show 319+82944*z=148309196092735+2313662762852352*s by unfold z; omega]
        exact paid 2097152 ⟨148309196092735,2313662762852352⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y3 := h3 x3
      have x4 := (P53Three.meeting (P53Repair677.path0_8 z) (P53Repair677.path0_9 z)).mp y3
      have h4 : Transfer (145381+37748736*z) := by
        rw [show 145381+37748736*z=67497163021760485+1052973630738137088*s by unfold z; omega]
        exact paid 2097152 ⟨67497163021760485,1052973630738137088⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y4 := h4 x4
      have x5 := (P53Three.meeting (P53Repair677.path0_10 z) (P53Repair677.path0_11 z)).mp y4
      have h5 : Transfer (2269+589824*z) := by
        rw [show 2269+589824*z=1054643172215005+16452712980283392*s by unfold z; omega]
        exact paid 2097152 ⟨1054643172215005,16452712980283392⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y5 := h5 x5
      exact (P53Three.meeting (P53Repair677.path0_12 z) (P53Repair677.path0_13 z)).mp y5
    have y0 := hp0 x0
    have x1 := (P53Three.meeting (P53Pair.row10mod12P02 p) (P53Pair.row10mod12P03 p)).mp y0
    have hp1 : Transfer (316243+373248*p) := by
      rw [show 316243+373248*p=9269324755795+144603922678272*s by unfold p; omega]
      exact paid 2097152 ⟨9269324755795,144603922678272⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y1 := hp1 x1
    have x2 := (P53Three.meeting (P53Pair.row10mod12P04 p) (P53Pair.row10mod12P05 p)).mp y1
    have hp2 : Transfer (499737+589824*p) := by
      rw [show 499737+589824*p=14647821836313+228509902503936*s by unfold p; omega]
      let z := 7152256756+111577100832*s
      rw [show 14647821836313+228509902503936*s=25+2048*z by unfold z; omega]
      intro hstart
      have x0 := (P53Three.meeting (P53Phase25Books.p00 z) (P53Phase25Books.p01 z)).mp hstart
      have h0 : Transfer (985+73728*z) := by
        rw [show 985+73728*z=527321586107353+8226356490141696*s by unfold z; omega]
        exact paid 2097152 ⟨527321586107353,8226356490141696⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y0 := h0 x0
      have x1 := (P53Three.meeting (P53Phase25Books.p02 z) (P53Phase25Books.p03 z)).mp y0
      have h1 : Transfer (4435+331776*z) := by
        rw [show 4435+331776*z=2372947137483091+37018604205637632*s by unfold z; omega]
        exact paid 2097152 ⟨2372947137483091,37018604205637632⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y1 := h1 x1
      have x2 := (P53Three.meeting (P53Phase25Books.p04 z) (P53Phase25Books.p05 z)).mp y1
      have h2 : Transfer (10507+786432*z) := by
        rw [show 10507+786432*z=5624763585145099+87747802561511424*s by unfold z; omega]
        exact paid 2097152 ⟨5624763585145099,87747802561511424⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y2 := h2 x2
      have x3 := (P53Three.meeting (P53Phase25Books.p06 z) (P53Phase25Books.p07 z)).mp y2
      have h3 : Transfer (166873+12582912*z) := by
        rw [show 166873+12582912*z=89996217362320345+1403964840984182784*s by unfold z; omega]
        exact paid 2097152 ⟨89996217362320345,1403964840984182784⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y3 := h3 x3
      have x4 := (P53Three.meeting (P53Phase25Books.p08 z) (P53Phase25Books.p09 z)).mp y3
      have h4 : Transfer (2534395+191102976*z) := by
        rw [show 2534395+191102976*z=1366817551190240251+21322716022447276032*s by unfold z; omega]
        exact paid 2097152 ⟨1366817551190240251,21322716022447276032⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y4 := h4 x4
      have x5 := (P53Three.meeting (P53Phase25Books.p10 z) (P53Phase25Books.p11 z)).mp y4
      have h5 : Transfer (26397+1990656*z) := by
        rw [show 26397+1990656*z=14237682824898333+222111625233825792*s by unfold z; omega]
        exact paid 2097152 ⟨14237682824898333,222111625233825792⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y5 := h5 x5
      have x6 := (P53Three.meeting (P53Phase25Books.p12 z) (P53Phase25Books.p13 z)).mp y5
      have h6 : Transfer (11731+884736*z) := by
        rw [show 11731+884736*z=6327859033288147+98716277881700352*s by unfold z; omega]
        exact paid 2097152 ⟨6327859033288147,98716277881700352⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y6 := h6 x6
      have x7 := (P53Three.meeting (P53Phase25Books.p14 z) (P53Phase25Books.p15 z)).mp y6
      have h7 : Transfer (157+12288*z) := by
        rw [show 157+12288*z=87886931017885+1371059415023616*s by unfold z; omega]
        exact paid 2097152 ⟨87886931017885,1371059415023616⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y7 := h7 x7
      have x8 := (P53Three.meeting (P53Phase25Books.p16 z) (P53Phase25Books.p17 z)).mp y7
      have h8 : Transfer (265+20736*z) := by
        rw [show 265+20736*z=148309196092681+2313662762852352*s by unfold z; omega]
        exact paid 2097152 ⟨148309196092681,2313662762852352⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y8 := h8 x8
      have x9 := (P53Three.meeting (P53Phase25Books.p18 z) (P53Phase25Books.p19 z)).mp y8
      have h9 : Transfer (20155+1572864*z) := by
        rw [show 20155+1572864*z=11249527170289339+175495605123022848*s by unfold z; omega]
        exact paid 2097152 ⟨11249527170289339,175495605123022848⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y9 := h9 x9
      have x10 := (P53Three.meeting (P53Phase25Books.p20 z) (P53Phase25Books.p21 z)).mp y9
      have h10 : Transfer (5035+393216*z) := by
        rw [show 5035+393216*z=2812381792572331+43873901280755712*s by unfold z; omega]
        exact paid 2097152 ⟨2812381792572331,43873901280755712⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y10 := h10 x10
      have x11 := (P53Three.meeting (P53Phase25Books.p22 z) (P53Phase25Books.p23 z)).mp y10
      have h11 : Transfer (322225+25165824*z) := by
        rw [show 322225+25165824*z=179992434724629169+2807929681968365568*s by unfold z; omega]
        exact paid 2097152 ⟨179992434724629169,2807929681968365568⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y11 := h11 x11
      have x12 := (P53Three.meeting (P53Phase25Books.p24 z) (P53Phase25Books.p25 z)).mp y11
      have h12 : Transfer (50973+3981312*z) := by
        rw [show 50973+3981312*z=28475365649794845+444223250467651584*s by unfold z; omega]
        exact paid 2097152 ⟨28475365649794845,444223250467651584⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y12 := h12 x12
      have x13 := (P53Three.meeting (P53Phase25Books.p26 z) (P53Phase25Books.p27 z)).mp y12
      have h13 : Transfer (60411+4718592*z) := by
        rw [show 60411+4718592*z=33748581510867963+526486815369068544*s by unfold z; omega]
        exact paid 2097152 ⟨33748581510867963,526486815369068544⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y13 := h13 x13
      have x14 := (P53Three.meeting (P53Phase25Books.p28 z) (P53Phase25Books.p29 z)).mp y13
      have h14 : Transfer (1857+147456*z) := by
        rw [show 1857+147456*z=1054643172214593+16452712980283392*s by unfold z; omega]
        exact paid 2097152 ⟨1054643172214593,16452712980283392⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y14 := h14 x14
      have x15 := (P53Three.meeting (P53Phase25Books.p30 z) (P53Phase25Books.p31 z)).mp y14
      have h15 : Transfer (9907+786432*z) := by
        rw [show 9907+786432*z=5624763585144499+87747802561511424*s by unfold z; omega]
        exact paid 2097152 ⟨5624763585144499,87747802561511424⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y15 := h15 x15
      have x16 := (P53Three.meeting (P53Phase25Books.p32 z) (P53Phase25Books.p33 z)).mp y15
      have h16 : Transfer (4179+331776*z) := by
        rw [show 4179+331776*z=2372947137482835+37018604205637632*s by unfold z; omega]
        exact paid 2097152 ⟨2372947137482835,37018604205637632⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
      have y16 := h16 x16
      exact (P53Three.meeting (P53Phase25Books.p34 z) (P53Phase25Books.p35 z)).mp y16
    have y2 := hp2 x2
    have x3 := (P53Three.meeting (P53Pair.row10mod12P06 p) (P53Pair.row10mod12P07 p)).mp y2
    have hp3 : Transfer (79059+93312*p) := by
      rw [show 79059+93312*p=2317331188947+36150980669568*s by unfold p; omega]
      exact leaf s outer slack get ih
    have y3 := hp3 x3
    exact (P53Three.meeting (P53Pair.row10mod12P08 p) (P53Pair.row10mod12P09 p)).mp y3
  · rw [show A1563Cut34.v (65+1024*s)=10838000664571+169075682574336*s by unfold A1563Cut34.v; omega]
    exact paid 2097152 ⟨10838000664571,169075682574336⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
#print axioms branch
end TailCut34High341Row10
