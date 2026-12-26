import TailCut34Branch205Even
namespace TailCut34Branch205Zero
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



private theorem first0 (m outer : Nat)
    (slack : Slack 16384 outer (A1563Cut34.a (30+128*(0+16*m)))) (get : Get outer) :
    Transfer (320504286471+1338925209984*(0+16*m)) := by
  let root : Prog := ⟨526389655067,35184372088832⟩
  have hre : A1563Cut34.a (30+128*(0+16*m))=root.at m := by
    change A1563Cut34.a (30+128*(0+16*m))=526389655067+35184372088832*m
    unfold A1563Cut34.a
    omega
  have hs : Slack 16384 outer (root.at m) := hre ▸ slack
  rw [show 320504286471+1338925209984*(0+16*m)=320504286471+21422803359744*m by omega]
  exact paid 16384 ⟨320504286471,21422803359744⟩ root m outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get

private theorem first1 (m outer : Nat)
    (slack : Slack 16384 outer (A1563Cut34.a (30+128*(1+16*m)))) (get : Get outer) :
    Transfer (320504286471+1338925209984*(1+16*m)) := by
  let root : Prog := ⟨2725412910619,35184372088832⟩
  have hre : A1563Cut34.a (30+128*(1+16*m))=root.at m := by
    change A1563Cut34.a (30+128*(1+16*m))=2725412910619+35184372088832*m
    unfold A1563Cut34.a
    omega
  have hs : Slack 16384 outer (root.at m) := hre ▸ slack
  rw [show 320504286471+1338925209984*(1+16*m)=1659429496455+21422803359744*m by omega]
  exact paid 16384 ⟨1659429496455,21422803359744⟩ root m outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get

private theorem first2 (m outer : Nat)
    (slack : Slack 16384 outer (A1563Cut34.a (30+128*(2+16*m)))) (get : Get outer) :
    Transfer (320504286471+1338925209984*(2+16*m)) := by
  let root : Prog := ⟨4924436166171,35184372088832⟩
  have hre : A1563Cut34.a (30+128*(2+16*m))=root.at m := by
    change A1563Cut34.a (30+128*(2+16*m))=4924436166171+35184372088832*m
    unfold A1563Cut34.a
    omega
  have hs : Slack 16384 outer (root.at m) := hre ▸ slack
  let z := 1464040384+10460353203*m
  rw [show 320504286471+1338925209984*(2+16*m)=7+2048*z by unfold z; omega]
  intro hx
  have x0 := (P53Three.meeting (P53Repair677.path0_0 z) (P53Repair677.path0_1 z)).mp hx
  have hp0 : Transfer (1137+294912*z) := by
    rw [show 1137+294912*z=431763077727345+3084883683803136*m by unfold z; omega]
    exact paid 16384 ⟨431763077727345,3084883683803136⟩ root m outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
  have y0 := hp0 x0
  have x1 := (P53Three.meeting (P53Repair677.path0_2 z) (P53Repair677.path0_3 z)).mp y0
  have hp1 : Transfer (48541+12582912*z) := by
    rw [show 48541+12582912*z=18421891316366749+131621703842267136*m by unfold z; omega]
    exact paid 16384 ⟨18421891316366749,131621703842267136⟩ root m outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
  have y1 := hp1 x1
  have x2 := (P53Three.meeting (P53Repair677.path0_4 z) (P53Repair677.path0_5 z)).mp y1
  have hp2 : Transfer (46075+11943936*z) := by
    rw [show 46075+11943936*z=17486404647957499+124937789194027008*m by unfold z; omega]
    exact paid 16384 ⟨17486404647957499,124937789194027008⟩ root m outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
  have y2 := hp2 x2
  have x3 := (P53Three.meeting (P53Repair677.path0_6 z) (P53Repair677.path0_7 z)).mp y2
  have hp3 : Transfer (319+82944*z) := by
    rw [show 319+82944*z=121433365610815+867623536069632*m by unfold z; omega]
    exact paid 16384 ⟨121433365610815,867623536069632⟩ root m outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
  have y3 := hp3 x3
  have x4 := (P53Three.meeting (P53Repair677.path0_8 z) (P53Repair677.path0_9 z)).mp y3
  have hp4 : Transfer (145381+37748736*z) := by
    rw [show 145381+37748736*z=55265673949100005+394865111526801408*m by unfold z; omega]
    exact paid 16384 ⟨55265673949100005,394865111526801408⟩ root m outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
  have y4 := hp4 x4
  have x5 := (P53Three.meeting (P53Repair677.path0_10 z) (P53Repair677.path0_11 z)).mp y4
  have hp5 : Transfer (2269+589824*z) := by
    rw [show 2269+589824*z=863526155454685+6169767367606272*m by unfold z; omega]
    exact paid 16384 ⟨863526155454685,6169767367606272⟩ root m outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
  have y5 := hp5 x5
  exact (P53Three.meeting (P53Repair677.path0_12 z) (P53Repair677.path0_13 z)).mp y5

private theorem first3 (m outer : Nat)
    (slack : Slack 16384 outer (A1563Cut34.a (30+128*(3+16*m)))) (get : Get outer) :
    Transfer (320504286471+1338925209984*(3+16*m)) := by
  let root : Prog := ⟨7123459421723,35184372088832⟩
  have hre : A1563Cut34.a (30+128*(3+16*m))=root.at m := by
    change A1563Cut34.a (30+128*(3+16*m))=7123459421723+35184372088832*m
    unfold A1563Cut34.a
    omega
  have hs : Slack 16384 outer (root.at m) := hre ▸ slack
  rw [show 320504286471+1338925209984*(3+16*m)=4337279916423+21422803359744*m by omega]
  exact paid 16384 ⟨4337279916423,21422803359744⟩ root m outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get

private theorem first4 (m outer : Nat)
    (slack : Slack 16384 outer (A1563Cut34.a (30+128*(4+16*m)))) (get : Get outer) :
    Transfer (320504286471+1338925209984*(4+16*m)) := by
  let root : Prog := ⟨9322482677275,35184372088832⟩
  have hre : A1563Cut34.a (30+128*(4+16*m))=root.at m := by
    change A1563Cut34.a (30+128*(4+16*m))=9322482677275+35184372088832*m
    unfold A1563Cut34.a
    omega
  have hs : Slack 16384 outer (root.at m) := hre ▸ slack
  rw [show 320504286471+1338925209984*(4+16*m)=5676205126407+21422803359744*m by omega]
  exact paid 16384 ⟨5676205126407,21422803359744⟩ root m outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get

private theorem first5 (m outer : Nat)
    (slack : Slack 16384 outer (A1563Cut34.a (30+128*(5+16*m)))) (get : Get outer) :
    Transfer (320504286471+1338925209984*(5+16*m)) := by
  let root : Prog := ⟨11521505932827,35184372088832⟩
  have hre : A1563Cut34.a (30+128*(5+16*m))=root.at m := by
    change A1563Cut34.a (30+128*(5+16*m))=11521505932827+35184372088832*m
    unfold A1563Cut34.a
    omega
  have hs : Slack 16384 outer (root.at m) := hre ▸ slack
  rw [show 320504286471+1338925209984*(5+16*m)=7015130336391+21422803359744*m by omega]
  exact paid 16384 ⟨7015130336391,21422803359744⟩ root m outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get

private theorem first6 (m outer : Nat)
    (slack : Slack 16384 outer (A1563Cut34.a (30+128*(6+16*m)))) (get : Get outer) :
    Transfer (320504286471+1338925209984*(6+16*m)) := by
  let root : Prog := ⟨13720529188379,35184372088832⟩
  have hre : A1563Cut34.a (30+128*(6+16*m))=root.at m := by
    change A1563Cut34.a (30+128*(6+16*m))=13720529188379+35184372088832*m
    unfold A1563Cut34.a
    omega
  have hs : Slack 16384 outer (root.at m) := hre ▸ slack
  rw [show 320504286471+1338925209984*(6+16*m)=8354055546375+21422803359744*m by omega]
  exact paid 16384 ⟨8354055546375,21422803359744⟩ root m outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get

private theorem first7 (m outer : Nat)
    (slack : Slack 16384 outer (A1563Cut34.a (30+128*(7+16*m)))) (get : Get outer) :
    Transfer (320504286471+1338925209984*(7+16*m)) := by
  let root : Prog := ⟨15919552443931,35184372088832⟩
  have hre : A1563Cut34.a (30+128*(7+16*m))=root.at m := by
    change A1563Cut34.a (30+128*(7+16*m))=15919552443931+35184372088832*m
    unfold A1563Cut34.a
    omega
  have hs : Slack 16384 outer (root.at m) := hre ▸ slack
  rw [show 320504286471+1338925209984*(7+16*m)=9692980756359+21422803359744*m by omega]
  exact paid 16384 ⟨9692980756359,21422803359744⟩ root m outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get

private theorem first8 (m outer : Nat)
    (slack : Slack 16384 outer (A1563Cut34.a (30+128*(8+16*m)))) (get : Get outer) :
    Transfer (320504286471+1338925209984*(8+16*m)) := by
  let root : Prog := ⟨18118575699483,35184372088832⟩
  have hre : A1563Cut34.a (30+128*(8+16*m))=root.at m := by
    change A1563Cut34.a (30+128*(8+16*m))=18118575699483+35184372088832*m
    unfold A1563Cut34.a
    omega
  have hs : Slack 16384 outer (root.at m) := hre ▸ slack
  rw [show 320504286471+1338925209984*(8+16*m)=11031905966343+21422803359744*m by omega]
  exact paid 16384 ⟨11031905966343,21422803359744⟩ root m outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get

private theorem first9 (m outer : Nat)
    (slack : Slack 16384 outer (A1563Cut34.a (30+128*(9+16*m)))) (get : Get outer) :
    Transfer (320504286471+1338925209984*(9+16*m)) := by
  let root : Prog := ⟨20317598955035,35184372088832⟩
  have hre : A1563Cut34.a (30+128*(9+16*m))=root.at m := by
    change A1563Cut34.a (30+128*(9+16*m))=20317598955035+35184372088832*m
    unfold A1563Cut34.a
    omega
  have hs : Slack 16384 outer (root.at m) := hre ▸ slack
  rw [show 320504286471+1338925209984*(9+16*m)=12370831176327+21422803359744*m by omega]
  exact paid 16384 ⟨12370831176327,21422803359744⟩ root m outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get

private theorem first10 (m outer : Nat)
    (slack : Slack 16384 outer (A1563Cut34.a (30+128*(10+16*m)))) (get : Get outer) :
    Transfer (320504286471+1338925209984*(10+16*m)) := by
  let root : Prog := ⟨22516622210587,35184372088832⟩
  have hre : A1563Cut34.a (30+128*(10+16*m))=root.at m := by
    change A1563Cut34.a (30+128*(10+16*m))=22516622210587+35184372088832*m
    unfold A1563Cut34.a
    omega
  have hs : Slack 16384 outer (root.at m) := hre ▸ slack
  rw [show 320504286471+1338925209984*(10+16*m)=13709756386311+21422803359744*m by omega]
  exact paid 16384 ⟨13709756386311,21422803359744⟩ root m outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get

private theorem first11 (m outer : Nat)
    (slack : Slack 16384 outer (A1563Cut34.a (30+128*(11+16*m)))) (get : Get outer) :
    Transfer (320504286471+1338925209984*(11+16*m)) := by
  let root : Prog := ⟨24715645466139,35184372088832⟩
  have hre : A1563Cut34.a (30+128*(11+16*m))=root.at m := by
    change A1563Cut34.a (30+128*(11+16*m))=24715645466139+35184372088832*m
    unfold A1563Cut34.a
    omega
  have hs : Slack 16384 outer (root.at m) := hre ▸ slack
  rw [show 320504286471+1338925209984*(11+16*m)=15048681596295+21422803359744*m by omega]
  exact paid 16384 ⟨15048681596295,21422803359744⟩ root m outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get

private theorem first12 (m outer : Nat)
    (slack : Slack 16384 outer (A1563Cut34.a (30+128*(12+16*m)))) (get : Get outer) :
    Transfer (320504286471+1338925209984*(12+16*m)) := by
  let root : Prog := ⟨26914668721691,35184372088832⟩
  have hre : A1563Cut34.a (30+128*(12+16*m))=root.at m := by
    change A1563Cut34.a (30+128*(12+16*m))=26914668721691+35184372088832*m
    unfold A1563Cut34.a
    omega
  have hs : Slack 16384 outer (root.at m) := hre ▸ slack
  rw [show 320504286471+1338925209984*(12+16*m)=16387606806279+21422803359744*m by omega]
  exact paid 16384 ⟨16387606806279,21422803359744⟩ root m outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get

private theorem first13 (m outer : Nat)
    (slack : Slack 16384 outer (A1563Cut34.a (30+128*(13+16*m)))) (get : Get outer) :
    Transfer (320504286471+1338925209984*(13+16*m)) := by
  let root : Prog := ⟨29113691977243,35184372088832⟩
  have hre : A1563Cut34.a (30+128*(13+16*m))=root.at m := by
    change A1563Cut34.a (30+128*(13+16*m))=29113691977243+35184372088832*m
    unfold A1563Cut34.a
    omega
  have hs : Slack 16384 outer (root.at m) := hre ▸ slack
  rw [show 320504286471+1338925209984*(13+16*m)=17726532016263+21422803359744*m by omega]
  exact paid 16384 ⟨17726532016263,21422803359744⟩ root m outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get

private theorem first14 (m outer : Nat)
    (slack : Slack 16384 outer (A1563Cut34.a (30+128*(14+16*m)))) (get : Get outer) :
    Transfer (320504286471+1338925209984*(14+16*m)) := by
  let root : Prog := ⟨31312715232795,35184372088832⟩
  have hre : A1563Cut34.a (30+128*(14+16*m))=root.at m := by
    change A1563Cut34.a (30+128*(14+16*m))=31312715232795+35184372088832*m
    unfold A1563Cut34.a
    omega
  have hs : Slack 16384 outer (root.at m) := hre ▸ slack
  rw [show 320504286471+1338925209984*(14+16*m)=19065457226247+21422803359744*m by omega]
  exact paid 16384 ⟨19065457226247,21422803359744⟩ root m outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get

private theorem first15 (m outer : Nat)
    (slack : Slack 16384 outer (A1563Cut34.a (30+128*(15+16*m)))) (get : Get outer) :
    Transfer (320504286471+1338925209984*(15+16*m)) := by
  let root : Prog := ⟨33511738488347,35184372088832⟩
  have hre : A1563Cut34.a (30+128*(15+16*m))=root.at m := by
    change A1563Cut34.a (30+128*(15+16*m))=33511738488347+35184372088832*m
    unfold A1563Cut34.a
    omega
  have hs : Slack 16384 outer (root.at m) := hre ▸ slack
  rw [show 320504286471+1338925209984*(15+16*m)=20404382436231+21422803359744*m by omega]
  exact paid 16384 ⟨20404382436231,21422803359744⟩ root m outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get

private theorem first (s outer : Nat)
    (slack : Slack 16384 outer (A1563Cut34.a (30+128*s))) (get : Get outer) :
    Transfer (320504286471+1338925209984*s) := by
  have bound : s%16<16 := Nat.mod_lt _ (by decide)
  have cases : s%16=0 ∨ s%16=1 ∨ s%16=2 ∨ s%16=3 ∨ s%16=4 ∨ s%16=5 ∨ s%16=6 ∨ s%16=7 ∨ s%16=8 ∨ s%16=9 ∨ s%16=10 ∨ s%16=11 ∨ s%16=12 ∨ s%16=13 ∨ s%16=14 ∨ s%16=15 := by omega
  rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have eq : s=0+16*(s/16) := by omega
    exact eq.symm ▸ first0 (s/16) outer (eq ▸ slack) get
  · have eq : s=1+16*(s/16) := by omega
    exact eq.symm ▸ first1 (s/16) outer (eq ▸ slack) get
  · have eq : s=2+16*(s/16) := by omega
    exact eq.symm ▸ first2 (s/16) outer (eq ▸ slack) get
  · have eq : s=3+16*(s/16) := by omega
    exact eq.symm ▸ first3 (s/16) outer (eq ▸ slack) get
  · have eq : s=4+16*(s/16) := by omega
    exact eq.symm ▸ first4 (s/16) outer (eq ▸ slack) get
  · have eq : s=5+16*(s/16) := by omega
    exact eq.symm ▸ first5 (s/16) outer (eq ▸ slack) get
  · have eq : s=6+16*(s/16) := by omega
    exact eq.symm ▸ first6 (s/16) outer (eq ▸ slack) get
  · have eq : s=7+16*(s/16) := by omega
    exact eq.symm ▸ first7 (s/16) outer (eq ▸ slack) get
  · have eq : s=8+16*(s/16) := by omega
    exact eq.symm ▸ first8 (s/16) outer (eq ▸ slack) get
  · have eq : s=9+16*(s/16) := by omega
    exact eq.symm ▸ first9 (s/16) outer (eq ▸ slack) get
  · have eq : s=10+16*(s/16) := by omega
    exact eq.symm ▸ first10 (s/16) outer (eq ▸ slack) get
  · have eq : s=11+16*(s/16) := by omega
    exact eq.symm ▸ first11 (s/16) outer (eq ▸ slack) get
  · have eq : s=12+16*(s/16) := by omega
    exact eq.symm ▸ first12 (s/16) outer (eq ▸ slack) get
  · have eq : s=13+16*(s/16) := by omega
    exact eq.symm ▸ first13 (s/16) outer (eq ▸ slack) get
  · have eq : s=14+16*(s/16) := by omega
    exact eq.symm ▸ first14 (s/16) outer (eq ▸ slack) get
  · have eq : s=15+16*(s/16) := by omega
    exact eq.symm ▸ first15 (s/16) outer (eq ▸ slack) get

theorem branch (s outer : Nat)
    (slack : Slack 16384 outer (A1563Cut34.a (30+128*s))) (get : Get outer) :
    Transfer (A1563Cut34.a (30+128*s)) := by
  let root : Prog := ⟨526389655067,2199023255552⟩
  have hre : A1563Cut34.a (30+128*s)=root.at s := by
    change A1563Cut34.a (30+128*s)=526389655067+2199023255552*s
    unfold A1563Cut34.a
    omega
  have hs : Slack 16384 outer (root.at s) := hre ▸ slack
  let p := 1112862105+4649045868*s
  let z := 278215526+1162261467*s
  have hb : Transfer (Base0A11Cut205.b p) := by
    rw [show Base0A11Cut205.b p=259+576*z by unfold Base0A11Cut205.b p z; omega]
    intro hx
    have x0 := (P53Three.meeting (P53M32.row259P00 z) (P53M32.row259P01 z)).mp hx
    have hp0 : Transfer (519+1152*z) := by
      rw [show 519+1152*z=320504286471+1338925209984*s by unfold z; omega]
      exact first s outer slack get
    have y0 := hp0 x0
    have x1 := (P53Three.meeting (P53M32.row259P02 z) (P53M32.row259P03 z)).mp y0
    have hp1 : Transfer (9355+20736*z) := by
      rw [show 9355+20736*z=5769077156491+24100653779712*s by unfold z; omega]
      exact paid 16384 ⟨5769077156491,24100653779712⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y1 := hp1 x1
    have x2 := (P53Three.meeting (P53M32.row259P04 z) (P53M32.row259P05 z)).mp y1
    have hp2 : Transfer (7185241+15925248*z) := by
      rw [show 7185241+15925248*z=4430651256185689+18509302102818816*s by unfold z; omega]
      exact paid 16384 ⟨4430651256185689,18509302102818816⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y2 := hp2 x2
    have x3 := (P53Three.meeting (P53M32.row259P06 z) (P53M32.row259P07 z)).mp y2
    have hp3 : Transfer (168403+373248*z) := by
      rw [show 168403+373248*z=103843388816851+433811768034816*s by unfold z; omega]
      exact paid 16384 ⟨103843388816851,433811768034816⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y3 := hp3 x3
    have x4 := (P53Three.meeting (P53M32.row259P08 z) (P53M32.row259P09 z)).mp y3
    have hp4 : Transfer (88699+196608*z) := by
      rw [show 88699+196608*z=54699398224507+228509902503936*s by unfold z; omega]
      exact paid 16384 ⟨54699398224507,228509902503936⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y4 := hp4 x4
    have x5 := (P53Three.meeting (P53M32.row259P10 z) (P53M32.row259P11 z)).mp y4
    have hp5 : Transfer (1419193+3145728*z) := by
      rw [show 1419193+3145728*z=875190371592121+3656158440062976*s by unfold z; omega]
      exact paid 16384 ⟨875190371592121,3656158440062976⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
    have y5 := hp5 x5
    exact (P53Three.meeting (P53M32.row259P12 z) (P53M32.row259P13 z)).mp y5
  apply A1563Cut34.transport
  · rw [show A1563Cut34.u (30+128*s)=Base0A11Cut205.a p by unfold A1563Cut34.u Base0A11Cut205.a p; omega]
    exact Base0A11Cut205.transferViaB p hb
  · rw [show A1563Cut34.v (30+128*s)=5059046670331+21134460321792*s by unfold A1563Cut34.v; omega]
    exact paid 16384 ⟨5059046670331,21134460321792⟩ root s outer (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hs get
#print axioms branch
end TailCut34Branch205Zero
