import FiveXHK17
import Early146

namespace K17FirstTwo
open PartitionK17 Phase85Unweighted CentralBridge
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open GapSkewFast103 Frontier2047HostPartition
open P53Balance (NewDown weights522)
open RebaseJointLast22GuardNo1873 (Delta)
open JointGate92V7Last22Guard (AvoidGate gateRows)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

def First (i : Nat) := V16K17.Extra i ∨ XHK17.Extra i ∨
  PortXHK17.Extra i ∨ FiveXHK17.Extra i
def Extra (i : Nat) := First i ∨ Early146.Extra i
def Candidate (i : Nat) := GateK17Joint.Candidate i ∨ Extra i
def Remaining0 := Rest Candidate

private theorem early_phase {i : Nat} (h : Early146.Extra i) : i%2048=167 := by
  obtain ⟨m,rfl⟩ := h
  unfold org InputK17.org
  omega

private theorem first_phase {i : Nat} (h : First i) : i%2048=167 := by
  rcases h with v|x|p|f
  · exact V16K17.phase v
  · exact XHK17.phase x
  · exact PortXHK17.phase p
  · exact FiveXHK17.phase f

private theorem phase {i : Nat} (h : Extra i) : i%2048=167 :=
  h.elim first_phase early_phase

private theorem delta_not167 (i : Nat) (h : Delta i) : i%2048 ≠ 167 := by
  rcases h with (v7|six|nine)|j22
  · have := PortV7TerminalWideUnion.candidatePhase i v7
    omega
  · obtain ⟨p,t,rfl⟩ := six
    cases p <;> simp only [SixGate.origin] <;> omega
  · obtain ⟨p,t,rfl⟩ := nine
    cases p <;> simp only [RankGate.origin] <;> omega
  · rcases j22 with ((⟨t,_,rfl⟩|⟨t,rfl⟩)|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩)|⟨t,_,rfl⟩
    all_goals simp only [JointGate92V7Bridge6_22.target, JointGate92V7Bridge6_22.target3,
      JointGate92V7Bridge6_22.target6, JointGate92V7Bridge6_22.target54,
      JointGate92V7Bridge6_22.target86, JointGate92V7Bridge6_22.target118,
      JointGate92V7Last22Guard.edge22]
    all_goals omega

private theorem outsideDelta (b d t : Nat) (hg : AvoidGate b d)
    (ph : (b+d*t)%2048≠1021) : ¬Delta (b+d*t) := by
  have no (x y v : Nat) (mem : (x,y) ∈ gateRows) (hxy : x<y) (eq : b+d*t=x+y*v) : False := by
    apply P53Three.affineAvoid (t:=t) (of_decide_eq_true (List.all_eq_true.mp hg (x,y) mem))
    rw [eq]
    rw [Nat.add_mod x (y*v) y, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
    exact Nat.mod_eq_of_lt hxy
  rintro ((v7|six|nine)|recent)
  · exact ph (PortV7TerminalWideUnion.candidatePhase _ v7)
  · obtain ⟨p,v,eq⟩ := six
    cases p <;> simp only [SixGate.origin] at eq
    · exact no 2089 7247757312 v (by decide) (by decide) eq
    · exact no 2587 463856467968 v (by decide) (by decide) eq
    · exact no 2427 28991029248 v (by decide) (by decide) eq
    · exact no 2661 463856467968 v (by decide) (by decide) eq
    · exact no 2593 463856467968 v (by decide) (by decide) eq
    · exact no 2203 463856467968 v (by decide) (by decide) eq
  · obtain ⟨p,v,eq⟩ := nine
    cases p <;> simp only [RankGate.origin] at eq
    · exact no 2251 463856467968 v (by decide) (by decide) eq
    · exact no 2347 463856467968 v (by decide) (by decide) eq
    · exact no 2367 463856467968 v (by decide) (by decide) eq
    · exact no 2517 463856467968 v (by decide) (by decide) eq
    · exact no 2521 463856467968 v (by decide) (by decide) eq
    · exact no 2571 463856467968 v (by decide) (by decide) eq
    · exact no 2395 463856467968 v (by decide) (by decide) eq
    · exact no 2557 463856467968 v (by decide) (by decide) eq
    · exact no 2433 463856467968 v (by decide) (by decide) eq

  · apply ph
    rcases recent with ((⟨t,_,e⟩|⟨t,e⟩)|⟨t,e⟩|⟨t,e⟩|⟨t,e⟩|⟨t,e⟩)|⟨t,_,e⟩
    all_goals simp only [JointGate92V7Bridge6_22.target, JointGate92V7Bridge6_22.target3,
      JointGate92V7Bridge6_22.target6, JointGate92V7Bridge6_22.target54,
      JointGate92V7Bridge6_22.target86, JointGate92V7Bridge6_22.target118,
      JointGate92V7Last22Guard.edge22] at e
    all_goals omega

def Get (a : Nat) := ∀ j, LiveNow j → ¬ Candidate j → NewDown a j → Transfer j
theorem pay {a d w : Nat} {p : Prog}
    (ok : Var167.checkLeaf (999999,999999) p)
    (price : AutoRank.check weights522 ⟨a,d,p.a,p.d⟩ = true)
    (off : p.at w%2048≠167 ∧ p.at w%2048≠1021)
    (gate : AvoidGate p.a p.d) (get : Get (a+d*w)) : Transfer (p.at w) := by
  apply Var167.port ok
  rintro i live old rfl _
  apply get _ live
  · rintro (((((c|j)|j|j)|delta)|e)|extra)
    · rcases LTwoK17.splitAll c with a|b
      · exact old a
      · exact off.1 (LTwoK17.phaseAll b)
    · exact off.2 (LTwoK17.phaseJ j)
    · obtain ⟨v,e⟩ := j
      apply off.2
      unfold J22Rest20Phase33FiveLeaf.a J22Rest20Phase33FiveLeaf.ad at e
      omega
    · obtain ⟨v,_,e⟩ := j
      apply off.2
      unfold J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad at e
      omega
    · exact outsideDelta p.a p.d w gate off.2 delta
    · exact off.1 (JointK17.phase e)
    · exact off.1 (phase extra)
  · exact AutoRank.sound weights522 ⟨a,d,p.a,p.d⟩ price w

theorem routeV16 (w : Nat) (get : Get (org (PartitionK17.vt w))) :
    Transfer (org (PartitionK17.vt w)) := by
  rw [show org (PartitionK17.vt w)=3987867678356205542090919+6624737266949237011120128*w by unfold org InputK17.org PartitionK17.vt; omega] at get ⊢
  have pL : Transfer ((⟨25584343519112653932457,42501298345826806923264⟩ : Prog).at w) := pay (a:=3987867678356205542090919) (d:=6624737266949237011120128) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pN : Transfer ((⟨218566247173044430274085,363087263602825104457728⟩ : Prog).at w) := pay (a:=3987867678356205542090919) (d:=6624737266949237011120128) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pH : Transfer ((⟨245887028069674984058877,408473171553178242514944⟩ : Prog).at w) := pay (a:=3987867678356205542090919) (d:=6624737266949237011120128) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pB : Transfer ((⟨252642200810110596358099,419695019469829734137856⟩ : Prog).at w) := pay (a:=3987867678356205542090919) (d:=6624737266949237011120128) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pI : Transfer ((⟨709754769902752402388701,1179060905177244575465472⟩ : Prog).at w) := pay (a:=3987867678356205542090919) (d:=6624737266949237011120128) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pJ : Transfer ((⟨11089918279730506287315,18422826643394446491648⟩ : Prog).at w) := pay (a:=3987867678356205542090919) (d:=6624737266949237011120128) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pP : Transfer ((⟨112285422582271376159157,186531119764368770727936⟩ : Prog).at w) := pay (a:=3987867678356205542090919) (d:=6624737266949237011120128) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have e0 := shift_meet (xp ⟨3987867678356205542090919,6624737266949237011120128⟩) 46 (xp ⟨25584343519112653932457,42501298345826806923264⟩) 72 (by decide +kernel) w
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨25584343519112653932457,42501298345826806923264⟩) 72 (xp ⟨218566247173044430274085,363087263602825104457728⟩) 64 (by decide +kernel) w
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨218566247173044430274085,363087263602825104457728⟩) 64 (xp ⟨245887028069674984058877,408473171553178242514944⟩) 61 (by decide +kernel) w
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨245887028069674984058877,408473171553178242514944⟩) 61 (xp ⟨252642200810110596358099,419695019469829734137856⟩) 23 (by decide +kernel) w
  rw [yp_at,xp_at] at e3
  have e4 := shift_meet (yp ⟨252642200810110596358099,419695019469829734137856⟩) 23 (xp ⟨709754769902752402388701,1179060905177244575465472⟩) 34 (by decide +kernel) w
  rw [yp_at,xp_at] at e4
  have e5 := shift_meet (yp ⟨709754769902752402388701,1179060905177244575465472⟩) 34 (xp ⟨11089918279730506287315,18422826643394446491648⟩) 28 (by decide +kernel) w
  rw [yp_at,xp_at] at e5
  have e6 := shift_meet (yp ⟨11089918279730506287315,18422826643394446491648⟩) 28 (xp ⟨112285422582271376159157,186531119764368770727936⟩) 25 (by decide +kernel) w
  rw [yp_at,xp_at] at e6
  have e7 := shift_meet (yp ⟨112285422582271376159157,186531119764368770727936⟩) 25 (yp ⟨3987867678356205542090919,6624737266949237011120128⟩) 46 (by decide +kernel) w
  rw [yp_at,yp_at] at e7
  exact fun hx => (e7 (pP (e6 (pJ (e5 (pI (e4 (pB (e3 (pH (e2 (pN (e1 (pL (e0 hx)))))))))))))))

theorem routeXH (w : Nat) (get : Get (org (XHK17.ht w))) :
    Transfer (org (XHK17.ht w)) := by
  rw [show org (XHK17.ht w)=2688365032027342863640743+26498949067796948044480512*w by unfold org InputK17.org XHK17.ht; omega] at get ⊢
  have pL : Transfer ((⟨77612967666542539053921,765023370224882524618752⟩ : Prog).at w) := pay (a:=2688365032027342863640743) (d:=26498949067796948044480512) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pN : Transfer ((⟨19403241916635634763473,191255842556220631154688⟩ : Prog).at w) := pay (a:=2688365032027342863640743) (d:=26498949067796948044480512) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pH : Transfer ((⟨165761289342508332920829,1633892686212712970059776⟩ : Prog).at w) := pay (a:=2688365032027342863640743) (d:=26498949067796948044480512) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pB : Transfer ((⟨170315194247441663598547,1678780077879318936551424⟩ : Prog).at w) := pay (a:=2688365032027342863640743) (d:=26498949067796948044480512) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pI : Transfer ((⟨478471217858382067283677,4716243620708978301861888⟩ : Prog).at w) := pay (a:=2688365032027342863640743) (d:=26498949067796948044480512) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pJ : Transfer ((⟨7476112779037219801299,73691306573577785966592⟩ : Prog).at w) := pay (a:=2688365032027342863640743) (d:=26498949067796948044480512) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pP : Transfer ((⟨75695641887751850488245,746124479057475082911744⟩ : Prog).at w) := pay (a:=2688365032027342863640743) (d:=26498949067796948044480512) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have e0 := shift_meet (xp ⟨2688365032027342863640743,26498949067796948044480512⟩) 46 (xp ⟨77612967666542539053921,765023370224882524618752⟩) 71 (by decide +kernel) w
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨77612967666542539053921,765023370224882524618752⟩) 73 (xp ⟨19403241916635634763473,191255842556220631154688⟩) 71 (by decide +kernel) w
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨19403241916635634763473,191255842556220631154688⟩) 69 (xp ⟨165761289342508332920829,1633892686212712970059776⟩) 61 (by decide +kernel) w
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨165761289342508332920829,1633892686212712970059776⟩) 61 (xp ⟨170315194247441663598547,1678780077879318936551424⟩) 23 (by decide +kernel) w
  rw [yp_at,xp_at] at e3
  have e4 := shift_meet (yp ⟨170315194247441663598547,1678780077879318936551424⟩) 23 (xp ⟨478471217858382067283677,4716243620708978301861888⟩) 34 (by decide +kernel) w
  rw [yp_at,xp_at] at e4
  have e5 := shift_meet (yp ⟨478471217858382067283677,4716243620708978301861888⟩) 34 (xp ⟨7476112779037219801299,73691306573577785966592⟩) 28 (by decide +kernel) w
  rw [yp_at,xp_at] at e5
  have e6 := shift_meet (yp ⟨7476112779037219801299,73691306573577785966592⟩) 28 (xp ⟨75695641887751850488245,746124479057475082911744⟩) 25 (by decide +kernel) w
  rw [yp_at,xp_at] at e6
  have e7 := shift_meet (yp ⟨75695641887751850488245,746124479057475082911744⟩) 25 (yp ⟨2688365032027342863640743,26498949067796948044480512⟩) 46 (by decide +kernel) w
  rw [yp_at,yp_at] at e7
  exact fun hx => (e7 (pP (e6 (pJ (e5 (pI (e4 (pB (e3 (pH (e2 (pN (e1 (pL (e0 hx)))))))))))))))

theorem payL (w : Nat) (ok : w%9≠5) (get : Get (234758636860958785448103+245360639516638407819264*w)) :
    Transfer ((⟨6777470423497860848481,7083549724304467820544⟩ : Prog).at w) := by
  dsimp [Prog.at]
  have cases9 : w=9*(w/9)+0 ∨ w=9*(w/9)+1 ∨ w=9*(w/9)+2 ∨ w=9*(w/9)+3 ∨ w=9*(w/9)+4 ∨ w=9*(w/9)+6 ∨ w=9*(w/9)+7 ∨ w=9*(w/9)+8 := by omega
  rcases cases9 with e|e|e|e|e|e|e|e
  · have eg : 234758636860958785448103+245360639516638407819264*w=234758636860958785448103+2208245755649745670373376*(w/9) := by omega
    rw [eg] at get
    have ep : 6777470423497860848481+7083549724304467820544*w=(⟨6777470423497860848481,63751947518740210384896⟩ : Prog).at (w/9) := by dsimp [Prog.at]; omega
    rw [ep]
    exact pay (a:=234758636860958785448103) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  · have eg : 234758636860958785448103+245360639516638407819264*w=480119276377597193267367+2208245755649745670373376*(w/9) := by omega
    rw [eg] at get
    have ep : 6777470423497860848481+7083549724304467820544*w=(⟨13861020147802328669025,63751947518740210384896⟩ : Prog).at (w/9) := by dsimp [Prog.at]; omega
    rw [ep]
    exact pay (a:=480119276377597193267367) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  · have eg : 234758636860958785448103+245360639516638407819264*w=725479915894235601086631+2208245755649745670373376*(w/9) := by omega
    rw [eg] at get
    have ep : 6777470423497860848481+7083549724304467820544*w=(⟨20944569872106796489569,63751947518740210384896⟩ : Prog).at (w/9) := by dsimp [Prog.at]; omega
    rw [ep]
    exact pay (a:=725479915894235601086631) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  · have eg : 234758636860958785448103+245360639516638407819264*w=970840555410874008905895+2208245755649745670373376*(w/9) := by omega
    rw [eg] at get
    have ep : 6777470423497860848481+7083549724304467820544*w=(⟨28028119596411264310113,63751947518740210384896⟩ : Prog).at (w/9) := by dsimp [Prog.at]; omega
    rw [ep]
    exact pay (a:=970840555410874008905895) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  · have eg : 234758636860958785448103+245360639516638407819264*w=1216201194927512416725159+2208245755649745670373376*(w/9) := by omega
    rw [eg] at get
    have ep : 6777470423497860848481+7083549724304467820544*w=(⟨35111669320715732130657,63751947518740210384896⟩ : Prog).at (w/9) := by dsimp [Prog.at]; omega
    rw [ep]
    exact pay (a:=1216201194927512416725159) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  · have eg : 234758636860958785448103+245360639516638407819264*w=1706922473960789232363687+2208245755649745670373376*(w/9) := by omega
    rw [eg] at get
    have ep : 6777470423497860848481+7083549724304467820544*w=(⟨49278768769324667771745,63751947518740210384896⟩ : Prog).at (w/9) := by dsimp [Prog.at]; omega
    rw [ep]
    exact pay (a:=1706922473960789232363687) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  · have eg : 234758636860958785448103+245360639516638407819264*w=1952283113477427640182951+2208245755649745670373376*(w/9) := by omega
    rw [eg] at get
    have ep : 6777470423497860848481+7083549724304467820544*w=(⟨56362318493629135592289,63751947518740210384896⟩ : Prog).at (w/9) := by dsimp [Prog.at]; omega
    rw [ep]
    exact pay (a:=1952283113477427640182951) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  · have eg : 234758636860958785448103+245360639516638407819264*w=2197643752994066048002215+2208245755649745670373376*(w/9) := by omega
    rw [eg] at get
    have ep : 6777470423497860848481+7083549724304467820544*w=(⟨63445868217933603412833,63751947518740210384896⟩ : Prog).at (w/9) := by dsimp [Prog.at]; omega
    rw [ep]
    exact pay (a:=2197643752994066048002215) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get

theorem routeXHPORT (w : Nat) (ok : w%9≠5) (get : Get (org (PortXHK17.mt w))) :
    Transfer (org (PortXHK17.mt w)) := by
  rw [show org (PortXHK17.mt w)=234758636860958785448103+245360639516638407819264*w by unfold org InputK17.org PortXHK17.mt; omega] at get ⊢
  have pL := payL w ok get
  have pN : Transfer ((⟨1694367605874465212113,1770887431076116955136⟩ : Prog).at w) := pay (a:=234758636860958785448103) (d:=245360639516638407819264) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pH : Transfer ((⟨14474929507997872730109,15128635983451046019072⟩ : Prog).at w) := pay (a:=234758636860958785448103) (d:=245360639516638407819264) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pB : Transfer ((⟨14872594443801021325267,15544259980364064227328⟩ : Prog).at w) := pay (a:=234758636860958785448103) (d:=245360639516638407819264) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pI : Transfer ((⟨41781993718661854148317,43668922413972021313536⟩ : Prog).at w) := pay (a:=234758636860958785448103) (d:=245360639516638407819264) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pJ : Transfer ((⟨652843651854091471059,682326912718312833024⟩ : Prog).at w) := pay (a:=234758636860958785448103) (d:=245360639516638407819264) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pP : Transfer ((⟨6610041975022676144565,6908559991272917434368⟩ : Prog).at w) := pay (a:=234758636860958785448103) (d:=245360639516638407819264) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have e0 := shift_meet (xp ⟨234758636860958785448103,245360639516638407819264⟩) 46 (xp ⟨6777470423497860848481,7083549724304467820544⟩) 71 (by decide +kernel) w
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨6777470423497860848481,7083549724304467820544⟩) 71 (xp ⟨1694367605874465212113,1770887431076116955136⟩) 69 (by decide +kernel) w
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨1694367605874465212113,1770887431076116955136⟩) 69 (xp ⟨14474929507997872730109,15128635983451046019072⟩) 61 (by decide +kernel) w
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨14474929507997872730109,15128635983451046019072⟩) 61 (xp ⟨14872594443801021325267,15544259980364064227328⟩) 23 (by decide +kernel) w
  rw [yp_at,xp_at] at e3
  have e4 := shift_meet (yp ⟨14872594443801021325267,15544259980364064227328⟩) 23 (xp ⟨41781993718661854148317,43668922413972021313536⟩) 34 (by decide +kernel) w
  rw [yp_at,xp_at] at e4
  have e5 := shift_meet (yp ⟨41781993718661854148317,43668922413972021313536⟩) 34 (xp ⟨652843651854091471059,682326912718312833024⟩) 28 (by decide +kernel) w
  rw [yp_at,xp_at] at e5
  have e6 := shift_meet (yp ⟨652843651854091471059,682326912718312833024⟩) 28 (xp ⟨6610041975022676144565,6908559991272917434368⟩) 25 (by decide +kernel) w
  rw [yp_at,xp_at] at e6
  have e7 := shift_meet (yp ⟨6610041975022676144565,6908559991272917434368⟩) 25 (yp ⟨234758636860958785448103,245360639516638407819264⟩) 46 (by decide +kernel) w
  rw [yp_at,yp_at] at e7
  exact fun hx => (e7 (pP (e6 (pJ (e5 (pI (e4 (pB (e3 (pH (e2 (pN (e1 (pL (e0 hx)))))))))))))))

theorem routeXH5 (w : Nat) (get : Get (org (FiveXHK17.ft w))) :
    Transfer (org (FiveXHK17.ft w)) := by
  rw [show org (FiveXHK17.ft w)=1461561834444150824544423+2208245755649745670373376*w by unfold org InputK17.org FiveXHK17.ft; omega] at get ⊢
  have pL : Transfer ((⟨31646414283765149963401,47813960639055157788672⟩ : Prog).at w) := pay (a:=1461561834444150824544423) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pN : Transfer ((⟨10548804761255049987793,15937986879685052596224⟩ : Prog).at w) := pay (a:=1461561834444150824544423) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pH : Transfer ((⟨90118109425253102825469,136157723851059414171648⟩ : Prog).at w) := pay (a:=1461561834444150824544423) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pB : Transfer ((⟨92593894345621342461907,139898339823276578045952⟩ : Prog).at w) := pay (a:=1461561834444150824544423) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pI : Transfer ((⟨260126605788521960715997,393020301725748191821824⟩ : Prog).at w) := pay (a:=1461561834444150824544423) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pJ : Transfer ((⟨4064478215445655636179,6140942214464815497216⟩ : Prog).at w) := pay (a:=1461561834444150824544423) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pP : Transfer ((⟨41152841931387263316405,62177039921456256909312⟩ : Prog).at w) := pay (a:=1461561834444150824544423) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have e0 := shift_meet (xp ⟨1461561834444150824544423,2208245755649745670373376⟩) 46 (xp ⟨31646414283765149963401,47813960639055157788672⟩) 69 (by decide +kernel) w
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨31646414283765149963401,47813960639055157788672⟩) 69 (xp ⟨10548804761255049987793,15937986879685052596224⟩) 69 (by decide +kernel) w
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨10548804761255049987793,15937986879685052596224⟩) 69 (xp ⟨90118109425253102825469,136157723851059414171648⟩) 61 (by decide +kernel) w
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨90118109425253102825469,136157723851059414171648⟩) 61 (xp ⟨92593894345621342461907,139898339823276578045952⟩) 23 (by decide +kernel) w
  rw [yp_at,xp_at] at e3
  have e4 := shift_meet (yp ⟨92593894345621342461907,139898339823276578045952⟩) 23 (xp ⟨260126605788521960715997,393020301725748191821824⟩) 34 (by decide +kernel) w
  rw [yp_at,xp_at] at e4
  have e5 := shift_meet (yp ⟨260126605788521960715997,393020301725748191821824⟩) 34 (xp ⟨4064478215445655636179,6140942214464815497216⟩) 28 (by decide +kernel) w
  rw [yp_at,xp_at] at e5
  have e6 := shift_meet (yp ⟨4064478215445655636179,6140942214464815497216⟩) 28 (xp ⟨41152841931387263316405,62177039921456256909312⟩) 25 (by decide +kernel) w
  rw [yp_at,xp_at] at e6
  have e7 := shift_meet (yp ⟨41152841931387263316405,62177039921456256909312⟩) 25 (yp ⟨1461561834444150824544423,2208245755649745670373376⟩) 46 (by decide +kernel) w
  rw [yp_at,yp_at] at e7
  exact fun hx => (e7 (pP (e6 (pJ (e5 (pI (e4 (pB (e3 (pH (e2 (pN (e1 (pL (e0 hx)))))))))))))))

theorem routeEARLY146 (w : Nat) (get : Get (org (Early146.mt w))) :
    Transfer (org (Early146.mt w)) := by
  rw [show org (Early146.mt w)=443769552004761873590439+736081918549915223457792*w by unfold org InputK17.org Early146.mt; omega] at get ⊢
  have pL : Transfer ((⟨68328561993766914129685,113336795588871485128704⟩ : Prog).at w) := pay (a:=443769552004761873590439) (d:=736081918549915223457792) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pN : Transfer ((⟨16660148796290832439357,27634239965091669737472⟩ : Prog).at w) := pay (a:=443769552004761873590439) (d:=736081918549915223457792) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pH : Transfer ((⟨27362286086493208227837,45385907950353138057216⟩ : Prog).at w) := pay (a:=443769552004761873590439) (d:=736081918549915223457792) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pB : Transfer ((⟨28114001093740779741139,46632779941092192681984⟩ : Prog).at w) := pay (a:=443769552004761873590439) (d:=736081918549915223457792) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pI : Transfer ((⟨78981446145378761193181,131006767241916063940608⟩ : Prog).at w) := pay (a:=443769552004761873590439) (d:=736081918549915223457792) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pJ : Transfer ((⟨1234085096021543143635,2046980738154938499072⟩ : Prog).at w) := pay (a:=443769552004761873590439) (d:=736081918549915223457792) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pP : Transfer ((⟨12495111597218124329397,20725679973818752303104⟩ : Prog).at w) := pay (a:=443769552004761873590439) (d:=736081918549915223457792) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have e0 := shift_meet (xp ⟨443769552004761873590439,736081918549915223457792⟩) 40 (xp ⟨68328561993766914129685,113336795588871485128704⟩) 69 (by decide +kernel) w
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨68328561993766914129685,113336795588871485128704⟩) 69 (xp ⟨16660148796290832439357,27634239965091669737472⟩) 21 (by decide +kernel) w
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨16660148796290832439357,27634239965091669737472⟩) 27 (xp ⟨27362286086493208227837,45385907950353138057216⟩) 61 (by decide +kernel) w
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨27362286086493208227837,45385907950353138057216⟩) 61 (xp ⟨28114001093740779741139,46632779941092192681984⟩) 23 (by decide +kernel) w
  rw [yp_at,xp_at] at e3
  have e4 := shift_meet (yp ⟨28114001093740779741139,46632779941092192681984⟩) 23 (xp ⟨78981446145378761193181,131006767241916063940608⟩) 34 (by decide +kernel) w
  rw [yp_at,xp_at] at e4
  have e5 := shift_meet (yp ⟨78981446145378761193181,131006767241916063940608⟩) 34 (xp ⟨1234085096021543143635,2046980738154938499072⟩) 28 (by decide +kernel) w
  rw [yp_at,xp_at] at e5
  have e6 := shift_meet (yp ⟨1234085096021543143635,2046980738154938499072⟩) 28 (xp ⟨12495111597218124329397,20725679973818752303104⟩) 25 (by decide +kernel) w
  rw [yp_at,xp_at] at e6
  have e7 := shift_meet (yp ⟨12495111597218124329397,20725679973818752303104⟩) 25 (yp ⟨443769552004761873590439,736081918549915223457792⟩) 46 (by decide +kernel) w
  rw [yp_at,yp_at] at e7
  exact fun hx => (e7 (pP (e6 (pJ (e5 (pI (e4 (pB (e3 (pH (e2 (pN (e1 (pL (e0 hx)))))))))))))))


theorem remaining_iff : GateK17Joint.Remaining0 ↔ Remaining0 := by
  constructor
  · intro prev i live out
    exact prev i live (fun h => out (.inl h))
  · intro rem i live out
    by_cases h : Extra i
    · rcases h with (⟨n,rfl⟩|⟨n,rfl⟩|⟨n,rfl,g⟩|⟨n,rfl⟩)|⟨n,rfl⟩
      · exact routeV16 n (fun j lj oj _ => rem j lj oj)
      · exact routeXH n (fun j lj oj _ => rem j lj oj)
      · exact routeXHPORT n g (fun j lj oj _ => rem j lj oj)
      · exact routeXH5 n (fun j lj oj _ => rem j lj oj)
      · exact routeEARLY146 n (fun j lj oj _ => rem j lj oj)
    · exact rem i live (fun e => e.elim out h)

theorem restore (rem : Remaining0) : GateK17Joint.Remaining0 :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  GateK17Joint.convergence_iff_remaining.trans remaining_iff

private theorem first_iff (i : Nat) :
    FiveXHK17.Candidate i ↔ JointK17.Candidate i ∨ First i := by
  simp only [FiveXHK17.Candidate, PortXHK17.Candidate, XHK17.Candidate,
    V16K17.Candidate, First, or_assoc]

private theorem old_iff (i : Nat) :
    GateK17Joint.Candidate i ↔ JointK17.Candidate i ∨ Delta i := by
  simp only [GateK17Joint.Candidate, Gate92V7OnMature.Candidate, JointK17.Candidate]
  constructor
  · rintro ((m|d)|e)
    · exact .inl (.inl m)
    · exact .inr d
    · exact .inl (.inr e)
  · rintro ((m|e)|d)
    · exact .inl (.inl m)
    · exact .inr e
    · exact .inl (.inr d)

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬GateK17Joint.Candidate i ∧ Candidate i) ↔
      (LiveNow i ∧ ¬JointK17.Candidate i ∧ FiveXHK17.Candidate i) ∨
      (∃ n, i=org (Early146.mt n) ∧ ¬InputK17.Guard (Early146.mt n)) := by
  constructor
  · rintro ⟨live,out,old|(f|e)⟩
    · exact (out old).elim
    · exact .inl ⟨live,fun h => out ((old_iff i).mpr (.inl h)),(first_iff i).mpr (.inr f)⟩
    · exact .inr ((Early146.exact_delta i).mp ⟨live,out,.inr e⟩)
  · rintro (⟨live,old,f⟩|e)
    · rcases (first_iff i).mp f with j|f
      · exact (old j).elim
      · refine ⟨live,?_,.inr (.inl f)⟩
        intro h
        exact ((old_iff i).mp h).elim old (fun d => delta_not167 i d (first_phase f))
    · obtain ⟨live,old,c⟩ := (Early146.exact_delta i).mpr e
      exact ⟨live,old,c.elim (fun h => (old h).elim) (fun h => .inr (.inr h))⟩

end K17FirstTwo
