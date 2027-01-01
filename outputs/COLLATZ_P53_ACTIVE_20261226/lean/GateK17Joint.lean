import Gate92V7Complete
import JointK17

namespace GateK17Joint
open PartitionK17 Phase85Unweighted CentralBridge
open CollatzResidualBase0Rank0P53K17J22Mature (Cut)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open GapSkewFast103 Frontier2047HostPartition
open P53Balance (NewDown weights522)
open RebaseJointLast22GuardNo1873 (Delta)
open JointGate92V7Last22Guard (AvoidGate gateRows)
set_option maxHeartbeats 0
set_option maxRecDepth 32768

def Candidate (i : Nat) : Prop := Gate92V7OnMature.Candidate i ∨ JointK17.Extra i
def Remaining0 := Rest Candidate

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
  · rintro ((((c|j)|j|j)|delta)|e)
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
  · exact AutoRank.sound weights522 ⟨a,d,p.a,p.d⟩ price w

theorem routeNew (w : Nat) (get : Get (org (20351+26244*w))) :
    Transfer (org (20351+26244*w)) := by
  rw [show org (20351+26244*w)=61647617964766231379617959+79496847203390844133441536*w by unfold org InputK17.org; omega] at get ⊢
  have pL : Transfer ((⟨65917175223983588167551,85002596691653613846528⟩ : Prog).at w) := pay (a:=61647617964766231379617959) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pN : Transfer ((⟨125139637339281343161835,161372117156811157536768⟩ : Prog).at w) := pay (a:=61647617964766231379617959) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pT : Transfer ((⟨7216182075436742219104869,9305529439445841837293568⟩ : Prog).at w) := pay (a:=61647617964766231379617959) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pR : Transfer ((⟨4566490219612313435527275,5888655348399321787662336⟩ : Prog).at w) := pay (a:=61647617964766231379617959) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pH : Transfer ((⟨3801116484180670798540797,4901678058638138910179328⟩ : Prog).at w) := pay (a:=61647617964766231379617959) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pB : Transfer ((⟨3905543296195665689780179,5036340233637956809654272⟩ : Prog).at w) := pay (a:=61647617964766231379617959) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pI : Transfer ((⟨10971951537186177411069661,14148730862126934905585664⟩ : Prog).at w) := pay (a:=61647617964766231379617959) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pJ : Transfer ((⟨171436742768534022047955,221073919720733357899776⟩ : Prog).at w) := pay (a:=61647617964766231379617959) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pP : Transfer ((⟨1735797020531406973235637,2238373437172425248735232⟩ : Prog).at w) := pay (a:=61647617964766231379617959) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have e0 := shift_meet (xp ⟨61647617964766231379617959,79496847203390844133441536⟩) 46 (xp ⟨65917175223983588167551,85002596691653613846528⟩) 71 (by decide +kernel) w
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨65917175223983588167551,85002596691653613846528⟩) 73 (xp ⟨125139637339281343161835,161372117156811157536768⟩) 66 (by decide +kernel) w
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨125139637339281343161835,161372117156811157536768⟩) 64 (xp ⟨7216182075436742219104869,9305529439445841837293568⟩) 54 (by decide +kernel) w
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨7216182075436742219104869,9305529439445841837293568⟩) 54 (xp ⟨4566490219612313435527275,5888655348399321787662336⟩) 47 (by decide +kernel) w
  rw [yp_at,xp_at] at e3
  have e4 := shift_meet (yp ⟨4566490219612313435527275,5888655348399321787662336⟩) 47 (xp ⟨3801116484180670798540797,4901678058638138910179328⟩) 61 (by decide +kernel) w
  rw [yp_at,xp_at] at e4
  have e5 := shift_meet (yp ⟨3801116484180670798540797,4901678058638138910179328⟩) 61 (xp ⟨3905543296195665689780179,5036340233637956809654272⟩) 23 (by decide +kernel) w
  rw [yp_at,xp_at] at e5
  have e6 := shift_meet (yp ⟨3905543296195665689780179,5036340233637956809654272⟩) 23 (xp ⟨10971951537186177411069661,14148730862126934905585664⟩) 34 (by decide +kernel) w
  rw [yp_at,xp_at] at e6
  have e7 := shift_meet (yp ⟨10971951537186177411069661,14148730862126934905585664⟩) 34 (xp ⟨171436742768534022047955,221073919720733357899776⟩) 28 (by decide +kernel) w
  rw [yp_at,xp_at] at e7
  have e8 := shift_meet (yp ⟨171436742768534022047955,221073919720733357899776⟩) 28 (xp ⟨1735797020531406973235637,2238373437172425248735232⟩) 25 (by decide +kernel) w
  rw [yp_at,xp_at] at e8
  have e9 := shift_meet (yp ⟨1735797020531406973235637,2238373437172425248735232⟩) 25 (yp ⟨61647617964766231379617959,79496847203390844133441536⟩) 46 (by decide +kernel) w
  rw [yp_at,yp_at] at e9
  exact fun hx => (e9 (pP (e8 (pJ (e7 (pI (e6 (pB (e5 (pH (e4 (pR (e3 (pT (e2 (pN (e1 (pL (e0 hx)))))))))))))))))))

theorem routePort (w : Nat) (get : Get (org (13790+26244*w))) :
    Transfer (org (13790+26244*w)) := by
  rw [show org (13790+26244*w)=41773406163918520346257575+79496847203390844133441536*w by unfold org InputK17.org; omega] at get ⊢
  have pL : Transfer ((⟨44666526051070184705919,85002596691653613846528⟩ : Prog).at w) := pay (a:=41773406163918520346257575) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pN : Transfer ((⟨84796608050078553777643,161372117156811157536768⟩ : Prog).at w) := pay (a:=41773406163918520346257575) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pT : Transfer ((⟨4889799715575281759781477,9305529439445841837293568⟩ : Prog).at w) := pay (a:=41773406163918520346257575) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pR : Transfer ((⟨3094326382512482988611691,5888655348399321787662336⟩ : Prog).at w) := pay (a:=41773406163918520346257575) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pH : Transfer ((⟨2575696969521136070995965,4901678058638138910179328⟩ : Prog).at w) := pay (a:=41773406163918520346257575) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pB : Transfer ((⟨2646458237786176487366611,5036340233637956809654272⟩ : Prog).at w) := pay (a:=41773406163918520346257575) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pI : Transfer ((⟨7434768821654443684673245,14148730862126934905585664⟩ : Prog).at w) := pay (a:=41773406163918520346257575) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pJ : Transfer ((⟨116168262838350682573011,221073919720733357899776⟩ : Prog).at w) := pay (a:=41773406163918520346257575) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pP : Transfer ((⟨1176203661238300661051829,2238373437172425248735232⟩ : Prog).at w) := pay (a:=41773406163918520346257575) (d:=79496847203390844133441536) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have e0 := shift_meet (xp ⟨41773406163918520346257575,79496847203390844133441536⟩) 46 (xp ⟨44666526051070184705919,85002596691653613846528⟩) 71 (by decide +kernel) w
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨44666526051070184705919,85002596691653613846528⟩) 71 (xp ⟨84796608050078553777643,161372117156811157536768⟩) 64 (by decide +kernel) w
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨84796608050078553777643,161372117156811157536768⟩) 64 (xp ⟨4889799715575281759781477,9305529439445841837293568⟩) 54 (by decide +kernel) w
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨4889799715575281759781477,9305529439445841837293568⟩) 54 (xp ⟨3094326382512482988611691,5888655348399321787662336⟩) 47 (by decide +kernel) w
  rw [yp_at,xp_at] at e3
  have e4 := shift_meet (yp ⟨3094326382512482988611691,5888655348399321787662336⟩) 47 (xp ⟨2575696969521136070995965,4901678058638138910179328⟩) 61 (by decide +kernel) w
  rw [yp_at,xp_at] at e4
  have e5 := shift_meet (yp ⟨2575696969521136070995965,4901678058638138910179328⟩) 61 (xp ⟨2646458237786176487366611,5036340233637956809654272⟩) 23 (by decide +kernel) w
  rw [yp_at,xp_at] at e5
  have e6 := shift_meet (yp ⟨2646458237786176487366611,5036340233637956809654272⟩) 23 (xp ⟨7434768821654443684673245,14148730862126934905585664⟩) 34 (by decide +kernel) w
  rw [yp_at,xp_at] at e6
  have e7 := shift_meet (yp ⟨7434768821654443684673245,14148730862126934905585664⟩) 34 (xp ⟨116168262838350682573011,221073919720733357899776⟩) 28 (by decide +kernel) w
  rw [yp_at,xp_at] at e7
  have e8 := shift_meet (yp ⟨116168262838350682573011,221073919720733357899776⟩) 28 (xp ⟨1176203661238300661051829,2238373437172425248735232⟩) 25 (by decide +kernel) w
  rw [yp_at,xp_at] at e8
  have e9 := shift_meet (yp ⟨1176203661238300661051829,2238373437172425248735232⟩) 25 (yp ⟨41773406163918520346257575,79496847203390844133441536⟩) 46 (by decide +kernel) w
  rw [yp_at,yp_at] at e9
  exact fun hx => (e9 (pP (e8 (pJ (e7 (pI (e6 (pB (e5 (pH (e4 (pR (e3 (pT (e2 (pN (e1 (pL (e0 hx)))))))))))))))))))

theorem remaining_iff : Gate92V7OnMature.RemainingCandidate ↔ Remaining0 := by
  constructor
  · intro prev i live out
    exact prev i live (fun h => out (.inl h))
  · intro rem i live out
    by_cases h : JointK17.Extra i
    · rcases h with ⟨t,rfl,u,rfl⟩|⟨t,rfl,u,rfl⟩
      · exact routeNew u (fun j lj oj _ => rem j lj oj)
      · exact routePort u (fun j lj oj _ => rem j lj oj)
    · exact rem i live (fun e => e.elim out h)

theorem restore (rem : Remaining0) : Gate92V7OnMature.RemainingCandidate :=
  remaining_iff.mpr rem

theorem convergence_iff_remaining :
    (∀ n : Nat, 0 < n → Converges n) ↔ Remaining0 :=
  Gate92V7Complete.convergence_iff_remaining.trans remaining_iff

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Gate92V7OnMature.Candidate i ∧ Candidate i) ↔
      ∃ q, i=org (qt q) ∧ q%8≠0 ∧ ¬InputK17.Guard (qt q) := by
  constructor
  · rintro ⟨live,out,prior|extra⟩
    · exact (out prior).elim
    · exact (JointK17.exact_delta i).mp ⟨live,fun old => out (.inl old),.inr extra⟩
  · intro param
    obtain ⟨live,out,old|extra⟩ := (JointK17.exact_delta i).mpr param
    · exact (out old).elim
    · exact ⟨live,fun z => z.elim out (fun d => delta_not167 i d (JointK17.phase extra)),.inr extra⟩

end GateK17Joint
