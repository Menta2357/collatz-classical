import K17T641
import K17FirstTwo
namespace K17T641Current
open PartitionK17 Phase85Unweighted CentralBridge
open CollatzResidualBase0Rank0P53K17J22Mature (Cut)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open GapSkewFast103 Frontier2047HostPartition
open P53Balance (NewDown weights522)
open RebaseJointLast22GuardNo1873 (Delta)
open JointGate92V7Last22Guard (AvoidGate gateRows)
set_option maxHeartbeats 0
set_option maxRecDepth 32768


abbrev org := PartitionK17.org
abbrev mt := K17T641.mt
def Extra := K17T641.Extra
def Candidate (i : Nat) := K17FirstTwo.Candidate i ∨ Extra i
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

private theorem prior_extra_phase {i : Nat} (h : K17FirstTwo.Extra i) : i%2048=167 := by
  rcases h with (v|x|p|f)|⟨n,rfl⟩
  · exact V16K17.phase v
  · exact XHK17.phase x
  · exact PortXHK17.phase p
  · exact FiveXHK17.phase f
  · dsimp [PartitionK17.org,InputK17.org,Early146.mt]
    omega

private theorem new_extra_phase {i : Nat} (h : Extra i) : i%2048=167 := by
  obtain ⟨n,rfl⟩ := h
  dsimp [org,mt,PartitionK17.org,InputK17.org,K17T641.mt]
  omega

def Get (a : Nat) := ∀ j, LiveNow j → ¬Candidate j → NewDown a j → Transfer j

theorem pay {a d w : Nat} {p : Prog}
    (ok : Var167.checkLeaf (999999,999999) p)
    (price : AutoRank.check weights522 ⟨a,d,p.a,p.d⟩ = true)
    (off : p.at w%2048≠167 ∧ p.at w%2048≠1021)
    (gate : AvoidGate p.a p.d) (get : Get (a+d*w)) : Transfer (p.at w) := by
  apply Var167.port ok
  rintro i live old rfl _
  apply get _ live
  · rintro ((prior|priorExtra)|newExtra)
    · rcases prior with ((((c|j)|j|j)|delta)|e)
      · rcases LTwoK17.splitAll c with x|y
        · exact old x
        · exact off.1 (LTwoK17.phaseAll y)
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
    · exact off.1 (prior_extra_phase priorExtra)
    · exact off.1 (new_extra_phase newExtra)
  · exact AutoRank.sound weights522 ⟨a,d,p.a,p.d⟩ price w

theorem route (w : Nat) (get : Get (org (mt w))) : Transfer (org (mt w)) := by
  rw [show org (mt w)=1943195682384218810263719+2208245755649745670373376*w by unfold org PartitionK17.org InputK17.org mt K17T641.mt; omega] at get ⊢
  have pL : Transfer ((⟨37399976533424251683241,42501298345826806923264⟩ : Prog).at w) := pay (a:=1943195682384218810263719) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pN : Transfer ((⟨106502276925258904206885,121029087867608368152576⟩ : Prog).at w) := pay (a:=1943195682384218810263719) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pH : Transfer ((⟨119815061540916267233277,136157723851059414171648⟩ : Prog).at w) := pay (a:=1943195682384218810263719) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pB : Transfer ((⟨123106700973743394463699,139898339823276578045952⟩ : Prog).at w) := pay (a:=1943195682384218810263719) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pI : Transfer ((⟨345847083119652224775901,393020301725748191821824⟩ : Prog).at w) := pay (a:=1943195682384218810263719) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pJ : Transfer ((⟨5403860673744566012115,6140942214464815497216⟩ : Prog).at w) := pay (a:=1943195682384218810263719) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have pP : Transfer ((⟨54714089321663730872757,62177039921456256909312⟩ : Prog).at w) := pay (a:=1943195682384218810263719) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) (by decide +kernel) get
  have e0 := shift_meet (xp ⟨1943195682384218810263719,2208245755649745670373376⟩) 40 (xp ⟨37399976533424251683241,42501298345826806923264⟩) 66 (by decide +kernel) w
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨37399976533424251683241,42501298345826806923264⟩) 66 (xp ⟨106502276925258904206885,121029087867608368152576⟩) 58 (by decide +kernel) w
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨106502276925258904206885,121029087867608368152576⟩) 64 (xp ⟨119815061540916267233277,136157723851059414171648⟩) 61 (by decide +kernel) w
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨119815061540916267233277,136157723851059414171648⟩) 61 (xp ⟨123106700973743394463699,139898339823276578045952⟩) 23 (by decide +kernel) w
  rw [yp_at,xp_at] at e3
  have e4 := shift_meet (yp ⟨123106700973743394463699,139898339823276578045952⟩) 23 (xp ⟨345847083119652224775901,393020301725748191821824⟩) 34 (by decide +kernel) w
  rw [yp_at,xp_at] at e4
  have e5 := shift_meet (yp ⟨345847083119652224775901,393020301725748191821824⟩) 34 (xp ⟨5403860673744566012115,6140942214464815497216⟩) 28 (by decide +kernel) w
  rw [yp_at,xp_at] at e5
  have e6 := shift_meet (yp ⟨5403860673744566012115,6140942214464815497216⟩) 28 (xp ⟨54714089321663730872757,62177039921456256909312⟩) 25 (by decide +kernel) w
  rw [yp_at,xp_at] at e6
  have e7 := shift_meet (yp ⟨54714089321663730872757,62177039921456256909312⟩) 25 (yp ⟨1943195682384218810263719,2208245755649745670373376⟩) 46 (by decide +kernel) w
  rw [yp_at,yp_at] at e7
  exact fun hx => e7 (pP (e6 (pJ (e5 (pI (e4 (pB (e3 (pH (e2 (pN (e1 (pL (e0 (hx)))))))))))))))

theorem active_iff : K17FirstTwo.Remaining0 ↔ Rest Candidate := by
  unfold K17FirstTwo.Remaining0
  constructor
  · intro prev i live out
    exact prev i live (fun h => out (.inl h))
  · intro rem i live out
    by_cases h : Extra i
    · obtain ⟨n,rfl⟩ := h
      exact route n (fun j lj oj _ => rem j lj oj)
    · exact rem i live (fun e => e.elim out h)

theorem fresh (n : Nat) (no : ¬InputK17.Guard (mt n)) :
    LiveNow (org (mt n)) ∧ ¬K17FirstTwo.Candidate (org (mt n)) := by
  have old := K17T641.fresh n no
  refine ⟨old.1,?_⟩
  rintro (prior|extra)
  · exact old.2 prior
  · rcases extra with (v|x|p|f)|e
    · obtain ⟨u,eq⟩ := v
      dsimp [org,mt,PartitionK17.org,InputK17.org,K17T641.mt,PartitionK17.vt] at eq
      omega
    · obtain ⟨u,eq⟩ := x
      dsimp [org,mt,PartitionK17.org,InputK17.org,K17T641.mt,XHK17.ht] at eq
      omega
    · obtain ⟨u,eq,_⟩ := p
      dsimp [org,mt,PartitionK17.org,InputK17.org,K17T641.mt,PortXHK17.mt] at eq
      omega
    · obtain ⟨u,eq⟩ := f
      dsimp [org,mt,PartitionK17.org,InputK17.org,K17T641.mt,FiveXHK17.ft] at eq
      omega
    · obtain ⟨u,eq⟩ := e
      dsimp [org,mt,PartitionK17.org,InputK17.org,K17T641.mt,Early146.mt] at eq
      omega

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬K17FirstTwo.Candidate i ∧ Candidate i) ↔
    ∃ n, i=org (mt n) ∧ ¬InputK17.Guard (mt n) := by
  constructor
  · rintro ⟨_,out,old|⟨n,rfl⟩⟩
    · exact (out old).elim
    · exact ⟨n,rfl,fun g => out (.inl (.inl (.inl (ofInput g))))⟩
  · rintro ⟨n,rfl,no⟩
    exact ⟨(fresh n no).1,(fresh n no).2,.inr ⟨n,rfl⟩⟩

theorem holdout (s : Nat) :
    LiveNow (org (mt (1+16*s))) ∧ ¬K17FirstTwo.Candidate (org (mt (1+16*s))) ∧
    Candidate (org (mt (1+16*s))) := by
  apply (exact_delta _).mpr
  refine ⟨1+16*s,rfl,?_⟩
  intro g
  exact (K17T641.holdout s).2.1 (.inl (.inl (ofInput g)))

#print axioms route
#print axioms active_iff
#print axioms fresh
#print axioms exact_delta
#print axioms holdout
end K17T641Current
