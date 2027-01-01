import GateK17Joint
import LBridge5
namespace K17T641
open PartitionK17 Phase85Unweighted CentralBridge
open CollatzResidualBase0Rank0P53K17J22Mature (Cut)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open GapSkewFast103 Frontier2047HostPartition
open P53Balance (NewDown weights522)
open RebaseJointLast22GuardNo1873 (Delta)
open JointGate92V7Last22Guard (AvoidGate gateRows)
set_option maxHeartbeats 0
set_option maxRecDepth 32768


def mt (m : Nat) := 641+729*m
def Extra (i : Nat) := ∃ m, i=org (mt m)
def Candidate (i : Nat) := GateK17Joint.Candidate i ∨ Extra i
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
  · rintro (((((c|j)|j|j)|delta)|e)|⟨u,e⟩)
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
    · apply off.1
      unfold org InputK17.org at e
      omega
  · exact AutoRank.sound weights522 ⟨a,d,p.a,p.d⟩ price w


theorem route (w : Nat) (get : Get (org (mt w))) : Transfer (org (mt w)) := by
  rw [show org (mt w)=1943195682384218810263719+2208245755649745670373376*w by unfold org InputK17.org mt; omega] at get ⊢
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

theorem active_iff : GateK17Joint.Remaining0 ↔ Rest Candidate := by
  unfold GateK17Joint.Remaining0
  constructor
  · intro prev i live out
    exact prev i live (fun h => out (.inl h))
  · intro rem i live out
    by_cases h : Extra i
    · obtain ⟨n,rfl⟩ := h
      exact route n (fun j lj oj _ => rem j lj oj)
    · exact rem i live (fun e => e.elim out h)
theorem mtOld (n : Nat) (no : ¬InputK17.Guard (mt n)) : ¬Cut (org (mt n)) := by
  intro hh
  have h := (prior _).mp hh
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = mt n := by unfold org InputK17.org LTwoK17.org at e; omega
    subst t
    obtain ⟨w,d⟩ := g
    unfold mt at d
    omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = mt n := by unfold org InputK17.org PrefixK17.org at e; omega
    subst t
    obtain ⟨w,d,b⟩ := g.2
    have bad := (PrefixK17.domain_iff w).mp b.1
    unfold mt at d
    omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = mt n := by unfold org InputK17.org PortK17.org at e; omega
    subst t
    obtain ⟨w,d⟩ := g
    unfold mt at d
    omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = mt n := by unfold org InputK17.org FreeK17.org at e; omega
    subst t
    obtain ⟨w,d⟩ := g
    unfold mt at d
    omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = mt n := by unfold org InputK17.org SwitchK17.org at e; omega
    subst t
    obtain ⟨w,d,b⟩ := g.2
    unfold SwitchK17.Domain at b
    unfold mt at d
    rcases b with ⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩ <;> omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = mt n := by unfold org InputK17.org XC17.org at e; omega
    subst t
    obtain ⟨w,d,b⟩ := g.2
    unfold XC17.Domain at b
    unfold mt at d
    rcases b with ⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩ <;> omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = mt n := by unfold org InputK17.org LeftK17.org at e; omega
    subst t
    obtain ⟨w,d,b⟩ := g.2
    unfold LeftK17.Domain at b
    unfold mt at d
    rcases b with ⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩ <;> omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = mt n := by unfold org InputK17.org SwapK17.org at e; omega
    subst t
    obtain ⟨w,d,b⟩ := g.2
    unfold SwapK17.Domain at b
    unfold mt at d
    rcases b with ⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩ <;> omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = mt n := by unfold org InputK17.org ForwardK17.org at e; omega
    subst t
    rcases g.2 with ⟨w,d⟩|⟨w,d⟩ <;> unfold mt at d <;> omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = mt n := by unfold org InputK17.org  at e; omega
    subst t
    exact no g
  exact oldHeight (mt n) h



theorem fresh (n : Nat) (no : ¬InputK17.Guard (mt n)) :
    LiveNow (org (mt n)) ∧ ¬ GateK17Joint.Candidate (org (mt n)) := by
  refine ⟨LPortK17.fresh _,?_⟩
  rintro ((old|d)|⟨_,e,s,rfl⟩|⟨_,e,s,rfl⟩)
  · exact mtOld n no old
  · apply delta_not167 _ d
    unfold org InputK17.org
    omega
  · unfold org InputK17.org mt LNewK17.org at e
    omega
  · unfold org InputK17.org mt LPortK17.org at e
    omega
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬GateK17Joint.Candidate i ∧ Candidate i) ↔
    ∃ n, i=org (mt n) ∧ ¬InputK17.Guard (mt n) := by
  constructor
  · rintro ⟨_,out,old|⟨n,rfl⟩⟩
    · exact (out old).elim
    · exact ⟨n,rfl,fun g => out (.inl (.inl (ofInput g)))⟩
  · rintro ⟨n,rfl,no⟩
    exact ⟨(fresh n no).1,(fresh n no).2,.inr ⟨n,rfl⟩⟩
theorem holdout (s : Nat) :
    LiveNow (org (mt (1+16*s))) ∧ ¬GateK17Joint.Candidate (org (mt (1+16*s))) ∧
    Candidate (org (mt (1+16*s))) := by
  apply (exact_delta _).mpr
  refine ⟨1+16*s,rfl,?_⟩
  rintro ⟨h,m,e,hg⟩
  have h16 : (InputK17.mid.at (mt (1+16*s))+1)%16=4 := by
    dsimp [InputK17.mid,Prog.at,mt]
    omega
  cases h with
  | zero =>
      simp only [Nat.pow_zero,Nat.one_mul] at e hg
      omega
  | succ h =>
      cases h with
      | zero =>
          change InputK17.mid.at (mt (1+16*s))+1=2*m at e
          change (3*m)%4=3 at hg
          omega
      | succ h =>
          cases h with
          | zero =>
              change InputK17.mid.at (mt (1+16*s))+1=4*m at e
              change (9*m)%4=3 at hg
              omega
          | succ k =>
              have hp : (2:Nat)^(k+3)*m=8*((2:Nat)^k*m) := by
                rw [show k+3=3+k by omega, Nat.pow_add, show (2:Nat)^3=8 by decide]
                ac_rfl
              change InputK17.mid.at (mt (1+16*s))+1=(2:Nat)^(k+3)*m at e
              rw [hp] at e
              omega

#print axioms route
#print axioms fresh
#print axioms exact_delta
#print axioms active_iff
#print axioms holdout
end K17T641
