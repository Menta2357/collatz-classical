import PortXHK17
namespace FiveXHK17
def ft (u : Nat) := 482+729*u
open PartitionK17 Phase85Unweighted CentralBridge
open CollatzResidualBase0Rank0P53K17J22Mature (Cut Remaining0)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open GapSkewFast103 Frontier2047HostPartition
open P53Balance (NewDown weights522)
set_option maxHeartbeats 24000000
set_option maxRecDepth 16384


def Extra (i : Nat) := ∃ n, i=org (ft n)
def Candidate (i : Nat) := PortXHK17.Candidate i ∨ Extra i
theorem phase {i : Nat} (h : Extra i) : i%2048=167 := by
  obtain ⟨n,rfl⟩ := h
  unfold org InputK17.org
  omega
def Get (a : Nat) := ∀ j, LiveNow j → ¬ Candidate j → NewDown a j → Transfer j
theorem pay {a d w : Nat} {p : Prog}
    (ok : Var167.checkLeaf (999999,999999) p)
    (price : AutoRank.check weights522 ⟨a,d,p.a,p.d⟩ = true)
    (off : p.at w%2048≠167 ∧ p.at w%2048≠1021)
    (get : Get (a+d*w)) : Transfer (p.at w) := by
  apply Var167.port ok
  rintro i live old rfl _
  apply get _ live
  · rintro (((((((c|j)|j|j)|e)|f)|g)|h)|u)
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
    · exact off.1 (JointK17.phase e)
    · exact off.1 (V16K17.phase f)
    · exact off.1 (XHK17.phase g)
    · exact off.1 (PortXHK17.phase h)
    · exact off.1 (phase u)
  · exact AutoRank.sound weights522 ⟨a,d,p.a,p.d⟩ price w




theorem route (w : Nat) (get : Get (org (ft w))) :
    Transfer (org (ft w)) := by
  rw [show org (ft w)=1461561834444150824544423+2208245755649745670373376*w by unfold org InputK17.org ft; omega] at get ⊢
  have pL : Transfer ((⟨31646414283765149963401,47813960639055157788672⟩ : Prog).at w) := pay (a:=1461561834444150824544423) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pN : Transfer ((⟨10548804761255049987793,15937986879685052596224⟩ : Prog).at w) := pay (a:=1461561834444150824544423) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pH : Transfer ((⟨90118109425253102825469,136157723851059414171648⟩ : Prog).at w) := pay (a:=1461561834444150824544423) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pB : Transfer ((⟨92593894345621342461907,139898339823276578045952⟩ : Prog).at w) := pay (a:=1461561834444150824544423) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pI : Transfer ((⟨260126605788521960715997,393020301725748191821824⟩ : Prog).at w) := pay (a:=1461561834444150824544423) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pJ : Transfer ((⟨4064478215445655636179,6140942214464815497216⟩ : Prog).at w) := pay (a:=1461561834444150824544423) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pP : Transfer ((⟨41152841931387263316405,62177039921456256909312⟩ : Prog).at w) := pay (a:=1461561834444150824544423) (d:=2208245755649745670373376) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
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

theorem active_iff : Remaining0 ↔ Rest Candidate := by
  rw [PortXHK17.active_iff]
  constructor
  · intro prev i live out
    exact prev i live (fun h => out (.inl h))
  · intro rem i live out
    by_cases h : Extra i
    · obtain ⟨n,rfl⟩ := h
      exact route n (fun j lj oj _ => rem j lj oj)
    · exact rem i live (fun e => e.elim out h)

theorem outside (u : Nat) :
    ¬PortXHK17.Candidate (org (ft u)) ↔ ¬InputK17.Guard (ft u) := by
  have e : ft u = PortXHK17.mt (5+9*u) := by unfold ft PortXHK17.mt; omega
  rw [e, PortXHK17.remaining]
  exact ⟨fun h => h.1,fun h => ⟨h,by omega⟩⟩
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬PortXHK17.Candidate i ∧ Candidate i) ↔
    ∃ u, i=org (ft u) ∧ ¬InputK17.Guard (ft u) := by
  constructor
  · rintro ⟨_,out,old|⟨u,rfl⟩⟩
    · exact (out old).elim
    · exact ⟨u,rfl,(outside u).mp out⟩
  · rintro ⟨u,rfl,no⟩
    exact ⟨LPortK17.fresh _,(outside u).mpr no,.inr ⟨u,rfl⟩⟩
theorem full (m : Nat) : Candidate (org (PortXHK17.mt m)) := by
  by_cases c : PortXHK17.Candidate (org (PortXHK17.mt m))
  · exact .inl c
  have h := ((PortXHK17.remaining m).mp c).2
  exact .inr ⟨m/9,congrArg org (by unfold ft PortXHK17.mt; omega)⟩
theorem holdout (s : Nat) :
    LiveNow (org (PortXHK17.mt (14+108*s))) ∧
    ¬PortXHK17.Candidate (org (PortXHK17.mt (14+108*s))) ∧
    Candidate (org (PortXHK17.mt (14+108*s))) :=
  ⟨(PortXHK17.holdout s).1,(PortXHK17.holdout s).2,full _⟩
end FiveXHK17
