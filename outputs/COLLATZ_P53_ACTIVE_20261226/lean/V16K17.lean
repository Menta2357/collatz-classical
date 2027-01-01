import JointK17
namespace V16K17
open PartitionK17 Phase85Unweighted CentralBridge
open CollatzResidualBase0Rank0P53K17J22Mature (Cut Remaining0)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open GapSkewFast103 Frontier2047HostPartition
open P53Balance (NewDown weights522)
set_option maxHeartbeats 24000000
set_option maxRecDepth 16384


def Extra (i : Nat) := ∃ n, i=org (vt n)
def Candidate (i : Nat) := JointK17.Candidate i ∨ Extra i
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
  · rintro ((((c|j)|j|j)|e)|f)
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
    · exact off.1 (phase f)
  · exact AutoRank.sound weights522 ⟨a,d,p.a,p.d⟩ price w


theorem route (w : Nat) (get : Get (org (vt w))) :
    Transfer (org (vt w)) := by
  rw [show org (vt w)=3987867678356205542090919+6624737266949237011120128*w by unfold org InputK17.org vt; omega] at get ⊢
  have pL : Transfer ((⟨25584343519112653932457,42501298345826806923264⟩ : Prog).at w) := pay (a:=3987867678356205542090919) (d:=6624737266949237011120128) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pN : Transfer ((⟨218566247173044430274085,363087263602825104457728⟩ : Prog).at w) := pay (a:=3987867678356205542090919) (d:=6624737266949237011120128) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pH : Transfer ((⟨245887028069674984058877,408473171553178242514944⟩ : Prog).at w) := pay (a:=3987867678356205542090919) (d:=6624737266949237011120128) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pB : Transfer ((⟨252642200810110596358099,419695019469829734137856⟩ : Prog).at w) := pay (a:=3987867678356205542090919) (d:=6624737266949237011120128) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pI : Transfer ((⟨709754769902752402388701,1179060905177244575465472⟩ : Prog).at w) := pay (a:=3987867678356205542090919) (d:=6624737266949237011120128) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pJ : Transfer ((⟨11089918279730506287315,18422826643394446491648⟩ : Prog).at w) := pay (a:=3987867678356205542090919) (d:=6624737266949237011120128) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pP : Transfer ((⟨112285422582271376159157,186531119764368770727936⟩ : Prog).at w) := pay (a:=3987867678356205542090919) (d:=6624737266949237011120128) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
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

theorem active_iff : Remaining0 ↔ Rest Candidate := by
  rw [JointK17.active_iff]
  constructor
  · intro prev i live out
    exact prev i live (fun h => out (.inl h))
  · intro rem i live out
    by_cases h : Extra i
    · obtain ⟨n,rfl⟩ := h
      exact route n (fun j lj oj _ => rem j lj oj)
    · exact rem i live (fun e => e.elim out h)
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬JointK17.Candidate i ∧ Candidate i) ↔
      ∃ n, i=org (vt n) ∧ ¬InputK17.Guard (vt n) := by
  constructor
  · rintro ⟨live,out,c|⟨n,rfl⟩⟩
    · exact (out c).elim
    · exact ⟨n,rfl,(JointK17.next_iff n).mp ⟨live,out⟩⟩
  · rintro ⟨n,rfl,no⟩
    obtain ⟨l,o⟩ := (JointK17.next_iff n).mpr no
    exact ⟨l,o,.inr ⟨n,rfl⟩⟩
theorem full (v : Nat) : Candidate (org (20+81*v)) := by
  by_cases h : JointK17.Candidate (org (20+81*v))
  · exact .inl h
  have e := ((JointK17.only_next v).mp h).1
  exact .inr ⟨v/27,congrArg org (by unfold vt; omega)⟩
theorem control (s : Nat) :
    LiveNow (org (vt (8*s))) ∧ ¬JointK17.Candidate (org (vt (8*s))) ∧ Candidate (org (vt (8*s))) :=
  ⟨(JointK17.next_live s).1,(JointK17.next_live s).2,.inr ⟨8*s,rfl⟩⟩
end V16K17
