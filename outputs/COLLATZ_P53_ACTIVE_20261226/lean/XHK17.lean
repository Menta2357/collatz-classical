import V16K17
namespace XHK17
def ht (s : Nat) := 887+8748*s
open PartitionK17 Phase85Unweighted CentralBridge
open CollatzResidualBase0Rank0P53K17J22Mature (Cut Remaining0)
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open GapSkewFast103 Frontier2047HostPartition
open P53Balance (NewDown weights522)
set_option maxHeartbeats 24000000
set_option maxRecDepth 16384


def Extra (i : Nat) := ∃ n, i=org (ht n)
def Candidate (i : Nat) := V16K17.Candidate i ∨ Extra i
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
  · rintro (((((c|j)|j|j)|e)|f)|g)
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
    · exact off.1 (phase g)
  · exact AutoRank.sound weights522 ⟨a,d,p.a,p.d⟩ price w


theorem route (w : Nat) (get : Get (org (ht w))) :
    Transfer (org (ht w)) := by
  rw [show org (ht w)=2688365032027342863640743+26498949067796948044480512*w by unfold org InputK17.org ht; omega] at get ⊢
  have pL : Transfer ((⟨77612967666542539053921,765023370224882524618752⟩ : Prog).at w) := pay (a:=2688365032027342863640743) (d:=26498949067796948044480512) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pN : Transfer ((⟨19403241916635634763473,191255842556220631154688⟩ : Prog).at w) := pay (a:=2688365032027342863640743) (d:=26498949067796948044480512) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pH : Transfer ((⟨165761289342508332920829,1633892686212712970059776⟩ : Prog).at w) := pay (a:=2688365032027342863640743) (d:=26498949067796948044480512) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pB : Transfer ((⟨170315194247441663598547,1678780077879318936551424⟩ : Prog).at w) := pay (a:=2688365032027342863640743) (d:=26498949067796948044480512) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pI : Transfer ((⟨478471217858382067283677,4716243620708978301861888⟩ : Prog).at w) := pay (a:=2688365032027342863640743) (d:=26498949067796948044480512) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pJ : Transfer ((⟨7476112779037219801299,73691306573577785966592⟩ : Prog).at w) := pay (a:=2688365032027342863640743) (d:=26498949067796948044480512) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
  have pP : Transfer ((⟨75695641887751850488245,746124479057475082911744⟩ : Prog).at w) := pay (a:=2688365032027342863640743) (d:=26498949067796948044480512) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at]; omega) get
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

theorem active_iff : Remaining0 ↔ Rest Candidate := by
  rw [V16K17.active_iff]
  constructor
  · intro prev i live out
    exact prev i live (fun h => out (.inl h))
  · intro rem i live out
    by_cases h : Extra i
    · obtain ⟨n,rfl⟩ := h
      exact route n (fun j lj oj _ => rem j lj oj)
    · exact rem i live (fun e => e.elim out h)
theorem htOld (n : Nat) (no : ¬InputK17.Guard (ht n)) : ¬Cut (org (ht n)) := by
  intro hh
  have h := (prior _).mp hh
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = ht n := by unfold org InputK17.org LTwoK17.org at e; omega
    subst t
    obtain ⟨w,d⟩ := g
    unfold ht at d
    omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = ht n := by unfold org InputK17.org PrefixK17.org at e; omega
    subst t
    obtain ⟨w,d,b⟩ := g.2
    have bad := (PrefixK17.domain_iff w).mp b.1
    unfold ht at d
    omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = ht n := by unfold org InputK17.org PortK17.org at e; omega
    subst t
    obtain ⟨w,d⟩ := g
    unfold ht at d
    omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = ht n := by unfold org InputK17.org FreeK17.org at e; omega
    subst t
    obtain ⟨w,d⟩ := g
    unfold ht at d
    omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = ht n := by unfold org InputK17.org SwitchK17.org at e; omega
    subst t
    obtain ⟨w,d,b⟩ := g.2
    unfold SwitchK17.Domain at b
    unfold ht at d
    rcases b with ⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩ <;> omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = ht n := by unfold org InputK17.org XC17.org at e; omega
    subst t
    obtain ⟨w,d,b⟩ := g.2
    unfold XC17.Domain at b
    unfold ht at d
    rcases b with ⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩ <;> omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = ht n := by unfold org InputK17.org LeftK17.org at e; omega
    subst t
    obtain ⟨w,d,b⟩ := g.2
    unfold LeftK17.Domain at b
    unfold ht at d
    rcases b with ⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩ <;> omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = ht n := by unfold org InputK17.org SwapK17.org at e; omega
    subst t
    obtain ⟨w,d,b⟩ := g.2
    unfold SwapK17.Domain at b
    unfold ht at d
    rcases b with ⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩ <;> omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = ht n := by unfold org InputK17.org ForwardK17.org at e; omega
    subst t
    rcases g.2 with ⟨w,d⟩|⟨w,d⟩ <;> unfold ht at d <;> omega
  rcases (Or.comm.mp h) with ⟨t,e,g⟩|h
  · have eq : t = ht n := by unfold org InputK17.org  at e; omega
    subst t
    exact no g
  exact oldHeight (ht n) h


theorem fresh (n : Nat) : LiveNow (org (ht n)) ∧ ¬V16K17.Candidate (org (ht n)) := by
  have no : ¬ InputK17.Guard (ht n) := by
    rintro ⟨h,m,e,hg⟩
    dsimp [InputK17.mid,Prog.at,ht] at e
    cases h with
    | zero => simp only [Nat.pow_zero,Nat.one_mul] at e hg; omega
    | succ k => rw [Nat.pow_succ,Nat.mul_right_comm (2^k) 2 m] at e; omega
  refine ⟨LPortK17.fresh _,?_⟩
  rintro ((old|⟨_,e,s,rfl⟩|⟨_,e,s,rfl⟩)|⟨u,e⟩)
  · exact htOld n no old
  · unfold org InputK17.org ht LNewK17.org at e
    omega
  · unfold org InputK17.org ht LPortK17.org at e
    omega
  · unfold org InputK17.org ht vt at e
    omega
theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬V16K17.Candidate i ∧ Candidate i) ↔ Extra i := by
  constructor
  · rintro ⟨_,out,old|h⟩
    · exact (out old).elim
    · exact h
  · rintro ⟨n,rfl⟩
    exact ⟨(fresh n).1,(fresh n).2,.inr ⟨n,rfl⟩⟩
end XHK17
