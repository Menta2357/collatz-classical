import Shadow17Freshness
import CompressionDelta
namespace Shadow17Active
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock VecinosResiduals
open RebaseJointLast22GuardNo1873 (Delta)
open Shadow17Freshness (a)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
theorem old (t : Nat) : ¬Joint1001.Candidate (a t) := by
  let p : Prog := ⟨2881,6144⟩
  have ho : ¬Net15.Removed (a t) := Mask167.no_old (r:=0) (w:=t) (p:=p)
    ⟨by decide,by decide,by omega⟩ (by decide +kernel) (.inl (by decide +kernel))
  have s1 : (a t)%2048≠1109 := by unfold a;omega
  have s2 : (a t)%2048≠1437 := by unfold a;omega
  have s3 : (a t)%2048≠1309 := by unfold a;omega
  have s4 : (a t)%2048≠413 := by unfold a;omega
  have s6 : (a t)%2048≠1465 := by unfold a;omega
  have s7 : (a t)%2048≠1785 := by unfold a;omega
  have s8 : (a t)%2048≠1019 := by unfold a;omega
  have s273 : (a t)%2048≠273 := by unfold a;omega
  have s105 : (a t)%2048≠105 := by unfold a;omega
  have s5 : (a t)%2048≠5 := by unfold a;omega
  have s17 : (a t)%2048≠17 := by unfold a;omega
  have s1873 : (a t)%2048≠1873 := by unfold a;omega
  have s1793 : (a t)%2048≠1793 := by unfold a;omega
  have s721 : (a t)%2048≠721 := by unfold a;omega
  have s1855 : (a t)%2048≠1855 := by unfold a;omega
  have s1001 : (a t)%2048≠1001 := by unfold a;omega
  have s149 : (a t)%2048≠149 := by unfold a;omega
  generalize he : a t=i at *
  rintro (prev|uv)
  · rcases prev with prev|⟨t,eq⟩
    · rcases prev with prev|⟨t,eq⟩
      · rcases prev with prev|⟨t,eq⟩
        · rcases prev with prev|⟨t,eq⟩
          · rcases prev with prev|⟨t,eq⟩
            · rcases (CollatzResidualBase0Rank0P53Level41.accumulated _).mp prev with prev|⟨t,eq⟩
              · rcases prev with (((prev|net)|⟨t,eq⟩)|⟨t,eq⟩)|⟨t,eq⟩
                · exact ho prev
                · obtain ⟨⟨u,t⟩,eq⟩ := net
                  change i=Net11.target u t at eq
                  have e := congrArg (fun z : Nat => z%2048) eq
                  change i%2048=Net11.target u t%2048 at e
                  rw [Net11.target_phase] at e
                  cases u <;> simp only [Net11.phase] at e <;> first | exact s1 e | exact s2 e | exact s3 e | exact s4 e | exact s6 e | exact s7 e | exact s8 e
                · apply s273; rw [eq]; unfold Down273.J; omega
                · apply s105; rw [eq]; unfold Down273.A; omega
                · apply s5; rw [eq]; unfold Blind2.O; omega
              · apply s17; rw [eq]; omega
            · apply s17; rw [eq]; unfold Full2065.a; omega
          · apply s1873; rw [eq]; unfold Full2065.c; omega
        · apply s1793; rw [eq]; unfold No1873.k; omega
      · apply s721; rw [eq]; unfold No1793.p; omega
    · apply s1855; rw [eq]; unfold No1793.q; omega
  · rcases uv with ⟨t,eq⟩|⟨t,eq⟩
    · apply s1001; rw [eq]; unfold No1855.u; omega
    · apply s149; rw [eq]; unfold No1855.v; omega

theorem gate (t : Nat) : ¬Delta (a t) := by
  rintro ((v7|six|nine)|recent)
  · have H := PortV7TerminalWideUnion.candidatePhase _ v7
    unfold a at H; omega
  · obtain ⟨p,v,eq⟩ := six
    cases p <;> simp only [SixGate.origin,a] at eq <;> omega
  · obtain ⟨p,v,eq⟩ := nine
    cases p <;> simp only [RankGate.origin,a] at eq <;> omega
  · rcases recent with ((⟨v,_,e⟩|⟨v,e⟩)|⟨v,e⟩|⟨v,e⟩|⟨v,e⟩|⟨v,e⟩)|⟨v,_,e⟩
    all_goals simp only [JointGate92V7Bridge6_22.target, JointGate92V7Bridge6_22.target3,
      JointGate92V7Bridge6_22.target6, JointGate92V7Bridge6_22.target54,
      JointGate92V7Bridge6_22.target86, JointGate92V7Bridge6_22.target118,
      JointGate92V7Last22Guard.edge22,a] at e
    all_goals omega

theorem fresh (t : Nat) : LiveNow (a t) ∧ ¬CompressionDelta.Updated (a t) := by
  refine ⟨Shadow17Freshness.live t,CompressionDelta.retain ?_ (by unfold a;omega) (by unfold a;omega)⟩
  rintro (((((c|j)|j|j)|delta)|e)|extra)
  · rcases LTwoK17.splitAll c with x|x
    · exact old t x
    · have h := LTwoK17.phaseAll x; unfold a at h;omega
  · have h := LTwoK17.phaseJ j; unfold a at h;omega
  · obtain ⟨v,e⟩ := j
    unfold J22Rest20Phase33FiveLeaf.a J22Rest20Phase33FiveLeaf.ad a at e; omega
  · obtain ⟨v,_,e⟩ := j
    unfold J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad a at e; omega
  · exact gate t delta
  · have h := JointK17.phase e; unfold a at h;omega
  · unfold K17FirstTwo.Extra K17FirstTwo.First at extra
    rcases extra with (v|x|p|f)|e
    · have h := V16K17.phase v; unfold a at h;omega
    · have h := XHK17.phase x; unfold a at h;omega
    · have h := PortXHK17.phase p; unfold a at h;omega
    · have h := FiveXHK17.phase f; unfold a at h;omega
    · obtain ⟨m,e⟩ := e
      unfold PartitionK17.org InputK17.org a at e;omega
end Shadow17Active
