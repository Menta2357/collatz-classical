import ShadowBurdaGenericLiveV3
namespace ShadowBurdaGenericFreshV2
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open TerrasClock VecinosResiduals
open RebaseJointLast22GuardNo1873 (Delta)

set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
def a (b t : Nat) := b+2048*t
def excluded : List Nat := [1109,1437,1309,413,1465,1785,1019,273,105,5,17,1873,1793,721,1855,1001,149,1021,41,539,379,613,545,155,203,299,319,469,473,523,347,509,385,167,1037,1663,471,1175]
def Guard (b : Nat) : Prop :=
  ShadowBurdaGenericLiveV3.Guard b ∧
  (∀ r : Nat, r∈excluded → b≠r) ∧
  (∀ z : Nat×Nat, z∈PortNightSeparation.oldRows →
    b%Nat.gcd 2048 z.2 ≠ z.1%Nat.gcd 2048 z.2)
theorem off (b t r : Nat) (hb : Guard b) (mem : r∈excluded) :
    (a b t)%2048≠r := by
  have B := hb.1.1
  have H := hb.2.1 r mem
  unfold a
  omega
theorem old (b t : Nat) (hbmem : Guard b) : ¬Joint1001.Candidate (a b t) := by
  let p : Prog := ⟨b,2048⟩
  have ho : ¬Net15.Removed (a b t) := by
    intro old
    obtain ⟨z,hz,u,eq⟩ := PortNightSeparation.old_in _ old
    have D := hbmem.2.2 z hz
    apply D
    change p.a+p.d*t=z.1+z.2*u at eq
    have g := congrArg (fun x : Nat => x % Nat.gcd p.d z.2) eq
    dsimp only at g
    rw [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left p.d z.2),
        Nat.add_mod z.1 (z.2*u),Nat.mul_mod z.2 u,Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right p.d z.2)] at g
    simpa only [Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] using g
  have s1 := off b t 1109 hbmem (by decide)
  have s2 := off b t 1437 hbmem (by decide)
  have s3 := off b t 1309 hbmem (by decide)
  have s4 := off b t 413 hbmem (by decide)
  have s6 := off b t 1465 hbmem (by decide)
  have s7 := off b t 1785 hbmem (by decide)
  have s8 := off b t 1019 hbmem (by decide)
  have s273 := off b t 273 hbmem (by decide)
  have s105 := off b t 105 hbmem (by decide)
  have s5 := off b t 5 hbmem (by decide)
  have s17 := off b t 17 hbmem (by decide)
  have s1873 := off b t 1873 hbmem (by decide)
  have s1793 := off b t 1793 hbmem (by decide)
  have s721 := off b t 721 hbmem (by decide)
  have s1855 := off b t 1855 hbmem (by decide)
  have s1001 := off b t 1001 hbmem (by decide)
  have s149 := off b t 149 hbmem (by decide)
  generalize he : a b t=i at *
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

theorem gate (b t : Nat) (hbmem : Guard b) : ¬Delta (a b t) := by
  rintro ((v7|six|nine)|recent)
  · exact off b t 1021 hbmem (by decide) (PortV7TerminalWideUnion.candidatePhase _ v7)
  · obtain ⟨p,v,eq⟩ := six
    cases p
    · apply off b t 41 hbmem (by decide); rw [eq]; simp only [SixGate.origin]; omega
    · apply off b t 539 hbmem (by decide); rw [eq]; simp only [SixGate.origin]; omega
    · apply off b t 379 hbmem (by decide); rw [eq]; simp only [SixGate.origin]; omega
    · apply off b t 613 hbmem (by decide); rw [eq]; simp only [SixGate.origin]; omega
    · apply off b t 545 hbmem (by decide); rw [eq]; simp only [SixGate.origin]; omega
    · apply off b t 155 hbmem (by decide); rw [eq]; simp only [SixGate.origin]; omega
  · obtain ⟨p,v,eq⟩ := nine
    cases p
    · apply off b t 203 hbmem (by decide); rw [eq]; simp only [RankGate.origin]; omega
    · apply off b t 299 hbmem (by decide); rw [eq]; simp only [RankGate.origin]; omega
    · apply off b t 319 hbmem (by decide); rw [eq]; simp only [RankGate.origin]; omega
    · apply off b t 469 hbmem (by decide); rw [eq]; simp only [RankGate.origin]; omega
    · apply off b t 473 hbmem (by decide); rw [eq]; simp only [RankGate.origin]; omega
    · apply off b t 523 hbmem (by decide); rw [eq]; simp only [RankGate.origin]; omega
    · apply off b t 347 hbmem (by decide); rw [eq]; simp only [RankGate.origin]; omega
    · apply off b t 509 hbmem (by decide); rw [eq]; simp only [RankGate.origin]; omega
    · apply off b t 385 hbmem (by decide); rw [eq]; simp only [RankGate.origin]; omega
  · rcases recent with ((⟨v,_,e⟩|⟨v,e⟩)|⟨v,e⟩|⟨v,e⟩|⟨v,e⟩|⟨v,e⟩)|⟨v,_,e⟩
    all_goals apply off b t 1021 hbmem (by decide)
    all_goals rw [e]
    all_goals simp only [JointGate92V7Bridge6_22.target, JointGate92V7Bridge6_22.target3,
      JointGate92V7Bridge6_22.target6, JointGate92V7Bridge6_22.target54,
      JointGate92V7Bridge6_22.target86, JointGate92V7Bridge6_22.target118,
      JointGate92V7Last22Guard.edge22]
    all_goals omega
theorem fresh (b t : Nat) (hbmem : Guard b) (h3 : (a b t)%3≠2) (h54 : (a b t)%54≠9) : LiveNow (a b t) ∧ ¬CompressionDelta.Updated (a b t) := by
  refine ⟨ShadowBurdaGenericLiveV3.live b t hbmem.1 h3 h54,CompressionDelta.retain ?_ (off b t 167 hbmem (by decide)) (off b t 1021 hbmem (by decide))⟩
  rintro (((((c|j)|j|j)|delta)|e)|extra)
  · rcases LTwoK17.splitAll c with x|x
    · exact old b t hbmem x
    · exact off b t 167 hbmem (by decide) (LTwoK17.phaseAll x)
  · exact off b t 1021 hbmem (by decide) (LTwoK17.phaseJ j)
  · obtain ⟨v,e⟩ := j
    apply off b t 1021 hbmem (by decide); rw [e]; unfold J22Rest20Phase33FiveLeaf.a J22Rest20Phase33FiveLeaf.ad; omega
  · obtain ⟨v,_,e⟩ := j
    apply off b t 1021 hbmem (by decide); rw [e]; unfold J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad; omega
  · exact gate b t hbmem delta
  · exact off b t 167 hbmem (by decide) (JointK17.phase e)
  · unfold K17FirstTwo.Extra K17FirstTwo.First at extra
    rcases extra with (v|x|p|f)|e
    · exact off b t 167 hbmem (by decide) (V16K17.phase v)
    · exact off b t 167 hbmem (by decide) (XHK17.phase x)
    · exact off b t 167 hbmem (by decide) (PortXHK17.phase p)
    · exact off b t 167 hbmem (by decide) (FiveXHK17.phase f)
    · obtain ⟨m,e⟩ := e
      apply off b t 167 hbmem (by decide); rw [e]; unfold PartitionK17.org InputK17.org; omega

theorem net (b t : Nat) (hb : Guard b) (h3 : (a b t)%3≠2) (h54 : (a b t)%54≠9) :
    LiveNow (a b t) ∧ ¬CompressionDelta.Updated (a b t) ∧
    (a b t)%2048≠1037 ∧ (a b t)%2048≠1663 ∧ (a b t)%2048≠471 ∧ (a b t)%2048≠1175 :=
  ⟨(fresh b t hb h3 h54).1,(fresh b t hb h3 h54).2,
    off b t 1037 hb (by decide),off b t 1663 hb (by decide),off b t 471 hb (by decide),off b t 1175 hb (by decide)⟩
end ShadowBurdaGenericFreshV2
