import TailHostMultiRules
namespace TailHostAllBridge
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted Frontier2047HostPartition
open P53Balance (NewDown newRank weights522)
open Rest28Triple (Get)
open TailSlack512 (Slack)
set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
private theorem alive (t : Nat) : LiveNow (Ports45.F1021 t) ∧ ¬Net15.Removed (Ports45.F1021 t) := by
  have hp : PortNightLive.InPhase ((Ports45.F1021 t)%2048) := by unfold PortNightLive.InPhase Ports45.F1021; omega
  obtain ⟨hl,ho⟩ := PortNightLive.alive 1351138765821 14843406974976 t (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hp (by omega)
  refine ⟨hl,?_⟩
  rintro (old|⟨⟨p,v⟩,eq⟩)
  · exact ho old
  · have ht := Net15.target_phase p v
    have dis : ¬PortNightLive.InPhase (Net15.phase p) := by
      cases p <;> unfold PortNightLive.InPhase Net15.phase <;> decide
    change Ports45.F1021 t=Net15.target p v at eq
    exact dis (by rwa [←ht,←eq])

theorem sourceFresh1021 (s : Nat) : LiveNow (Ports45.F1021 s) ∧ ¬Joint1001.Candidate (Ports45.F1021 s) := by
  obtain ⟨hl,ho⟩ := alive s
  refine ⟨hl,?_⟩
  have hp : Ports45.F1021 s % 2048 = 1021 := by unfold Ports45.F1021; omega
  rintro (old|uv)
  rcases old with old|⟨t,eq⟩
  · rcases old with old|⟨t,eq⟩
    · rcases old with old|⟨t,eq⟩
      · rcases old with old|⟨t,eq⟩
        · rcases old with old|⟨t,eq⟩
          · rcases (CollatzResidualBase0Rank0P53Level41.accumulated _).mp old with old|⟨t,eq⟩
            · rcases old with old|⟨t,eq⟩
              · rcases old with (old|⟨t,eq⟩)|⟨t,eq⟩
                · rcases old with prev|⟨⟨p,v⟩,eq⟩
                  · exact ho prev
                  · change Ports45.F1021 s=Net11.target p v at eq
                    rw [eq,Net11.target_phase] at hp
                    cases p <;> simp [Net11.phase] at hp
                · unfold Down273.J at eq; omega
                · unfold Down273.A at eq; omega
              · unfold Blind2.O at eq; omega
            · omega
          · unfold Full2065.a at eq; omega
        · unfold Full2065.c at eq; omega
      · unfold No1873.k at eq; omega
    · unfold No1793.p at eq; omega
  · unfold No1793.q at eq; omega
  · rcases uv with ⟨t,eq⟩|⟨t,eq⟩
    · unfold No1855.u at eq; omega
    · unfold No1855.v at eq; omega



private theorem bound (p : Prog) (t : Nat)
    (w : AutoRank.high weights522 p.a p.d=1)
    (ba : p.a≤3*541065761875) (bd : p.d≤3*5944066965504) :
    newRank (p.at t)≤3*newRank (H t) := by
  have b0 := Nat.add_le_add ba (Nat.mul_le_mul_right t bd)
  rw [Nat.mul_assoc] at b0
  have bu : p.at t≤3*H t := by
    unfold Prog.at H
    rw [←Nat.mul_add] at b0
    exact b0
  have lo := Nat.mul_le_mul_right (2*H t+1)
    (show 1 ≤ AutoRank.wt weights522 (H t) from AutoRank.baseBound _ _)
  have bd := AutoRank.upper weights522 p.a p.d t
  rw [w] at bd
  have hi := Nat.mul_le_mul_right (2*p.at t+1) bd
  rw [Nat.one_mul] at lo hi
  unfold newRank AutoRank.rank
  exact Nat.le_trans hi (Nat.le_trans (by omega) (Nat.mul_le_mul_left 3 lo))

theorem bound167 (t : Nat) : newRank (Ports45.F167 t)≤3*newRank (H t) :=
  bound ⟨1082131523751,11888133931008⟩ t (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bound1021 (t : Nat) : newRank (Ports45.F1021 t)≤3*newRank (H t) :=
  bound ⟨1351138765821,14843406974976⟩ t (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem restoreSource (a root leaf : Nat) (get : Get a) (slack : Slack a root)
    (live : LiveNow leaf) (outside : ¬Joint1001.Candidate leaf)
    (b : newRank leaf≤3*newRank root)
    (ih : ∀ j, newRank j<newRank root → Transfer j) : Transfer leaf := by
  by_cases cov : TailGateLiveScope.Covered leaf
  · exact TailGateLiveScope.solves leaf live cov (fun k _ down =>
      ih k (by unfold NewDown at down; omega))
  · have old : ¬Gate92V7OnMature.Candidate leaf := fun h =>
      outside (TailGateLiveScope.oldOnly h cov)
    exact TailRankRestoreRecent.restore a get leaf live old
      (TailSlack512.payDetour a root leaf slack (by omega))

theorem solve (t outer : Nat) (get : Get outer) (slack : Slack outer (H t))
    (ih : ∀ j, newRank j<newRank (H t) → Transfer j) : Transfer (H t) := by
  have f167 : LiveNow (Ports45.F167 t) ∧ ¬Joint1001.Candidate (Ports45.F167 t) :=
    Full167.sourceFresh t
  have f1021 := sourceFresh1021 t
  have p := restoreSource outer (H t) (Ports45.F167 t) get slack f167.1 f167.2 (bound167 t) ih
  have q := restoreSource outer (H t) (Ports45.F1021 t) get slack f1021.1 f1021.2 (bound1021 t) ih
  exact TailHostMultiRules.transferH t (Host61TwoPorts.from_two t p q)

#print axioms sourceFresh1021
#print axioms solve
end TailHostAllBridge
