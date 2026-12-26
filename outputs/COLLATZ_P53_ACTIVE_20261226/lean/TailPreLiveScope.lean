import TailPhase73Strict
namespace TailPreLiveScope
open CentralBridge Phase85Unweighted CollatzCharacterBridge.CoberturaInverted Frontier2047HostPartition
open P53Balance (NewDown newRank)
open Rest28Triple (Get)
open TailSlack512 (Slack)
set_option maxHeartbeats 1500000

def Obstruction (a : Nat) : Prop :=
  ∃ j, Slack a j ∧ ¬Transfer j ∧ ¬CollatzResidualBase0Rank0P53Joint73_1107_85.WasPending j

private theorem restore (a i : Nat) (get : Get a) (slack : Slack a i)
    (old : Joint1001.Candidate i) (notEarlier : ¬Full2065.Candidate i) : Transfer i := by
  rcases old with (((((earlier|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩)|⟨t,rfl⟩|⟨t,rfl⟩)
  · exact (notEarlier earlier).elim
  · exact TailJoint1001Outer.restore_c t a (TailSlack48.weaken a _ (TailSlack512.weaken a _ slack)) get
  · exact TailJoint1001Outer.restore_k t a (TailSlack48.weaken a _ (TailSlack512.weaken a _ slack)) get
  · exact TailJoint1001Outer.restore_p t a (TailSlack48.weaken a _ (TailSlack512.weaken a _ slack)) get
  · exact TailJoint1001Outer.restore_q t a (TailSlack48.weaken a _ (TailSlack512.weaken a _ slack)) get
  · exact TailJoint1001Outer.restore_u t a (TailSlack48.weaken a _ (TailSlack512.weaken a _ slack)) get
  · exact TailJoint1001Outer.restore_v t a (TailSlack48.weaken a _ (TailSlack512.weaken a _ slack)) get

theorem descend (a : Nat) (get : Get a) :
    ∀ j, Slack a j → ¬Transfer j → Obstruction a := by
  have aux : ∀ r : Nat, ∀ j, newRank j=r → Slack a j → ¬Transfer j → Obstruction a := by
    intro r
    refine Nat.strongRecOn r ?_
    intro r ih j eq slack bad
    by_cases live : LiveNow j
    · by_cases cov : TailGateLiveScope.Covered j
      · apply Classical.byContradiction
        intro none
        apply bad
        exact TailGateLiveScope.solves j live cov (fun k _ down =>
          Classical.byContradiction (fun fail=>none
            (ih _ (by unfold NewDown at down; omega) k rfl
              (TailSlack512.descend a j k slack down) fail)))
      · have old : Gate92V7OnMature.Candidate j := by
          apply Classical.byContradiction
          intro no
          exact bad (TailRankRestoreRecent.restore a get j live no
            (TailSlack512.down a j slack))
        have joint := TailGateLiveScope.oldOnly old cov
        by_cases earlier : Full2065.Candidate j
        · rcases earlier with level|⟨t,rfl⟩
          · by_cases b2 : Blind2.Removed j
            · rcases b2 with prev|⟨t,rfl⟩
              · rcases prev with (old|⟨t,rfl⟩)|⟨t,rfl⟩
                · rcases old with (older|⟨k,rfl⟩)|⟨k,rfl⟩
                  · rcases older with (oldHost|⟨k,rfl⟩)|⟨t,rfl⟩
                    · by_cases hH : HostAll.Cut j
                      · obtain ⟨t,rfl⟩ := hH
                        apply Classical.byContradiction
                        intro none
                        apply bad
                        exact TailHostAllBridge.solve t a get slack (fun k less =>
                          Classical.byContradiction (fun fail=>none
                            (ih _ (by omega) k rfl
                              (by unfold Slack at *; omega) fail)))
                      · apply Classical.byContradiction
                        intro none
                        apply bad
                        exact TailHostMultiRules.solve j oldHost hH (fun k down =>
                          Classical.byContradiction (fun fail=>none
                            (ih _ (by unfold NewDown at down; omega) k rfl
                              (TailSlack512.descend a _ _ slack down) fail)))
                    · apply Classical.byContradiction
                      intro none
                      apply bad
                      apply Ports45.bridge k
                      have down := TailHostPortsDown.allDown k
                      exact Classical.byContradiction (fun fail=>none
                        (ih _ (by unfold NewDown at down; omega) _ rfl
                          (TailSlack512.descend a _ _ slack down) fail))
                    · apply Classical.byContradiction
                      intro none
                      apply bad
                      apply Host61TwoPorts.from_two t
                      · have down := TailHostPortsDown.down61_167 t
                        exact Classical.byContradiction (fun fail=>none
                          (ih _ (by unfold NewDown at down; omega) _ rfl
                            (TailSlack512.descend a _ _ slack down) fail))
                      · have down := TailHostPortsDown.down61_1021 t
                        exact Classical.byContradiction (fun fail=>none
                          (ih _ (by unfold NewDown at down; omega) _ rfl
                            (TailSlack512.descend a _ _ slack down) fail))
                  · exact (bad (TailNetOuter.restore15 k a slack get)).elim
                  · exact (bad (TailNetOuter.restore11 k a slack get)).elim
                · exact (bad (TailDown273Outer.restoreJ t a slack get)).elim
                · exact (bad (TailDown273Outer.restoreA t a slack get)).elim
              · exact (bad (TailBlind2Outer.transferFamily t a (TailSlack512.weaken a _ slack) get)).elim
            · have lvl := ((CollatzResidualBase0Rank0P53Level41.accumulated j).mp level).resolve_left b2
              have nobase : ¬SixGate.Base j := by
                intro hb
                rcases hb with old|v
                · exact b2 old
                · exact cov (.inr (.inr v))
              apply Classical.byContradiction
              intro none
              apply bad
              exact Level41.joint_base j lvl live nobase (fun k _ _ down =>
                Classical.byContradiction (fun fail=>none
                  (ih _ (by unfold NewDown at down; omega) k rfl
                    (TailSlack512.descend a j k slack down) fail)))
          · exact (bad (TailFull2065Outer.restore_full t a (TailSlack512.weaken a _ slack) get)).elim
        · exact (bad (restore a j get slack joint earlier)).elim
    · by_cases was : CollatzResidualBase0Rank0P53Joint73_1107_85.WasPending j
      · apply Classical.byContradiction
        intro none
        have lower : ∀ k, NewDown j k → Transfer k := fun k down =>
          Classical.byContradiction (fun fail=>none
            (ih _ (by unfold NewDown at down; omega) k rfl
              (TailSlack512.descend a _ _ slack down) fail))
        apply bad
        by_cases h73 : j%2048=73
        · exact TailPhase73Strict.phase73_all j h73 lower
        by_cases h1107 : Phase1107GuardedCandidate.Cut j
        · obtain ⟨t,rfl,_⟩ := h1107
          apply Phase1107Outside73.transfer t
          intro k _ _ _ _ _ down _
          exact lower k down
        by_cases h85 : Joint73_1107_85.Cut85 j
        · exact Joint73_1107_85.direct h85
        by_cases hc : Phase1107AdaptiveNet.Cut j
        · exact Phase1107AdaptiveNet.direct hc
        have pn : Salida545875.Pending j :=
          ⟨was,fun h => h.elim h73 (fun z=>z.elim h1107 h85),hc⟩
        have hn : NineCRT.Cut j := Classical.byContradiction (fun h => live ⟨pn,h⟩)
        apply Nine1107Complete.pay j hn
        intro k _ down
        exact lower k down
      · exact ⟨j,slack,bad,was⟩
  exact fun j p b => aux _ j rfl p b

theorem lowerBad (t H d : Nat) (hh : 202≤H) (even : H%2=0)
    (hd : 0<d) (line : OriginJ5.RealLine t H d)
    (get : Get (Q19Second.org t)) (bad : ¬Transfer (Q19Second.org t)) :
    Obstruction (Q19Second.org t) := by
  obtain ⟨j,s,b⟩ := TailSlack512.smallBad t H d hh even hd line get bad
  exact descend _ get j s b

#print axioms descend
#print axioms lowerBad
end TailPreLiveScope
