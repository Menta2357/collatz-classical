import Job50HistoricalV7Get167V2
namespace ExceptTwoGet167
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522)
open Common75Cut167
open JointGate92V7Last22Guard (target target3 target6 target54 target86 target118 edge22)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def Safe (w : Nat) := (¬ ∃ n, S.at w=target3 n) ∧ (¬ ∃ n, S.at w=edge22 n)
theorem pay (w : Nat) (hg : Safe w) (get : Rest28Triple.Get (A.at w)) : Transfer (S.at w) := by
  have rank : NewDown (A.at w) (S.at w) := AutoRank.sound weights522 ⟨A.a,A.d,S.a,S.d⟩ Common75Cut167.rank w
  have gs : Rest28Triple.Get (S.at w) := by
    intro j lj out d
    exact get j lj out (by unfold P53Balance.NewDown at rank d ⊢;omega)
  have pay0 (n : Nat) (h : S.at w=target n) : Transfer (S.at w) := by rw [h] at gs ⊢; exact HistoricTargetGet167.uniform n gs
  have pay6 (n : Nat) (h : S.at w=target6 n) : Transfer (S.at w) := by rw [h] at gs ⊢; exact HistoricTargetsGet167.uniform6 n gs
  apply Q19Exact.port leaf sep
  intro i live old E
  subst i
  have P:=Common75Admit167.phase w
  by_cases h : Rest28Triple.Candidate (S.at w)
  · rcases h with ((prior|priorExtra)|newExtra)
    · rcases prior with ((((c|j)|j|j)|delta)|e)
      · rcases LTwoK17.splitAll c with x|y
        · exact (old x).elim
        · have H:=LTwoK17.phaseAll y;omega
      · obtain ⟨r,t,_,_,E⟩:=j
        exfalso
        apply hg.2
        refine ⟨r+1024*t,?_⟩
        simp only [J22Rest20Lag3K17Bridge.a, J22Rest20Lag3K17Bridge.ad, edge22] at E ⊢
        omega
      · obtain ⟨t,E⟩:=j
        exfalso
        apply hg.2
        refine ⟨20+32*t,?_⟩
        simp only [J22Rest20Phase33FiveLeaf.a, J22Rest20Phase33FiveLeaf.ad, edge22] at E ⊢
        omega
      · obtain ⟨t,_,E⟩:=j
        exfalso
        apply hg.2
        refine ⟨28+64*t,?_⟩
        simp only [J22Rest28Phase33Q64.a, J22Rest28Phase33Q64.ad, edge22] at E ⊢
        omega
      · rcases delta with (v7|six|nine)|recent
        · rcases v7 with (((h|h)|h)|h)|h
          · rcases h with ⟨t,E⟩|⟨t,E⟩
            · rw [E] at gs ⊢; exact HistoricalV7Get167.v7a0 t gs
            · rw [E] at gs ⊢; exact HistoricalV7Get167.v7a1 t gs
          · obtain ⟨t,g,E⟩:=h
            rw [E] at gs ⊢; exact HistoricalV7Get167.j5 t g gs
          · obtain ⟨t,E⟩:=h
            rw [E] at gs ⊢; exact HistoricalV7Get167.j1 t gs
          · rcases h with ⟨t,E⟩|⟨t,E⟩|⟨t,E⟩
            · apply pay6 (8*t)
              simp only [PortV7TerminalBlind2.a0, target6] at E ⊢
              omega
            · apply pay6 (6+16*t)
              simp only [PortV7TerminalBlind2.a1, target6] at E ⊢
              omega
            · apply pay0 (310+1024*t)
              simp only [PortV7TerminalBlind2.a2, target] at E ⊢
              omega
          · obtain ⟨r,m,t,_,E⟩:=h
            apply pay0 (2+4*(r+m*t))
            simp only [PortV7WideMainChecks.AA, target] at E ⊢
            omega
        · obtain ⟨p,t,E⟩:=six
          cases p <;> simp only [SixGate.origin] at E <;> omega
        · obtain ⟨p,t,E⟩:=nine
          cases p <;> simp only [RankGate.origin] at E <;> omega
        · rcases recent with ((⟨t,_,E⟩|⟨t,E⟩)|⟨t,E⟩|⟨t,E⟩|⟨t,E⟩|⟨t,E⟩)|⟨t,_,E⟩
          · exact pay0 t E
          · exact (hg.1 ⟨t,E⟩).elim
          · exact pay6 t E
          · rw [E] at gs ⊢; exact HistoricTargetsGet167.uniform54 t gs
          · rw [E] at gs ⊢; exact HistoricTargetsGet167.uniform86 t gs
          · rw [E] at gs ⊢; exact HistoricTargetsGet167.uniform118 t gs
          · exact (hg.2 ⟨t,E⟩).elim
      · have H:=JointK17.phase e;omega
    · rcases priorExtra with (v|x|p|f)|⟨n,E⟩
      · have H:=V16K17.phase v;omega
      · have H:=XHK17.phase x;omega
      · have H:=PortXHK17.phase p;omega
      · have H:=FiveXHK17.phase f;omega
      · dsimp [PartitionK17.org,InputK17.org,Early146.mt] at E
        omega
    · obtain ⟨n,_,E⟩:=newExtra
      exfalso
      apply hg.2
      refine ⟨926576586044+1099511627776*n,?_⟩
      simp only [Rest28Shadow34.a, Rest28Shadow34.ad, edge22] at E ⊢
      omega
  · exact get _ live h rank
#print axioms pay
end ExceptTwoGet167
