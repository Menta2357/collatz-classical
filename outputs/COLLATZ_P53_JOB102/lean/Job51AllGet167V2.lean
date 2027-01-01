import Job51EdgeAllowedGet167V2
namespace CommonAllGet167
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522)
open Common75Cut167
open JointGate92V7Last22Guard (target target3 target6 target54 target86 target118 edge22)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
theorem pay (w : Nat) (get : Rest28Triple.Get (A.at w)) : Transfer (S.at w) := by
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
      · obtain ⟨t,E⟩:=J22Rest20Phase33FiveLeaf.bridge_subset _ j
        rw [E] at gs ⊢
        exact EdgeSpecialGet167.five t gs
      · obtain ⟨t,E⟩:=j
        rw [E] at gs ⊢
        exact EdgeSpecialGet167.five t gs
      · obtain ⟨t,g,E⟩:=j
        rw [E] at gs ⊢
        exact EdgeSpecialGet167.q64 t g gs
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
        · rcases recent with ((⟨t,_,E⟩|⟨t,E⟩)|⟨t,E⟩|⟨t,E⟩|⟨t,E⟩|⟨t,E⟩)|⟨t,g,E⟩
          · exact pay0 t E
          · rw [E] at gs ⊢; exact Target3ExactGet167.uniform3 t gs
          · exact pay6 t E
          · rw [E] at gs ⊢; exact HistoricTargetsGet167.uniform54 t gs
          · rw [E] at gs ⊢; exact HistoricTargetsGet167.uniform86 t gs
          · rw [E] at gs ⊢; exact HistoricTargetsGet167.uniform118 t gs
          · rw [E] at gs ⊢; exact EdgeAllowedGet167.uniform t g gs
      · have H:=JointK17.phase e;omega
    · rcases priorExtra with (v|x|p|f)|⟨n,E⟩
      · have H:=V16K17.phase v;omega
      · have H:=XHK17.phase x;omega
      · have H:=PortXHK17.phase p;omega
      · have H:=FiveXHK17.phase f;omega
      · dsimp [PartitionK17.org,InputK17.org,Early146.mt] at E
        omega
    · obtain ⟨n,g,E⟩:=newExtra
      rw [E] at gs ⊢
      exact Rest28Triple.route n (Rest28Triple.bridge g) gs
  · exact get _ live h rank
#print axioms pay
end CommonAllGet167
