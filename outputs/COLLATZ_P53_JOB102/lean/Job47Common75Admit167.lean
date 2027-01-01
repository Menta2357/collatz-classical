import Job47Common75Cut167
namespace Common75Admit167
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted
open P53Balance (NewDown weights522)
open RebaseJointLast22GuardNo1873 (Delta)
open Common75Cut167
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
theorem residueFormula (w : Nat) : S.at w%8192=(7165+6144*(w%4))%8192 := by
  have R : S.a%8192=7165 := by decide +kernel
  have D : S.d%8192=6144 := by decide +kernel
  change (S.a+S.d*w)%8192=_
  calc
    (S.a+S.d*w)%8192 = (S.a%8192+(S.d*w)%8192)%8192 := Nat.add_mod ..
    _ = (7165+(6144*(w%8192))%8192)%8192 := by rw [R,Nat.mul_mod,D]
    _ = (7165+6144*(w%4))%8192 := by omega
theorem residue (w : Nat) (hg : w%4≠2) : S.at w%8192≠3069 := by
  rw [residueFormula];omega
theorem phase (w : Nat) : S.at w%2048=1021 := by
  have R : S.a%2048=1021 := by decide +kernel
  have D : S.d%2048=0 := by decide +kernel
  change (S.a+S.d*w)%2048=1021
  calc
    (S.a+S.d*w)%2048 = (S.a%2048+(S.d*w)%2048)%2048 := Nat.add_mod ..
    _ = 1021 := by rw [R,Nat.mul_mod,D]; simp
theorem awayDelta (w : Nat) (hg : w%4≠2) : ¬Delta (S.at w) := by
  intro h
  have R:=residue w hg
  have P:=phase w
  rcases h with (v7|six|nine)|recent
  · have H:=MixedEvenAdmit167.portV7 _ v7;omega
  · obtain ⟨p,t,E⟩:=six
    cases p <;> simp only [SixGate.origin] at E <;> omega
  · obtain ⟨p,t,E⟩:=nine
    cases p <;> simp only [RankGate.origin] at E <;> omega
  · rcases recent with ((⟨t,_,E⟩|⟨t,E⟩)|⟨t,E⟩|⟨t,E⟩|⟨t,E⟩|⟨t,E⟩)|⟨t,_,E⟩
    all_goals simp only [JointGate92V7Bridge6_22.target, JointGate92V7Bridge6_22.target3,
      JointGate92V7Bridge6_22.target6, JointGate92V7Bridge6_22.target54,
      JointGate92V7Bridge6_22.target86, JointGate92V7Bridge6_22.target118,
      JointGate92V7Last22Guard.edge22] at E
    all_goals omega
theorem outside (w : Nat) (hg : w%4≠2) (old : ¬Joint1001.Candidate (S.at w)) :
    ¬Rest28Triple.Candidate (S.at w) := by
  have R:=residue w hg
  have P:=phase w
  rintro ((prior|priorExtra)|newExtra)
  · rcases prior with ((((c|j)|j|j)|delta)|e)
    · rcases LTwoK17.splitAll c with x|y
      · exact old x
      · have H:=LTwoK17.phaseAll y;omega
    · obtain ⟨r,t,hr,_,E⟩:=j
      simp [J22Rest20Lag3K17Bridge.selected] at hr
      rcases hr with rfl|rfl <;> unfold J22Rest20Lag3K17Bridge.a J22Rest20Lag3K17Bridge.ad JointGate92V7Last22Guard.edge22 at E <;> omega
    · obtain ⟨t,E⟩:=j
      unfold J22Rest20Phase33FiveLeaf.a J22Rest20Phase33FiveLeaf.ad at E
      omega
    · obtain ⟨t,_,E⟩:=j
      unfold J22Rest28Phase33Q64.a J22Rest28Phase33Q64.ad at E
      omega
    · exact awayDelta w hg delta
    · have H:=JointK17.phase e;omega
  · rcases priorExtra with (v|x|p|f)|⟨n,E⟩
    · have H:=V16K17.phase v;omega
    · have H:=XHK17.phase x;omega
    · have H:=PortXHK17.phase p;omega
    · have H:=FiveXHK17.phase f;omega
    · dsimp [PartitionK17.org,InputK17.org,Early146.mt] at E
      omega
  · obtain ⟨n,_,E⟩:=newExtra
    unfold Rest28Shadow34.a Rest28Shadow34.ad at E
    omega
theorem paid (w : Nat) (hg : w%4≠2) (get : Rest28Triple.Get (A.at w)) : Transfer (S.at w) := by
  apply Q19Exact.port leaf sep
  intro i live old E
  subst i
  exact get _ live (outside w hg old) (AutoRank.sound weights522 ⟨A.a,A.d,S.a,S.d⟩ rank w)
#print axioms paid
end Common75Admit167
