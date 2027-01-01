import Job50ExceptTwoDelta
namespace Target3ExactGet167
open Phase85Unweighted CentralBridge CollatzCharacterBridge.CoberturaInverted TerrasClock
open P53Balance (NewDown weights522)
open RebaseJointLast22GuardNo1873 (Delta)
open JointGate92V7Last22Guard (target3)
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def B : Prog := ⟨560477312294649,4627325525704704⟩
theorem phase (w : Nat) : B.at w%2048=1785 := by simp only [B,Prog.at];omega
theorem awayDelta (w : Nat) : ¬Delta (B.at w) := by
  intro h
  have P:=phase w
  rcases h with (v7|six|nine)|recent
  · have H:=PortV7TerminalWideUnion.candidatePhase _ v7;omega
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
theorem outside (w : Nat) (old : ¬Joint1001.Candidate (B.at w)) :
    ¬Rest28Triple.Candidate (B.at w) := by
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
    · exact awayDelta w delta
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
theorem paid (w : Nat) (get : Rest28Triple.Get (target3 w)) : Transfer (B.at w) := by
  apply Q19Exact.port (by decide +kernel) (by decide +kernel)
  intro i live old E
  subst i
  exact get _ live (outside w old) (AutoRank.sound weights522 ⟨5523098533456893,45598946227126272,B.a,B.d⟩ (by decide +kernel) w)
theorem uniform3(t : Nat) (get : Rest28Triple.Get (target3 t)) : Transfer (target3 t) := by
  have hp : Transfer ((⟨46706442691219,385610460475392⟩ : Prog).at t) :=
    Rest28Triple.pay (a:=5523098533456893) (d:=45598946227126272) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at];omega) (by decide +kernel) get
  have hr : Transfer ((⟨560477312294649,4627325525704704⟩ : Prog).at t) :=
    paid t get
  have hq : Transfer ((⟨147615423814227,1218719480020992⟩ : Prog).at t) :=
    Rest28Triple.pay (a:=5523098533456893) (d:=45598946227126272) (by decide +kernel) (by decide +kernel) (by dsimp [Prog.at];omega) (by decide +kernel) get
  have e0 := shift_meet (xp ⟨5523098533456893,45598946227126272⟩) 41 (xp ⟨46706442691219,385610460475392⟩) 4 (by decide +kernel) t
  rw [xp_at,xp_at] at e0
  have e1 := shift_meet (yp ⟨46706442691219,385610460475392⟩) 12 (xp ⟨560477312294649,4627325525704704⟩) 14 (by decide +kernel) t
  rw [yp_at,xp_at] at e1
  have e2 := shift_meet (yp ⟨560477312294649,4627325525704704⟩) 12 (xp ⟨147615423814227,1218719480020992⟩) 18 (by decide +kernel) t
  rw [yp_at,xp_at] at e2
  have e3 := shift_meet (yp ⟨147615423814227,1218719480020992⟩) 7 (yp ⟨5523098533456893,45598946227126272⟩) 36 (by decide +kernel) t
  rw [yp_at,yp_at] at e3
  exact fun hx => e3 (hq (e2 (hr (e1 (hp (e0 hx))))))
#print axioms uniform3
end Target3ExactGet167
