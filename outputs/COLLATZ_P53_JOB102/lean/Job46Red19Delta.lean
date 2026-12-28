import Job45CommonLow167Delta
namespace Red19Fresh167
open CentralBridge K16Q64 Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
def refineT (t : Nat) := 19+0*t
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
theorem offGuard (t : Nat) : ¬MinYRec167Gap6Direct.Guard (refineT t) := by
  rintro ⟨h,hh,v,eq⟩
  have B : MinYRec167Gap6Direct.bank.all (fun h => decide (0%h.m=0 ∧ 19%h.m≠h.r%h.m))=true := by decide +kernel
  obtain ⟨M,N⟩ := of_decide_eq_true (List.all_eq_true.mp B h hh)
  have H := congrArg (fun n : Nat => n%h.m) eq
  change (19+0*t)%h.m=(h.r+h.m*v)%h.m at H
  simp only [Nat.add_mod, Nat.mul_mod, M, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod] at H
  exact N H

theorem fresh (t : Nat) :
    LiveNow (A.at (MinYRec167Gap6Fresh.u (refineT t))) ∧
    ¬Job37CrossCycleChain229Delta.Updated (A.at (MinYRec167Gap6Fresh.u (refineT t))) := by
  let r := refineT t
  obtain ⟨L,R⟩ := MinYRec167Gap6Fresh.fresh r
  refine ⟨L,?_⟩
  have off := offGuard t
  have residue : r%64=19 := by unfold r refineT;omega
  have neq : r%64≠7 := by omega
  have same (s : Nat) (E : A.at (MinYRec167Gap6Fresh.u r)=A.at (MinYRec167Gap6Fresh.u s)) : r=s := by
    simp only [A,Prog.at,MinYRec167Gap6Fresh.u] at E
    omega
  intro h
  rcases h with h|h37
  · rcases h with h|h36
    · rcases h with h|h33
      · rcases h with h|h32
        · rcases h with (((((((old|h24)|h25)|h26)|h27)|h28)|h29)|h30)|h31
          · exact R old
          · obtain ⟨⟨s,G,E⟩,_,_⟩:=h24
            have H := same s E
            have G' : MinYRec167Gap6Direct.Guard r := by rw [H]; exact G
            exact off G'
          · obtain ⟨⟨s,E⟩,_,_⟩:=h25
            have P : (A.at (MinYRec167Gap6Fresh.u r))%2048=167 := by simp only [A,Prog.at];omega
            have Q : Q19Second.org (MinYRec695Chain83Active.t s)%2048=1021 := by
              unfold Q19Second.org Q19Second.u Q19Mask.org Q19Mask.w Rest28Shadow34.a Rest28Shadow34.ad
              omega
            change A.at (MinYRec167Gap6Fresh.u r)=Q19Second.org (MinYRec695Chain83Active.t s) at E
            rw [E] at P
            omega
          · obtain ⟨⟨s,E⟩,_,_⟩:=h26
            have H : r=MinYRec167Gap6OddInverse.refineT s := same _ E
            unfold MinYRec167Gap6OddInverse.refineT at H
            exact neq (by omega)
          · obtain ⟨⟨s,E⟩,_,_⟩:=h27
            have H : r=MinYRec167Gap6OddWide64.refineT s := same _ E
            unfold MinYRec167Gap6OddWide64.refineT at H
            exact neq (by omega)

          · obtain ⟨⟨q,hq,s,E⟩,_,_⟩ := h28
            have H : r=MinYRec167Gap6AstraBank.refineT q s := same _ E
            have B : MinYRec167Gap6AstraBank.bank.all (fun q => decide (q.r%64≠19))=true := by decide +kernel
            have N : q.r%64≠19 := of_decide_eq_true (List.all_eq_true.mp B q hq)
            unfold MinYRec167Gap6AstraBank.refineT at H
            exact N (by omega)
          · obtain ⟨⟨q,hq,s,E⟩,_,_⟩ := h29
            have H : r=MinYRec167Gap6R39Adjacent.refineT q s := same _ E
            have Q : q=MinYRec167Gap6R39Fresh.first := by
              simpa [MinYRec167Gap6R39Adjacent.bank,MinYRec167Gap6R39Fresh.first] using hq
            subst q
            change 19+0*t=4916263+8388608*s at H
            omega
          · obtain ⟨⟨q,hq,s,E⟩,_,_⟩ := h30
            have H : r=MinYRec167Gap6R39TerminalBank.refineT q s := same _ E
            have B : MinYRec167Gap6R39TerminalBank.bank.all (fun q => decide (8563149929305185241120016591865443846075199189533893755877880377146231408828936084877217013326408511145788673534042362646312145737663564393108163798340991417941883907551049136837598318257681383431807173911166657580897328677965415655611235202469472813638928845642441976442687786465119715770534597140034344314930227103920372908356142757081238592606736360760425674651558422129392877698404134196413562500042737635627211640731001596285819219649344045056%q.m=0 ∧ 19%q.m≠q.r%q.m))=true := by decide +kernel
            obtain ⟨M,N⟩ := of_decide_eq_true (List.all_eq_true.mp B q hq)
            have K := congrArg (fun n : Nat => n%q.m) H
            change (19+0*t)%q.m=(q.r+q.m*s)%q.m at K
            simp only [Nat.add_mod, Nat.mul_mod, M, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod] at K
            exact N K
          · obtain ⟨⟨q,hq,s,E⟩,_,_⟩ := h31
            have H : r=MinYRec167Gap6R39ShadowSource.refineT q s := same _ E
            have Q : q=MinYRec167Gap6R39ShadowFresh.first := by
              simpa [MinYRec167Gap6R39ShadowSource.bank,MinYRec167Gap6R39ShadowFresh.first] using hq
            subst q
            change 19+0*t=3844752259315912615+4611686018427387904*s at H
            omega

        · obtain ⟨⟨s,E⟩,_,_⟩:=h32
          have H : r=MinYRec167Gap6Shadow17Bridge.refineT s := same _ E
          change 19+0*t=57556688323586420135+147573952589676412928*s at H
          omega
      · obtain ⟨⟨s,_,E⟩,_,_⟩:=h33
        have H : r=MinYRec167Gap6Charge20Endpoints.refineT s := same _ E
        change 19+0*t=90047376807+1099511627776*s at H
        omega
    · obtain ⟨⟨q,s,E⟩,_,_⟩:=h36
      cases q
      · have H : r=MinYRec167Gap6Charge20Shadow997.refineT s := same _ E
        change 19+0*t=99155111+268435456*s at H
        omega
      · have H : r=MinYRec167Gap6CrossCycle101.refineT s := same _ E
        change 19+0*t=177358887+268435456*s at H
        omega
      · have H : r=MinYRec167Gap6CrossCycleInterval485.refineT s := same _ E
        change 19+0*t=2689061805735+4398046511104*s at H
        omega
  · obtain ⟨⟨s,_,E⟩,_,_⟩:=h37
    have H : r=MinYRec167Gap6CrossCycleChain229.refineT s := same _ E
    change 19+0*t=25699775305732007+72057594037927936*s at H
    omega
theorem witness :
    LiveNow (A.at (MinYRec167Gap6Fresh.u 19)) ∧
    ¬Job45CommonLow167Delta.Updated (A.at (MinYRec167Gap6Fresh.u 19)) := by
  obtain ⟨L,old⟩:=fresh 0
  change LiveNow (A.at (MinYRec167Gap6Fresh.u 19)) at L
  change ¬Job37CrossCycleChain229Delta.Updated (A.at (MinYRec167Gap6Fresh.u 19)) at old
  refine ⟨L,?_⟩
  have P : (A.at (MinYRec167Gap6Fresh.u 19))%2048=167 := by simp only [A,Prog.at];omega
  rintro ((((((((h|h38)|h39)|h40)|h41)|h42)|h43)|h44)|h45)
  · exact old h
  · rcases h38.1 with ⟨v,E⟩|⟨v,E⟩
    · have eq : 19=Positive2Active.t167 v := by
        unfold Job38Positive2Delta.origin167 at E
        simp only [A,Prog.at,MinYRec167Gap6Fresh.u,MinYRec167Gap6DirectActive.v] at E
        omega
      unfold Positive2Active.t167 at eq
      omega
    · rw [E] at P
      unfold Job38Positive2Delta.origin1021 Q19Second.org Q19Second.u Q19Mask.org Q19Mask.w Rest28Shadow34.a Rest28Shadow34.ad at P
      omega
  · rcases h39.1 with ⟨v,E⟩|⟨v,E⟩
    · have eq : 19=HighShadowActive.t167 v := by
        unfold Job39HighShadowDelta.origin167 at E
        simp only [A,Prog.at,MinYRec167Gap6Fresh.u,MinYRec167Gap6DirectActive.v] at E
        omega
      unfold HighShadowActive.t167 at eq
      omega
    · rw [E] at P
      unfold Job39HighShadowDelta.origin1021 Q19Second.org Q19Second.u Q19Mask.org Q19Mask.w Rest28Shadow34.a Rest28Shadow34.ad at P
      omega
  · obtain ⟨v,_,E⟩:=h40.1
    have eq : 19=HighShadow13Active.t167 v := by
      unfold Job40HighShadow13Delta.origin at E
      simp only [A,Prog.at,MinYRec167Gap6Fresh.u,MinYRec167Gap6DirectActive.v] at E
      omega
    unfold HighShadow13Active.t167 at eq
    omega
  · obtain ⟨v,E⟩:=h41.1
    rw [E] at P
    unfold Job41HighShadow9Delta.origin Q19Second.org Q19Second.u Q19Mask.org Q19Mask.w Rest28Shadow34.a Rest28Shadow34.ad at P
    omega
  · obtain ⟨v,_,E⟩:=h42.1
    have eq : 19=HighShadow167H9Active.t167 v := by
      unfold Job42HighShadow167H9Delta.origin at E
      simp only [A,Prog.at,MinYRec167Gap6Fresh.u,MinYRec167Gap6DirectActive.v] at E
      omega
    unfold HighShadow167H9Active.t167 at eq
    omega
  · obtain ⟨v,E⟩:=h43.1
    have eq : 19=MixedEvenActive167.t167 v := by
      unfold Job43MixedEven167Delta.origin at E
      simp only [A,Prog.at,MinYRec167Gap6Fresh.u,MinYRec167Gap6DirectActive.v] at E
      omega
    unfold MixedEvenActive167.t167 at eq
    omega
  · obtain ⟨v,E⟩:=h44.1
    have eq : 19=Low43Active167.t167 v := by
      unfold Job44Low43Delta.origin at E
      simp only [A,Prog.at,MinYRec167Gap6Fresh.u,MinYRec167Gap6DirectActive.v] at E
      omega
    unfold Low43Active167.t167 at eq
    omega
  · obtain ⟨v,hv,E⟩:=h45.1
    have eq : 19=CommonLowActive167.t167 v := by
      unfold Job45CommonLow167Delta.origin at E
      simp only [A,Prog.at,MinYRec167Gap6Fresh.u,MinYRec167Gap6DirectActive.v] at E
      omega
    unfold CommonLowActive167.t167 at eq
    omega
#print axioms witness
end Red19Fresh167
namespace Red19Replay
open Phase85Unweighted
theorem redSource (s : Nat) :
    CommonLowCut167.S.at (4+4096*s)=157630558877051972108709201125154053567240700573703191849892741638735913428463110743037+129862706139580183042931367022298931306021946337965465914857151129537855402706027941986304*s := by
  simp only [CommonLowCut167.S,Prog.at,Nat.mul_add,Nat.mul_assoc];omega
theorem redW (s : Nat) :
    CommonLowPhysical167.W.at (4+4096*s)=1514962055848151351081896096555862908380858744820410119717499430505487785162323930056263+1248089670383474972086922898974565363718959946176842903126041653165377738228253294913142784*s := by
  simp only [CommonLowPhysical167.W,Prog.at,Nat.mul_add,Nat.mul_assoc];omega
theorem redZ (s : Nat) :
    CommonLowPhysical167.Z.at (4+4096*s)=1514962055848151351081896096555862908380858744820410119717499430505487785162323930056257+1248089670383474972086922898974565363718959946176842903126041653165377738228253294913142784*s := by
  simp only [CommonLowPhysical167.Z,Prog.at,Nat.mul_add,Nat.mul_assoc];omega
#print axioms redSource
#print axioms redW
#print axioms redZ
end Red19Replay
namespace Job46Red19Delta
open CentralBridge CollatzCharacterBridge.CoberturaInverted
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
def origin (w : Nat) := K16Q64.A.at (MinYRec167Gap6DirectActive.v (CommonLowActive167.t167 (4+4096*w)))
def Support (i : Nat) := ∃ w, i=origin w
def Added (i : Nat) := Support i ∧ LiveNow i ∧ ¬Job45CommonLow167Delta.Updated i
def Updated (i : Nat) := Job45CommonLow167Delta.Updated i ∨ Added i
def RemainingCandidateLocal := Rest Updated
theorem paid (i : Nat) (hit : Added i) (get : Rest28Triple.Get i) : Transfer i := by
  obtain ⟨⟨w,rfl⟩,_,_⟩:=hit
  exact CommonLowActive167.paid167 (4+4096*w) get
private def Extension (i : Nat) : Prop :=
  LastEvenDelta.Added i ∨
  NexoR7Delta.Added i ∨
  RepairDelta.Added i ∨
  CompressionDelta.Added i ∨
  Forward1037Delta.Added i ∨
  Forward471Delta.Added i ∨
  ForwardDyadicDelta.Added i ∨
  ForwardDyadicComplementDelta.Added i ∨
  ForwardDyadic471Delta.Added i ∨
  Forward1175ThreeDelta.Added i ∨
  Forward1175NeighborDelta.Added i ∨
  Forward1175T24Delta.Added i ∨
  Forward1175V146Delta.Added i ∨
  Forward1175PointDelta.Added i ∨
  Forward1175V80Delta.Added i ∨
  Forward1175DifferenceFourSelectorDelta.Added i ∨
  BurdaThreeDelta.Added i ∨
  Forward1175DifferenceFourAdaptiveDelta.Added i ∨
  Forward1175DifferenceFourMinusDelta.Added i ∨
  BurdaAdjacentDelta.Added i ∨
  Forward1175InverseNineDelta.Added i ∨
  BurdaAdjacentEvenDelta.Added i ∨
  Nine1175H8Delta.Added i ∨
  BurdaRational13Delta.Added i ∨ BurdaHistorical13Delta.Added i ∨ BurdaCheap13Delta.Added i ∨ BurdaLow13Delta.Added i ∨
  Nine1175HighDelta.Added i ∨
  Nine1175TableDelta.Added i ∨
  Nine1175ReverseDelta.Added i ∨
  Nine1175EvenDelta.Added i ∨
  Nine1175Odd1Delta.Added i ∨
  BurdaDirectLowDelta.Added i ∨
  OddAllDyadicDelta.Added i ∨
  DyadicEvenOddDelta.Added i ∨
  MergeDyadicDelta.Added i ∨
  Q4EvenEndDelta.Added i ∨
  MultiOddBothDelta.Added i ∨
  Q8TripleDelta.Added i ∨
  QuadOddBothDelta.Added i ∨
  Q16EdgeDelta.Added i ∨
  GapBothDelta.Added i ∨
  GapMeetDelta.Added i ∨
  Q32Gap4Delta.Added i ∨
  Q64Gap4Delta.Added i ∨
  DyadicInverseDelta.Added i ∨
  WholeQ128Delta.Added i ∨
  EvenReturnMod1Delta.Added i ∨
  Mod3Mod16Delta.Added i ∨
  SignedBridge19Delta.Added i ∨
  SignedBridge19AdaptiveDelta.Added i ∨
  FacundoGapZeroDelta.Added i ∨
  SignedUniversalDelta.Added i ∨
  CrossInverse31Delta.Added i ∨
  CrossInverseV8Delta.Added i ∨
  CrossInverseR1R5Delta.Added i ∨
  CrossInverseR5FullDelta.Added i ∨
  Holdout81Delta.Added i ∨
  Bank108Delta.Added i ∨
  Signature340Delta.Added i ∨
  Refined201240Delta.Added i ∨
  CommonCore238Delta.Added i ∨
  Independent469Delta.Added i ∨
  Job20H200Delta.Added i ∨
  Job21Wide145Delta.Added i ∨
  Job22Wide198Delta.Added i ∨
  Job24Gap6DirectDelta.Added i ∨
  Job25Chain83Delta.Added i ∨
  Job26Gap6OddInverseDelta.Added i ∨
  Job27Wide64Delta.Added i ∨
  Job28AstraBankDelta.Added i ∨
  Job29R39AdjacentDelta.Added i ∨
  Job30R39TerminalBankDelta.Added i ∨
  Job31R39ShadowSourceDelta.Added i ∨
  Job32Shadow17BridgeDelta.Added i ∨
  Job33Charge20EndpointsDelta.Added i ∨
  Job34to36CrossCycleDelta.Added i ∨
  Job37CrossCycleChain229Delta.Added i ∨
  Job38Positive2Delta.Added i ∨
  Job39HighShadowDelta.Added i ∨
  Job40HighShadow13Delta.Added i ∨
  Job41HighShadow9Delta.Added i ∨
  Job42HighShadow167H9Delta.Added i ∨
  Job43MixedEven167Delta.Added i ∨
  Job44Low43Delta.Added i ∨
  Job45CommonLow167Delta.Added i ∨
  Added i

theorem preserve_all_cuts (i : Nat) :
    Updated i ↔ K16Rest28Q19LastThreeOneUnion.Candidate i ∨ Extension i := by
  simp only [Updated, Extension, or_assoc, Job45CommonLow167Delta.Updated, Job44Low43Delta.Updated, Job43MixedEven167Delta.Updated, Job42HighShadow167H9Delta.Updated, Job41HighShadow9Delta.Updated, Job40HighShadow13Delta.Updated, Job39HighShadowDelta.Updated, Job38Positive2Delta.Updated, Job37CrossCycleChain229Delta.Updated, Job34to36CrossCycleDelta.Updated, Job33Charge20EndpointsDelta.Updated, Job32Shadow17BridgeDelta.Updated, Job31R39ShadowSourceDelta.Updated, Job30R39TerminalBankDelta.Updated, Job29R39AdjacentDelta.Updated, Job28AstraBankDelta.Updated, Job27Wide64Delta.Updated, Job26Gap6OddInverseDelta.Updated, Job25Chain83Delta.Updated, Job24Gap6DirectDelta.Updated, Job22Wide198Delta.Updated, Job21Wide145Delta.Updated, Job20H200Delta.Updated, Independent469Delta.Updated,
    CommonCore238Delta.Updated,
    Refined201240Delta.Updated,
    Signature340Delta.Updated,
    Bank108Delta.Updated,
    Holdout81Delta.Updated,
    CrossInverseR5FullDelta.Updated,
    CrossInverseR1R5Delta.Updated,
    CrossInverseV8Delta.Updated,
    CrossInverse31Delta.Updated,
    SignedUniversalDelta.Updated, FacundoGapZeroDelta.Updated, SignedBridge19AdaptiveDelta.Updated,
    SignedBridge19Delta.Updated,
    Mod3Mod16Delta.Updated,
    EvenReturnMod1Delta.Updated,
    WholeQ128Delta.Updated,
    DyadicInverseDelta.Updated,
    Q64Gap4Delta.Updated,
    Q32Gap4Delta.Updated,
    GapMeetDelta.Updated,
    GapBothDelta.Updated,
    Q16EdgeDelta.Updated,
    QuadOddBothDelta.Updated,
    Q8TripleDelta.Updated,
    MultiOddBothDelta.Updated,
    Q4EvenEndDelta.Updated,
    MergeDyadicDelta.Updated,
    DyadicEvenOddDelta.Updated,
    OddAllDyadicDelta.Updated,
    BurdaDirectLowDelta.Updated,
    Nine1175Odd1Delta.Updated,
    Nine1175EvenDelta.Updated,
    Nine1175ReverseDelta.Updated,
    Nine1175TableDelta.Updated,
    Nine1175HighDelta.Updated,
    BurdaLow13Delta.Updated,
    LastEvenDelta.Updated,
    NexoR7Delta.Updated,
    RepairDelta.Updated,
    CompressionDelta.Updated,
    Forward1037Delta.Updated,
    Forward471Delta.Updated,
    ForwardDyadicDelta.Updated,
    ForwardDyadicComplementDelta.Updated,
    ForwardDyadic471Delta.Updated,
    Forward1175ThreeDelta.Updated,
    Forward1175NeighborDelta.Updated,
    Forward1175T24Delta.Updated,
    Forward1175V146Delta.Updated,
    Forward1175PointDelta.Updated,
    Forward1175V80Delta.Updated,
    Forward1175DifferenceFourSelectorDelta.Updated,
    BurdaThreeDelta.Updated,
    Forward1175DifferenceFourAdaptiveDelta.Updated,
    Forward1175DifferenceFourMinusDelta.Updated,
    BurdaAdjacentDelta.Updated,
    Forward1175InverseNineDelta.Updated,
    BurdaAdjacentEvenDelta.Updated,
    Nine1175H8Delta.Updated,
    BurdaRational13Delta.Updated, BurdaHistorical13Delta.Updated, BurdaCheap13Delta.Updated]

theorem restore_local (rem : RemainingCandidateLocal) : K17FirstTwo.Remaining0 := by
  apply LastEvenDelta.restoreWith Extension
  · intro i hit get
    rcases hit with a0 | a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8 | a9 | a10 | a11 | a12 | a13 | a14 | a15 | a16 | a17 | a18 | a19 | a20 | a21 | a22 | a23 | historical | cheap | low | extra0 | extra1 | extra2 | extra3 | extra4 | extra5 | extra6 | extra7 | extra8 | extra9 | extra10 | extra11 | extra12 | extra13 | extra14 | extra15 | extra16 | extra17 | extra18 | extra19 | extra20 | extra21 | signed | adaptive | gapZero | universal | cross31 | bankV8 | r15 | full5 | holdout | bank108 | signatures | refined | common | independent | job20 | job21 | job22 | gap6 | chain83 | inverse | wide64 | astra | r39 | terminal | shadow | shadow17 | charge20 | crossBatch | job37 | job38 | job39 | job40 | job41 | job42 | job43 | job44 | job45 | new
    · exact LastEvenDelta.paid i a0 get
    · exact NexoR7Delta.paid i a1 get
    · exact RepairDelta.paid i a2 get
    · exact CompressionDelta.paid i a3 get
    · obtain ⟨t,rfl⟩ := a4
      exact (Forward1037Delta.net t).2.2
    · exact Forward471Delta.paid i a5 get
    · exact ForwardDyadicDelta.paid i a6
    · exact ForwardDyadicComplementDelta.paid i a7
    · exact ForwardDyadic471Delta.paid i a8 get
    · exact Forward1175ThreeDelta.paid i a9
    · exact Forward1175NeighborDelta.paid i a10
    · exact Forward1175T24Delta.paid i a11
    · exact Forward1175V146Delta.paid i a12
    · exact Forward1175PointDelta.paid i a13
    · exact Forward1175V80Delta.paid i a14
    · exact Forward1175DifferenceFourSelectorDelta.paid i a15
    · exact BurdaThreeDelta.paid i a16
    · exact Forward1175DifferenceFourAdaptiveDelta.paid i a17
    · exact Forward1175DifferenceFourMinusDelta.paid i a18
    · exact BurdaAdjacentDelta.paid i a19
    · exact Forward1175InverseNineDelta.paid i a20
    · exact BurdaAdjacentEvenDelta.paid i a21
    · exact Nine1175H8Delta.paid i a22
    · exact BurdaRational13Delta.paid i a23
    · exact BurdaHistorical13Delta.paid i historical get
    · exact BurdaCheap13Delta.paid i cheap get
    · exact BurdaLow13Delta.paid i low get
    · exact Nine1175HighDelta.paid i extra0
    · exact Nine1175TableDelta.paid i extra1
    · exact Nine1175ReverseDelta.paid i extra2
    · exact Nine1175EvenDelta.paid i extra3
    · exact Nine1175Odd1Delta.paid i extra4
    · exact BurdaDirectLowDelta.paid i extra5
    · exact OddAllDyadicDelta.paid i extra6
    · exact DyadicEvenOddDelta.paid i extra7
    · exact MergeDyadicDelta.paid i extra8
    · exact Q4EvenEndDelta.paid i extra9
    · exact MultiOddBothDelta.paid i extra10
    · exact Q8TripleDelta.paid i extra11
    · exact QuadOddBothDelta.paid i extra12
    · exact Q16EdgeDelta.paid i extra13
    · exact GapBothDelta.paid i extra14
    · exact GapMeetDelta.paid i extra15
    · exact Q32Gap4Delta.paid i extra16
    · exact Q64Gap4Delta.paid i extra17
    · exact DyadicInverseDelta.paid i extra18
    · exact WholeQ128Delta.paid i extra19
    · exact EvenReturnMod1Delta.paid i extra20
    · exact Mod3Mod16Delta.paid i extra21
    · exact SignedBridge19Delta.paid i signed get
    · exact SignedBridge19AdaptiveDelta.paid i adaptive get
    · exact FacundoGapZeroDelta.paid i gapZero
    · exact SignedUniversalDelta.paid i universal
    · exact CrossInverse31Delta.paid i cross31 get
    · exact CrossInverseV8Delta.paid i bankV8 get
    · exact CrossInverseR1R5Delta.paid i r15 get
    · exact CrossInverseR5FullDelta.paid i full5 get
    · exact Holdout81Delta.paid i holdout get
    · exact Bank108Delta.paid i bank108 get
    · exact Signature340Delta.paid i signatures get
    · exact Refined201240Delta.paid i refined get
    · exact CommonCore238Delta.paid i common get
    · exact Independent469Delta.paid i independent get
    · exact Job20H200Delta.paid i job20 get
    · exact Job21Wide145Delta.paid i job21 get
    · exact Job22Wide198Delta.paid i job22 get
    · exact Job24Gap6DirectDelta.paid i gap6 get
    · exact Job25Chain83Delta.paid i chain83 get
    · exact Job26Gap6OddInverseDelta.paid i inverse get
    · exact Job27Wide64Delta.paid i wide64 get
    · exact Job28AstraBankDelta.paid i astra get
    · exact Job29R39AdjacentDelta.paid i r39 get
    · exact Job30R39TerminalBankDelta.paid i terminal get
    · exact Job31R39ShadowSourceDelta.paid i shadow get
    · exact Job32Shadow17BridgeDelta.paid i shadow17 get
    · exact Job33Charge20EndpointsDelta.paid i charge20 get
    · exact Job34to36CrossCycleDelta.paid i crossBatch get
    · exact Job37CrossCycleChain229Delta.paid i job37 get
    · exact Job38Positive2Delta.paid i job38 get
    · exact Job39HighShadowDelta.paid i job39 get
    · exact Job40HighShadow13Delta.paid i job40 get
    · exact Job41HighShadow9Delta.paid i job41 get
    · exact Job42HighShadow167H9Delta.paid i job42 get
    · exact Job43MixedEven167Delta.paid i job43 get
    · exact Job44Low43Delta.paid i job44 get
    · exact Job45CommonLow167Delta.paid i job45 get
    · exact paid i new get
  · intro i live out
    exact rem i live (fun hit => out ((preserve_all_cuts i).mp hit))

theorem restore (rem : RemainingCandidateLocal) : Job45CommonLow167Delta.RemainingCandidateLocal :=
  Job45CommonLow167Delta.convergence_iff_remaining.mp
    (K17FirstTwo.convergence_iff_remaining.mpr (restore_local rem))

theorem after_active : Job45CommonLow167Delta.RemainingCandidateLocal ↔ RemainingCandidateLocal :=
  ⟨fun rem i l o => rem i l (fun h => o (.inl h)),restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ RemainingCandidateLocal :=
  Job45CommonLow167Delta.convergence_iff_remaining.trans after_active



theorem exact_delta_after_active (i : Nat) :
    (LiveNow i ∧ ¬Job45CommonLow167Delta.Updated i ∧ Updated i) ↔ Added i := by
  constructor
  · rintro ⟨_,outside,old|hit⟩
    · exact (outside old).elim
    · exact hit
  · intro hit
    exact ⟨hit.2.1,hit.2.2,.inr hit⟩

theorem witness : Added (origin 0) := by
  refine ⟨⟨0,rfl⟩,?_⟩
  exact Red19Fresh167.witness
#print axioms witness
end Job46Red19Delta
