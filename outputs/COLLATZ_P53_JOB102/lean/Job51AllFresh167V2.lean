import Job51AllActive167V2
namespace CommonAllFresh167
open CentralBridge K16Q64 Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
def refineT (t : Nat) := 235418044518+0*t
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
theorem offGuard (t : Nat) : ¬MinYRec167Gap6Direct.Guard (refineT t) := by
  rintro ⟨h,hh,v,eq⟩
  have B : MinYRec167Gap6Direct.bank.all (fun h => decide (0%h.m=0 ∧ 235418044518%h.m≠h.r%h.m))=true := by decide +kernel
  obtain ⟨M,N⟩ := of_decide_eq_true (List.all_eq_true.mp B h hh)
  have H := congrArg (fun n : Nat => n%h.m) eq
  change (235418044518+0*t)%h.m=(h.r+h.m*v)%h.m at H
  simp only [Nat.add_mod, Nat.mul_mod, M, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod] at H
  exact N H

theorem fresh (t : Nat) :
    LiveNow (A.at (MinYRec167Gap6Fresh.u (refineT t))) ∧
    ¬Job37CrossCycleChain229Delta.Updated (A.at (MinYRec167Gap6Fresh.u (refineT t))) := by
  let r := refineT t
  obtain ⟨L,R⟩ := MinYRec167Gap6Fresh.fresh r
  refine ⟨L,?_⟩
  have off := offGuard t
  have residue : r%64=38 := by unfold r refineT;omega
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
            have B : MinYRec167Gap6AstraBank.bank.all (fun q => decide (q.r%64≠38))=true := by decide +kernel
            have N : q.r%64≠38 := of_decide_eq_true (List.all_eq_true.mp B q hq)
            unfold MinYRec167Gap6AstraBank.refineT at H
            exact N (by omega)
          · obtain ⟨⟨q,hq,s,E⟩,_,_⟩ := h29
            have H : r=MinYRec167Gap6R39Adjacent.refineT q s := same _ E
            have Q : q=MinYRec167Gap6R39Fresh.first := by
              simpa [MinYRec167Gap6R39Adjacent.bank,MinYRec167Gap6R39Fresh.first] using hq
            subst q
            change 235418044518+0*t=4916263+8388608*s at H
            omega
          · obtain ⟨⟨q,hq,s,E⟩,_,_⟩ := h30
            have H : r=MinYRec167Gap6R39TerminalBank.refineT q s := same _ E
            have B : MinYRec167Gap6R39TerminalBank.bank.all (fun q => decide (8563149929305185241120016591865443846075199189533893755877880377146231408828936084877217013326408511145788673534042362646312145737663564393108163798340991417941883907551049136837598318257681383431807173911166657580897328677965415655611235202469472813638928845642441976442687786465119715770534597140034344314930227103920372908356142757081238592606736360760425674651558422129392877698404134196413562500042737635627211640731001596285819219649344045056%q.m=0 ∧ 235418044518%q.m≠q.r%q.m))=true := by decide +kernel
            obtain ⟨M,N⟩ := of_decide_eq_true (List.all_eq_true.mp B q hq)
            have K := congrArg (fun n : Nat => n%q.m) H
            change (235418044518+0*t)%q.m=(q.r+q.m*s)%q.m at K
            simp only [Nat.add_mod, Nat.mul_mod, M, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod] at K
            exact N K
          · obtain ⟨⟨q,hq,s,E⟩,_,_⟩ := h31
            have H : r=MinYRec167Gap6R39ShadowSource.refineT q s := same _ E
            have Q : q=MinYRec167Gap6R39ShadowFresh.first := by
              simpa [MinYRec167Gap6R39ShadowSource.bank,MinYRec167Gap6R39ShadowFresh.first] using hq
            subst q
            change 235418044518+0*t=3844752259315912615+4611686018427387904*s at H
            omega

        · obtain ⟨⟨s,E⟩,_,_⟩:=h32
          have H : r=MinYRec167Gap6Shadow17Bridge.refineT s := same _ E
          change 235418044518+0*t=57556688323586420135+147573952589676412928*s at H
          omega
      · obtain ⟨⟨s,_,E⟩,_,_⟩:=h33
        have H : r=MinYRec167Gap6Charge20Endpoints.refineT s := same _ E
        change 235418044518+0*t=90047376807+1099511627776*s at H
        omega
    · obtain ⟨⟨q,s,E⟩,_,_⟩:=h36
      cases q
      · have H : r=MinYRec167Gap6Charge20Shadow997.refineT s := same _ E
        change 235418044518+0*t=99155111+268435456*s at H
        omega
      · have H : r=MinYRec167Gap6CrossCycle101.refineT s := same _ E
        change 235418044518+0*t=177358887+268435456*s at H
        omega
      · have H : r=MinYRec167Gap6CrossCycleInterval485.refineT s := same _ E
        change 235418044518+0*t=2689061805735+4398046511104*s at H
        omega
  · obtain ⟨⟨s,_,E⟩,_,_⟩:=h37
    have H : r=MinYRec167Gap6CrossCycleChain229.refineT s := same _ E
    change 235418044518+0*t=25699775305732007+72057594037927936*s at H
    omega
theorem witness :
    LiveNow (A.at (MinYRec167Gap6Fresh.u 235418044518)) ∧
    ¬Job46Red19Delta.Updated (A.at (MinYRec167Gap6Fresh.u 235418044518)) := by
  obtain ⟨L,old⟩:=fresh 0
  change LiveNow (A.at (MinYRec167Gap6Fresh.u 235418044518)) at L
  change ¬Job37CrossCycleChain229Delta.Updated (A.at (MinYRec167Gap6Fresh.u 235418044518)) at old
  refine ⟨L,?_⟩
  have P : (A.at (MinYRec167Gap6Fresh.u 235418044518))%2048=167 := by simp only [A,Prog.at];omega
  rintro (((((((((h|h38)|h39)|h40)|h41)|h42)|h43)|h44)|h45)|h46)
  · exact old h
  · rcases h38.1 with ⟨v,E⟩|⟨v,E⟩
    · have eq : 235418044518=Positive2Active.t167 v := by
        unfold Job38Positive2Delta.origin167 at E
        simp only [A,Prog.at,MinYRec167Gap6Fresh.u,MinYRec167Gap6DirectActive.v] at E
        omega
      unfold Positive2Active.t167 at eq
      omega
    · rw [E] at P
      unfold Job38Positive2Delta.origin1021 Q19Second.org Q19Second.u Q19Mask.org Q19Mask.w Rest28Shadow34.a Rest28Shadow34.ad at P
      omega
  · rcases h39.1 with ⟨v,E⟩|⟨v,E⟩
    · have eq : 235418044518=HighShadowActive.t167 v := by
        unfold Job39HighShadowDelta.origin167 at E
        simp only [A,Prog.at,MinYRec167Gap6Fresh.u,MinYRec167Gap6DirectActive.v] at E
        omega
      unfold HighShadowActive.t167 at eq
      omega
    · rw [E] at P
      unfold Job39HighShadowDelta.origin1021 Q19Second.org Q19Second.u Q19Mask.org Q19Mask.w Rest28Shadow34.a Rest28Shadow34.ad at P
      omega
  · obtain ⟨v,_,E⟩:=h40.1
    have eq : 235418044518=HighShadow13Active.t167 v := by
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
    have eq : 235418044518=HighShadow167H9Active.t167 v := by
      unfold Job42HighShadow167H9Delta.origin at E
      simp only [A,Prog.at,MinYRec167Gap6Fresh.u,MinYRec167Gap6DirectActive.v] at E
      omega
    unfold HighShadow167H9Active.t167 at eq
    omega
  · obtain ⟨v,E⟩:=h43.1
    have eq : 235418044518=MixedEvenActive167.t167 v := by
      unfold Job43MixedEven167Delta.origin at E
      simp only [A,Prog.at,MinYRec167Gap6Fresh.u,MinYRec167Gap6DirectActive.v] at E
      omega
    unfold MixedEvenActive167.t167 at eq
    omega
  · obtain ⟨v,E⟩:=h44.1
    have eq : 235418044518=Low43Active167.t167 v := by
      unfold Job44Low43Delta.origin at E
      simp only [A,Prog.at,MinYRec167Gap6Fresh.u,MinYRec167Gap6DirectActive.v] at E
      omega
    unfold Low43Active167.t167 at eq
    omega
  · obtain ⟨v,_,E⟩:=h45.1
    have eq : 235418044518=CommonLowActive167.t167 v := by
      unfold Job45CommonLow167Delta.origin at E
      simp only [A,Prog.at,MinYRec167Gap6Fresh.u,MinYRec167Gap6DirectActive.v] at E
      omega
    unfold CommonLowActive167.t167 at eq
    omega
  · obtain ⟨v,E⟩:=h46.1
    have eq : 235418044518=CommonLowActive167.t167 (4+4096*v) := by
      unfold Job46Red19Delta.origin at E
      simp only [A,Prog.at,MinYRec167Gap6Fresh.u,MinYRec167Gap6DirectActive.v] at E
      omega
    unfold CommonLowActive167.t167 at eq
    omega
theorem witnessAfter :
    LiveNow (A.at (MinYRec167Gap6Fresh.u 235418044518)) ∧
    ¬Job47Common75Delta.Updated (A.at (MinYRec167Gap6Fresh.u 235418044518)) := by
  obtain ⟨L,old⟩:=witness
  refine ⟨L,?_⟩
  rintro (h|h)
  · exact old h
  · obtain ⟨⟨v,hg,E⟩,_,_⟩:=h
    have eq : 235418044518=v := by
      unfold Job47Common75Delta.origin Common75Active167.t167 at E
      simp only [A,Prog.at,MinYRec167Gap6Fresh.u,MinYRec167Gap6DirectActive.v] at E
      omega
    exact hg (by omega)
theorem finalWitness :
    LiveNow (A.at (MinYRec167Gap6Fresh.u 235418044518)) ∧
    ¬Job48CommonDeepDelta.Updated (A.at (MinYRec167Gap6Fresh.u 235418044518)) := by
  obtain ⟨L,old⟩:=witnessAfter
  refine ⟨L,?_⟩
  rintro (h|h)
  · exact old h
  · obtain ⟨⟨v,hg,E⟩,_,_⟩:=h
    have eq : 235418044518=v := by
      unfold Job48CommonDeepDelta.origin Common75Active167.t167 at E
      simp only [A,Prog.at,MinYRec167Gap6Fresh.u,MinYRec167Gap6DirectActive.v] at E
      omega
    subst v
    exact hg (by decide +kernel)
theorem finalAfter :
    LiveNow (A.at (MinYRec167Gap6Fresh.u 235418044518)) ∧
    ¬Job49CommonHistoricDelta.Updated (A.at (MinYRec167Gap6Fresh.u 235418044518)) := by
  obtain ⟨L,old⟩:=finalWitness
  refine ⟨L,?_⟩
  rintro (h|h)
  · exact old h
  · obtain ⟨⟨v,hg,E⟩,_,_⟩:=h
    have eq : 235418044518=v := by
      unfold Job49CommonHistoricDelta.origin Common75Active167.t167 at E
      simp only [A,Prog.at,MinYRec167Gap6Fresh.u,MinYRec167Gap6DirectActive.v] at E
      omega
    subst v
    have R : Common75Cut167.S.at 235418044518 %70368744177664=34336487599101 := by decide +kernel
    obtain ⟨n,h|h|h|h|h⟩:=hg <;> rw [h] at R
    all_goals simp only [JointGate92V7Last22Guard.target,JointGate92V7Last22Guard.target6,JointGate92V7Last22Guard.target54,JointGate92V7Last22Guard.target86,JointGate92V7Last22Guard.target118] at R <;> omega
theorem finalAll :
    LiveNow (A.at (MinYRec167Gap6Fresh.u 235418044518)) ∧
    ¬Job50ExceptTwoDelta.Updated (A.at (MinYRec167Gap6Fresh.u 235418044518)) := by
  obtain ⟨L,old⟩:=finalAfter
  refine ⟨L,?_⟩
  rintro (h|h)
  · exact old h
  · obtain ⟨⟨v,hg,E⟩,_,_⟩:=h
    have eq : 235418044518=v := by
      unfold Job50ExceptTwoDelta.origin Common75Active167.t167 at E
      simp only [A,Prog.at,MinYRec167Gap6Fresh.u,MinYRec167Gap6DirectActive.v] at E
      omega
    subst v
    exact hg.1 ⟨40921302718054014556730365335163605037813676363796556748543916695014912459817779,by decide +kernel⟩
#print axioms finalAll
end CommonAllFresh167
