import Job41HighShadow9Delta
namespace HighShadow167H9Fresh
open CentralBridge K16Q64 Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
def refineT (t : Nat) := 75+512*t
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 2000
theorem avoid (m r t v : Nat) (N : 75%Nat.gcd 512 m≠r%Nat.gcd 512 m) :
    75+512*t≠r+m*v := by
  intro eq
  let g := Nat.gcd 512 m
  have M : 512%g=0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left 512 m)
  have D : m%g=0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right 512 m)
  have H := congrArg (fun n : Nat => n%g) eq
  change (75+512*t)%g=(r+m*v)%g at H
  simp only [Nat.add_mod,Nat.mul_mod,M,D,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] at H
  exact N H
theorem offGuard (t : Nat) : ¬MinYRec167Gap6Direct.Guard (refineT t) := by
  rintro ⟨h,hh,v,eq⟩
  have B : MinYRec167Gap6Direct.bank.all (fun h => decide (75%Nat.gcd 512 h.m≠h.r%Nat.gcd 512 h.m))=true := by decide +kernel
  exact avoid h.m h.r t v (of_decide_eq_true (List.all_eq_true.mp B h hh)) eq

theorem fresh (t : Nat) :
    LiveNow (A.at (MinYRec167Gap6Fresh.u (refineT t))) ∧
    ¬Job37CrossCycleChain229Delta.Updated (A.at (MinYRec167Gap6Fresh.u (refineT t))) := by
  let r := refineT t
  obtain ⟨L,R⟩ := MinYRec167Gap6Fresh.fresh r
  refine ⟨L,?_⟩
  have off := offGuard t
  have residue : r%64=11 := by unfold r refineT;omega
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
            have B : MinYRec167Gap6AstraBank.bank.all (fun q => decide (q.r%64≠11))=true := by decide +kernel
            have N : q.r%64≠11 := of_decide_eq_true (List.all_eq_true.mp B q hq)
            unfold MinYRec167Gap6AstraBank.refineT at H
            exact N (by omega)
          · obtain ⟨⟨q,hq,s,E⟩,_,_⟩ := h29
            have H : r=MinYRec167Gap6R39Adjacent.refineT q s := same _ E
            have Q : q=MinYRec167Gap6R39Fresh.first := by
              simpa [MinYRec167Gap6R39Adjacent.bank,MinYRec167Gap6R39Fresh.first] using hq
            subst q
            change 75+512*t=4916263+8388608*s at H
            omega
          · obtain ⟨⟨q,hq,s,E⟩,_,_⟩ := h30
            have H : r=MinYRec167Gap6R39TerminalBank.refineT q s := same _ E
            have B : MinYRec167Gap6R39TerminalBank.bank.all (fun q => decide (75%Nat.gcd 512 q.m≠q.r%Nat.gcd 512 q.m))=true := by decide +kernel
            exact avoid q.m q.r t s (of_decide_eq_true (List.all_eq_true.mp B q hq)) H
          · obtain ⟨⟨q,hq,s,E⟩,_,_⟩ := h31
            have H : r=MinYRec167Gap6R39ShadowSource.refineT q s := same _ E
            have Q : q=MinYRec167Gap6R39ShadowFresh.first := by
              simpa [MinYRec167Gap6R39ShadowSource.bank,MinYRec167Gap6R39ShadowFresh.first] using hq
            subst q
            change 75+512*t=3844752259315912615+4611686018427387904*s at H
            omega

        · obtain ⟨⟨s,E⟩,_,_⟩:=h32
          have H : r=MinYRec167Gap6Shadow17Bridge.refineT s := same _ E
          change 75+512*t=57556688323586420135+147573952589676412928*s at H
          omega
      · obtain ⟨⟨s,_,E⟩,_,_⟩:=h33
        have H : r=MinYRec167Gap6Charge20Endpoints.refineT s := same _ E
        change 75+512*t=90047376807+1099511627776*s at H
        omega
    · obtain ⟨⟨q,s,E⟩,_,_⟩:=h36
      cases q
      · have H : r=MinYRec167Gap6Charge20Shadow997.refineT s := same _ E
        change 75+512*t=99155111+268435456*s at H
        omega
      · have H : r=MinYRec167Gap6CrossCycle101.refineT s := same _ E
        change 75+512*t=177358887+268435456*s at H
        omega
      · have H : r=MinYRec167Gap6CrossCycleInterval485.refineT s := same _ E
        change 75+512*t=2689061805735+4398046511104*s at H
        omega
  · obtain ⟨⟨s,_,E⟩,_,_⟩:=h37
    have H : r=MinYRec167Gap6CrossCycleChain229.refineT s := same _ E
    change 75+512*t=25699775305732007+72057594037927936*s at H
    omega
theorem after38 (t : Nat) :
    LiveNow (A.at (MinYRec167Gap6Fresh.u (refineT t))) ∧
    ¬Job38Positive2Delta.Updated (A.at (MinYRec167Gap6Fresh.u (refineT t))) := by
  obtain ⟨L,old⟩:=fresh t
  refine ⟨L,?_⟩
  rintro (h|h)
  · exact old h
  · rcases h.1 with ⟨v,E⟩|⟨v,E⟩
    · have eq : refineT t=Positive2Active.t167 v := by
        unfold Job38Positive2Delta.origin167 at E
        simp only [A,Prog.at,MinYRec167Gap6Fresh.u,MinYRec167Gap6DirectActive.v] at E
        omega
      have g : refineT t%64=11 := by unfold refineT;omega
      rw [eq] at g
      unfold Positive2Active.t167 at g
      omega
    · have p : (A.at (MinYRec167Gap6Fresh.u (refineT t)))%2048=167 := by simp only [A,Prog.at];omega
      rw [E] at p
      unfold Job38Positive2Delta.origin1021 Q19Second.org Q19Second.u Q19Mask.org Q19Mask.w Rest28Shadow34.a Rest28Shadow34.ad at p
      omega
def off39 (t : Nat) : Prop := t%2251799813685248≠1466407046204347
theorem after39 (t : Nat) (hoff : off39 t) :
    LiveNow (A.at (MinYRec167Gap6Fresh.u (refineT t))) ∧
    ¬Job39HighShadowDelta.Updated (A.at (MinYRec167Gap6Fresh.u (refineT t))) := by
  obtain ⟨L,old⟩:=after38 t
  refine ⟨L,?_⟩
  rintro (h|h)
  · exact old h
  · rcases h.1 with ⟨v,E⟩|⟨v,E⟩
    · have eq : refineT t=HighShadowActive.t167 v := by
        unfold Job39HighShadowDelta.origin167 at E
        simp only [A,Prog.at,MinYRec167Gap6Fresh.u,MinYRec167Gap6DirectActive.v] at E
        omega
      unfold refineT HighShadowActive.t167 at eq
      unfold off39 at hoff
      omega
    · have p : (A.at (MinYRec167Gap6Fresh.u (refineT t)))%2048=167 := by simp only [A,Prog.at];omega
      rw [E] at p
      unfold Job39HighShadowDelta.origin1021 Q19Second.org Q19Second.u Q19Mask.org Q19Mask.w Rest28Shadow34.a Rest28Shadow34.ad at p
      omega
def off40 (t : Nat) : Prop := t%16≠11
theorem after40 (t : Nat) (hoff : off40 t) :
    LiveNow (A.at (MinYRec167Gap6Fresh.u (refineT t))) ∧
    ¬Job40HighShadow13Delta.Updated (A.at (MinYRec167Gap6Fresh.u (refineT t))) := by
  have H39 : off39 t := by
    unfold off39 off40 at *
    omega
  obtain ⟨L,old⟩:=after39 t H39
  refine ⟨L,?_⟩
  rintro (h|h)
  · exact old h
  · obtain ⟨v,_,E⟩:=h.1
    have eq : refineT t=HighShadow13Active.t167 v := by
      unfold Job40HighShadow13Delta.origin at E
      simp only [A,Prog.at,MinYRec167Gap6Fresh.u,MinYRec167Gap6DirectActive.v] at E
      omega
    unfold refineT HighShadow13Active.t167 at eq
    unfold off40 at hoff
    omega
theorem after41 (t : Nat) (hoff : off40 t) :
    LiveNow (A.at (MinYRec167Gap6Fresh.u (refineT t))) ∧
    ¬Job41HighShadow9Delta.Updated (A.at (MinYRec167Gap6Fresh.u (refineT t))) := by
  obtain ⟨L,old⟩:=after40 t hoff
  refine ⟨L,?_⟩
  rintro (h|h)
  · exact old h
  · obtain ⟨v,E⟩:=h.1
    have p : (A.at (MinYRec167Gap6Fresh.u (refineT t)))%2048=167 := by simp only [A,Prog.at];omega
    rw [E] at p
    unfold Job41HighShadow9Delta.origin Q19Second.org Q19Second.u Q19Mask.org Q19Mask.w Rest28Shadow34.a Rest28Shadow34.ad at p
    omega
#print axioms after41
end HighShadow167H9Fresh
