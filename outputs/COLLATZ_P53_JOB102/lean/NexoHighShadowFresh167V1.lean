import Job38Positive2Delta
namespace HighShadowFresh167
open CentralBridge K16Q64 Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
def refineT (t : Nat) := 750800407656625739+1152921504606846976*t
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 2000
theorem offGuard (t : Nat) : ¬MinYRec167Gap6Direct.Guard (refineT t) := by
  rintro ⟨h,hh,v,eq⟩
  have B : MinYRec167Gap6Direct.bank.all (fun h => decide (1152921504606846976%h.m=0 ∧ 750800407656625739%h.m≠h.r%h.m))=true := by decide +kernel
  obtain ⟨M,N⟩ := of_decide_eq_true (List.all_eq_true.mp B h hh)
  have H := congrArg (fun n : Nat => n%h.m) eq
  change (750800407656625739+1152921504606846976*t)%h.m=(h.r+h.m*v)%h.m at H
  simp only [Nat.add_mod, Nat.mul_mod, M, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod] at H
  exact N H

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
            change 750800407656625739+1152921504606846976*t=4916263+8388608*s at H
            omega
          · obtain ⟨⟨q,hq,s,E⟩,_,_⟩ := h30
            have H : r=MinYRec167Gap6R39TerminalBank.refineT q s := same _ E
            have B : MinYRec167Gap6R39TerminalBank.bank.all (fun q => decide (1152921504606846976%q.m=0 ∧ 750800407656625739%q.m≠q.r%q.m))=true := by decide +kernel
            obtain ⟨M,N⟩ := of_decide_eq_true (List.all_eq_true.mp B q hq)
            have K := congrArg (fun n : Nat => n%q.m) H
            change (750800407656625739+1152921504606846976*t)%q.m=(q.r+q.m*s)%q.m at K
            simp only [Nat.add_mod, Nat.mul_mod, M, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod] at K
            exact N K
          · obtain ⟨⟨q,hq,s,E⟩,_,_⟩ := h31
            have H : r=MinYRec167Gap6R39ShadowSource.refineT q s := same _ E
            have Q : q=MinYRec167Gap6R39ShadowFresh.first := by
              simpa [MinYRec167Gap6R39ShadowSource.bank,MinYRec167Gap6R39ShadowFresh.first] using hq
            subst q
            change 750800407656625739+1152921504606846976*t=3844752259315912615+4611686018427387904*s at H
            omega

        · obtain ⟨⟨s,E⟩,_,_⟩:=h32
          have H : r=MinYRec167Gap6Shadow17Bridge.refineT s := same _ E
          change 750800407656625739+1152921504606846976*t=57556688323586420135+147573952589676412928*s at H
          omega
      · obtain ⟨⟨s,_,E⟩,_,_⟩:=h33
        have H : r=MinYRec167Gap6Charge20Endpoints.refineT s := same _ E
        change 750800407656625739+1152921504606846976*t=90047376807+1099511627776*s at H
        omega
    · obtain ⟨⟨q,s,E⟩,_,_⟩:=h36
      cases q
      · have H : r=MinYRec167Gap6Charge20Shadow997.refineT s := same _ E
        change 750800407656625739+1152921504606846976*t=99155111+268435456*s at H
        omega
      · have H : r=MinYRec167Gap6CrossCycle101.refineT s := same _ E
        change 750800407656625739+1152921504606846976*t=177358887+268435456*s at H
        omega
      · have H : r=MinYRec167Gap6CrossCycleInterval485.refineT s := same _ E
        change 750800407656625739+1152921504606846976*t=2689061805735+4398046511104*s at H
        omega
  · obtain ⟨⟨s,_,E⟩,_,_⟩:=h37
    have H : r=MinYRec167Gap6CrossCycleChain229.refineT s := same _ E
    change 750800407656625739+1152921504606846976*t=25699775305732007+72057594037927936*s at H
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
#print axioms after38
end HighShadowFresh167
