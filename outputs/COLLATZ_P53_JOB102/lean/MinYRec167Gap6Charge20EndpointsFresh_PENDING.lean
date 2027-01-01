import Job32Shadow17BridgeDelta
import MinYRec167Gap6Charge20Endpoints_PENDING
namespace MinYRec167Gap6Charge20EndpointsFresh
open CentralBridge K16Q64 Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open MinYRec167Gap6Charge20Endpoints
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
theorem offGuard (t : Nat) : ¬MinYRec167Gap6Direct.Guard (refineT t) := by
  rintro ⟨h,hh,v,eq⟩
  have B : MinYRec167Gap6Direct.bank.all (fun h => decide (1099511627776%h.m=0 ∧ 90047376807%h.m≠h.r%h.m))=true := by decide +kernel
  obtain ⟨M,N⟩ := of_decide_eq_true (List.all_eq_true.mp B h hh)
  have H := congrArg (fun n : Nat => n%h.m) eq
  change (90047376807+1099511627776*t)%h.m=(h.r+h.m*v)%h.m at H
  simp only [Nat.add_mod, Nat.mul_mod, M, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod] at H
  exact N H

def off32 (t : Nat) : Prop := t%134217728≠52347503
theorem fresh (t : Nat) (hoff : off32 t) :
    LiveNow (A.at (MinYRec167Gap6Fresh.u (refineT t))) ∧
    ¬Job32Shadow17BridgeDelta.Updated (A.at (MinYRec167Gap6Fresh.u (refineT t))) := by
  let r := refineT t
  obtain ⟨L,R⟩ := MinYRec167Gap6Fresh.fresh r
  refine ⟨L,?_⟩
  have off := offGuard t
  have residue : r%64=39 := by unfold r refineT;omega
  have neq : r%64≠7 := by omega
  have same (s : Nat) (E : A.at (MinYRec167Gap6Fresh.u r)=A.at (MinYRec167Gap6Fresh.u s)) : r=s := by
    simp only [A,Prog.at,MinYRec167Gap6Fresh.u] at E
    omega
  intro h
  rcases h with h|h32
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
      have B : MinYRec167Gap6AstraBank.bank.all (fun q => decide (q.r%64≠39))=true := by decide +kernel
      have N : q.r%64≠39 := of_decide_eq_true (List.all_eq_true.mp B q hq)
      unfold MinYRec167Gap6AstraBank.refineT at H
      exact N (by omega)
    · obtain ⟨⟨q,hq,s,E⟩,_,_⟩ := h29
      have H : r=MinYRec167Gap6R39Adjacent.refineT q s := same _ E
      have Q : q=MinYRec167Gap6R39Fresh.first := by
        simpa [MinYRec167Gap6R39Adjacent.bank,MinYRec167Gap6R39Fresh.first] using hq
      subst q
      change 90047376807+1099511627776*t=4916263+8388608*s at H
      omega
    · obtain ⟨⟨q,hq,s,E⟩,_,_⟩ := h30
      have H : r=MinYRec167Gap6R39TerminalBank.refineT q s := same _ E
      have B : MinYRec167Gap6R39TerminalBank.bank.all (fun q => decide (1099511627776%q.m=0 ∧ 90047376807%q.m≠q.r%q.m))=true := by decide +kernel
      obtain ⟨M,N⟩ := of_decide_eq_true (List.all_eq_true.mp B q hq)
      have K := congrArg (fun n : Nat => n%q.m) H
      change (90047376807+1099511627776*t)%q.m=(q.r+q.m*s)%q.m at K
      simp only [Nat.add_mod, Nat.mul_mod, M, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod] at K
      exact N K
    · obtain ⟨⟨q,hq,s,E⟩,_,_⟩ := h31
      have H : r=MinYRec167Gap6R39ShadowSource.refineT q s := same _ E
      have Q : q=MinYRec167Gap6R39ShadowFresh.first := by
        simpa [MinYRec167Gap6R39ShadowSource.bank,MinYRec167Gap6R39ShadowFresh.first] using hq
      subst q
      change 90047376807+1099511627776*t=3844752259315912615+4611686018427387904*s at H
      omega

  · obtain ⟨⟨s,E⟩,_,_⟩:=h32
    have H : r=MinYRec167Gap6Shadow17Bridge.refineT s := same _ E
    change 90047376807+1099511627776*t=57556688323586420135+147573952589676412928*s at H
    have E' : t=52347503+134217728*s := by omega
    unfold off32 at hoff
    omega
theorem witness :
    LiveNow (A.at (MinYRec167Gap6Fresh.u (refineT 0))) ∧
    ¬Job32Shadow17BridgeDelta.Updated (A.at (MinYRec167Gap6Fresh.u (refineT 0))) := fresh 0 (by unfold off32; decide)
theorem paid (t : Nat) (get : Rest28Triple.Get (A.at (MinYRec167Gap6Fresh.u (refineT t)))) :
    Transfer (A.at (MinYRec167Gap6Fresh.u (refineT t))) :=
  MinYRec167Gap6Charge20EndpointsActive.paid t get
end MinYRec167Gap6Charge20EndpointsFresh
#print axioms MinYRec167Gap6Charge20EndpointsFresh.fresh
#print axioms MinYRec167Gap6Charge20EndpointsFresh.witness
#print axioms MinYRec167Gap6Charge20EndpointsFresh.paid
