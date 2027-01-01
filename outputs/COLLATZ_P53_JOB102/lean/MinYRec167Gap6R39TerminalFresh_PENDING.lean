import Job29R39AdjacentDelta
import MinYRec167Gap6R39TerminalBank_PENDING
namespace MinYRec167Gap6R39TerminalFresh
open CentralBridge K16Q64 Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open MinYRec167Gap6R39TerminalBank
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
theorem offGuard {g : Row} (mem : g∈bank) (t : Nat) : ¬MinYRec167Gap6Direct.Guard (refineT g t) := by
  rintro ⟨h,hh,v,eq⟩
  have B : bank.all (fun g => MinYRec167Gap6Direct.bank.all (fun h => decide (g.m%h.m=0 ∧ g.r%h.m≠h.r%h.m)))=true := by decide +kernel
  have B1 := List.all_eq_true.mp B g mem
  obtain ⟨M,N⟩ := of_decide_eq_true (List.all_eq_true.mp B1 h hh)
  have H := congrArg (fun n : Nat => n%h.m) eq
  change (g.r+g.m*t)%h.m=(h.r+h.m*v)%h.m at H
  simp only [Nat.add_mod, Nat.mul_mod, M, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod] at H
  exact N H

theorem mod64 {g : Row} (mem : g∈bank) (t : Nat) : refineT g t %64=39 := by
  have B : bank.all (fun g => decide (g.r%64=39 ∧ g.m%64=0))=true := by decide +kernel
  obtain ⟨R,M⟩ := of_decide_eq_true (List.all_eq_true.mp B g mem)
  unfold refineT
  rw [Nat.add_mod, Nat.mul_mod, R, M, Nat.zero_mul, Nat.zero_mod, Nat.add_zero] <;> decide

def first : Row := ⟨459815,2097152,243246908917729388079077371827254921482685436419170293632144037657630676455294313008267483,1109413040340866641855042576866280323305742174379415913889814802813669100647336262145015808,21,17,7,3,36528235688992824902042235639006489712094859657581549755565575357171208226543868735822517,166599860176309800046026634524986233548179040667038295235391424284221259369213254148867387,2462874952792010054300658389750956080012190043744099223025458381283510599109854919208708273,11232807033451274748782306090771088273470639515591586128134374878488399644054279654218285056⟩
theorem first_mem : first∈bank := by decide +kernel
theorem fresh {g : Row} (mem : g∈bank) (t : Nat) :
    LiveNow (A.at (MinYRec167Gap6Fresh.u (refineT g t))) ∧
    ¬Job29R39AdjacentDelta.Updated (A.at (MinYRec167Gap6Fresh.u (refineT g t))) := by
  let r := refineT g t
  obtain ⟨L,R⟩ := MinYRec167Gap6Fresh.fresh r
  refine ⟨L,?_⟩
  have off := offGuard mem t
  have residue : r%64=39 := mod64 mem t
  have neq : r%64≠7 := by omega
  have same (s : Nat) (E : A.at (MinYRec167Gap6Fresh.u r)=A.at (MinYRec167Gap6Fresh.u s)) : r=s := by
    simp only [A,Prog.at,MinYRec167Gap6Fresh.u] at E
    omega
  intro h
  rcases h with (((((old|h24)|h25)|h26)|h27)|h28)|h29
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
    change g.r+g.m*t=4916263+8388608*s at H
    let d := Nat.gcd g.m 8388608
    have B : bank.all (fun g => decide (g.m%(Nat.gcd g.m 8388608)=0 ∧ 8388608%(Nat.gcd g.m 8388608)=0 ∧ g.r%(Nat.gcd g.m 8388608)≠4916263%(Nat.gcd g.m 8388608)))=true := by decide +kernel
    obtain ⟨M0,M1,N⟩ := of_decide_eq_true (List.all_eq_true.mp B g mem)
    have HM0 : g.m%d=0 := M0
    have HM1 : 8388608%d=0 := M1
    have HN : g.r%d≠4916263%d := N
    have K := congrArg (fun n : Nat => n%d) H
    change (g.r+g.m*t)%d=(4916263+8388608*s)%d at K
    simp only [Nat.add_mod, Nat.mul_mod, HM0, HM1, Nat.zero_mul, Nat.zero_mod, Nat.add_zero, Nat.mod_mod] at K
    exact HN K

theorem witness :
    LiveNow (A.at (MinYRec167Gap6Fresh.u (refineT first 0))) ∧
    ¬Job29R39AdjacentDelta.Updated (A.at (MinYRec167Gap6Fresh.u (refineT first 0))) :=
  fresh first_mem 0
theorem paid {g : Row} (mem : g∈bank) (t : Nat) (get : Rest28Triple.Get (A.at (MinYRec167Gap6Fresh.u (refineT g t)))) :
    Transfer (A.at (MinYRec167Gap6Fresh.u (refineT g t))) :=
  MinYRec167Gap6R39TerminalBankActive.paid mem t get
end MinYRec167Gap6R39TerminalFresh
#print axioms MinYRec167Gap6R39TerminalFresh.fresh
#print axioms MinYRec167Gap6R39TerminalFresh.witness
#print axioms MinYRec167Gap6R39TerminalFresh.paid
