import Job27Wide64Delta
import MinYRec167Gap6AstraBankV2_PENDING
namespace MinYRec167Gap6AstraFresh
open CentralBridge K16Q64 Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open MinYRec167Gap6AstraBank
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
theorem off10 : ¬MinYRec167Gap6Direct.Guard 10 := by
  rintro ⟨g,mem,v,eq⟩
  have B : MinYRec167Gap6Direct.bank.all
    (fun g => decide (10%g.m ≠ g.r%g.m))=true := by decide +kernel
  have N : 10%g.m ≠ g.r%g.m := of_decide_eq_true (List.all_eq_true.mp B g mem)
  apply N
  have H := congrArg (fun n : Nat => n%g.m) eq
  change 10%g.m=(g.r+g.m*v)%g.m at H
  rw [Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] at H
  exact H

def first : Row := ⟨10,97081699313877721960330072267948171135126244281164360949053610760413181784731050067325,570685720339951976262881983984712100465916756368012301383649589924726903625172974354432,0,8,4,12,829365923435353820028288547070322852627035532198853349201485338800873549075026587879854,4875350274935449109714542574119395952027187289753292590336100207677256789954114433254464,155506110644128841255304102575685534867569162287285002975278501025163790451567485227472,914128176550396708071476732647386741005097616828742360688018788939485648116396456235212⟩
theorem first_mem : first∈bank := by decide +kernel
theorem off7 {g : Row} (mem : g∈bank) : g.r%64≠7 := by
  have B : bank.all (fun g => decide (g.r%64≠7))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp B g mem)
theorem fresh {g : Row} (mem : g∈bank) (t : Nat) (off : ¬MinYRec167Gap6Direct.Guard (refineT g t)) :
    LiveNow (A.at (MinYRec167Gap6Fresh.u (refineT g t))) ∧
    ¬Job27Wide64Delta.Updated (A.at (MinYRec167Gap6Fresh.u (refineT g t))) := by
  let r := refineT g t
  obtain ⟨L,R⟩ := MinYRec167Gap6Fresh.fresh r
  refine ⟨L,?_⟩
  have neq : r%64≠7 := by
    change (g.r+64*t)%64≠7
    have H := off7 mem
    omega
  have same (s : Nat) (E : A.at (MinYRec167Gap6Fresh.u r)=A.at (MinYRec167Gap6Fresh.u s)) : r=s := by
    simp only [A,Prog.at,MinYRec167Gap6Fresh.u] at E
    omega
  intro h
  rcases h with (((old|h24)|h25)|h26)|h27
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

theorem witness :
    LiveNow (A.at (MinYRec167Gap6Fresh.u (refineT first 0))) ∧
    ¬Job27Wide64Delta.Updated (A.at (MinYRec167Gap6Fresh.u (refineT first 0))) :=
  fresh first_mem 0 off10
theorem paid {g : Row} (mem : g∈bank) (t : Nat) (get : Rest28Triple.Get (A.at (MinYRec167Gap6Fresh.u (refineT g t)))) :
    Transfer (A.at (MinYRec167Gap6Fresh.u (refineT g t))) :=
  MinYRec167Gap6AstraBankActive.paid mem t get
end MinYRec167Gap6AstraFresh
#print axioms MinYRec167Gap6AstraFresh.fresh
#print axioms MinYRec167Gap6AstraFresh.witness
#print axioms MinYRec167Gap6AstraFresh.paid
