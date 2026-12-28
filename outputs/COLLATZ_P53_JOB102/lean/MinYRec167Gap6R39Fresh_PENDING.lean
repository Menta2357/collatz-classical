import Job28AstraBankDelta
import MinYRec167Gap6R39Adjacent_PENDING
namespace MinYRec167Gap6R39Fresh
open CentralBridge K16Q64 Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open MinYRec167Gap6R39Adjacent
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
theorem offR39 : ¬MinYRec167Gap6Direct.Guard 4916263 := by
  rintro ⟨g,mem,v,eq⟩
  have B : MinYRec167Gap6Direct.bank.all
    (fun g => decide (4916263%g.m ≠ g.r%g.m))=true := by decide +kernel
  have N : 4916263%g.m ≠ g.r%g.m := of_decide_eq_true (List.all_eq_true.mp B g mem)
  apply N
  have H := congrArg (fun n : Nat => n%g.m) eq
  change 4916263%g.m=(g.r+g.m*v)%g.m at H
  rw [Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] at H
  exact H

def first : Row := ⟨4916263,2600749619642071002021042847668100608507387556975429110648000493636677515330883870066426075,4437652161363466567420170307465121293222968697517663655559259211254676402589345048580063232,23,19,7,3,292914703922738362499886625503451677001481490806278445348079263970856038289591525351624286,499799580528929400138079903574958700644537122001114885706174272852663778107639762446602161,26332589898875968895463058832639518661137299014376219745311004998071359842725199184422564017,44931228133805098995129224363084353093882558062366344512537499513953598576217118616873140224⟩
theorem first_mem : first∈bank := by decide +kernel
theorem off7 {g : Row} (mem : g∈bank) : g.r%64≠7 := by
  have B : bank.all (fun g => decide (g.r%64≠7))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp B g mem)
theorem fresh {g : Row} (mem : g∈bank) (t : Nat) (off : ¬MinYRec167Gap6Direct.Guard (refineT g t)) :
    LiveNow (A.at (MinYRec167Gap6Fresh.u (refineT g t))) ∧
    ¬Job28AstraBankDelta.Updated (A.at (MinYRec167Gap6Fresh.u (refineT g t))) := by
  let r := refineT g t
  obtain ⟨L,R⟩ := MinYRec167Gap6Fresh.fresh r
  refine ⟨L,?_⟩
  have neq : r%64≠7 := by
    change (g.r+8388608*t)%64≠7
    have H := off7 mem
    omega
  have same (s : Nat) (E : A.at (MinYRec167Gap6Fresh.u r)=A.at (MinYRec167Gap6Fresh.u s)) : r=s := by
    simp only [A,Prog.at,MinYRec167Gap6Fresh.u] at E
    omega
  intro h
  rcases h with ((((old|h24)|h25)|h26)|h27)|h28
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
    have M : g.r%64=39 := by
      have B' : bank.all (fun g => decide (g.r%64=39))=true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp B' g mem)
    unfold MinYRec167Gap6AstraBank.refineT at H
    change g.r+8388608*t=q.r+64*s at H
    exact N (by omega)

theorem witness :
    LiveNow (A.at (MinYRec167Gap6Fresh.u (refineT first 0))) ∧
    ¬Job28AstraBankDelta.Updated (A.at (MinYRec167Gap6Fresh.u (refineT first 0))) :=
  fresh first_mem 0 offR39
theorem paid {g : Row} (mem : g∈bank) (t : Nat) (get : Rest28Triple.Get (A.at (MinYRec167Gap6Fresh.u (refineT g t)))) :
    Transfer (A.at (MinYRec167Gap6Fresh.u (refineT g t))) :=
  MinYRec167Gap6R39AdjacentActive.paid mem t get
end MinYRec167Gap6R39Fresh
#print axioms MinYRec167Gap6R39Fresh.fresh
#print axioms MinYRec167Gap6R39Fresh.witness
#print axioms MinYRec167Gap6R39Fresh.paid
