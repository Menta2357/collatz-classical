import Job26Gap6OddInverseDelta
import MinYRec167Gap6OddWide64_PENDING
namespace MinYRec167Gap6OddWideFresh
open CentralBridge K16Q64 Phase85Unweighted CollatzCharacterBridge.CoberturaInverted
open MinYRec167Gap6OddWide64 (refineT)
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
theorem off71 : ¬MinYRec167Gap6Direct.Guard 71 := by
  rintro ⟨g,mem,v,eq⟩
  have B : MinYRec167Gap6Direct.bank.all
    (fun g => decide (71%g.m ≠ g.r%g.m))=true := by decide +kernel
  have N : 71%g.m ≠ g.r%g.m := of_decide_eq_true (List.all_eq_true.mp B g mem)
  apply N
  have H := congrArg (fun n : Nat => n%g.m) eq
  change 71%g.m=(g.r+g.m*v)%g.m at H
  rw [Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] at H
  exact H

theorem fresh (t : Nat) (off4 : t%4≠0) (off : ¬MinYRec167Gap6Direct.Guard (refineT t)) :
    LiveNow (A.at (MinYRec167Gap6Fresh.u (refineT t))) ∧
    ¬Job26Gap6OddInverseDelta.Updated (A.at (MinYRec167Gap6Fresh.u (refineT t))) := by
  let r := refineT t
  obtain ⟨L,R⟩:=MinYRec167Gap6Fresh.fresh r
  refine ⟨L,?_⟩
  intro h
  rcases h with ((old|h24)|h25)|h26
  · exact R old
  · obtain ⟨⟨s,G,E⟩,_,_⟩:=h24
    have H : r=s := by
      change A.at (MinYRec167Gap6Fresh.u r)=A.at (MinYRec167Gap6Fresh.u s) at E
      simp only [A,Prog.at,MinYRec167Gap6Fresh.u] at E
      omega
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
    have H : r=MinYRec167Gap6OddInverse.refineT s := by
      change A.at (MinYRec167Gap6Fresh.u r)=A.at (MinYRec167Gap6Fresh.u (MinYRec167Gap6OddInverse.refineT s)) at E
      simp only [A,Prog.at,MinYRec167Gap6Fresh.u] at E
      omega
    change refineT t=MinYRec167Gap6OddInverse.refineT s at H
    unfold refineT MinYRec167Gap6OddInverse.refineT at H
    exact off4 (by omega)

theorem oldSubset (w : Nat) : MinYRec167Gap6OddInverse.refineT w=refineT (4*w) := by
  unfold MinYRec167Gap6OddInverse.refineT refineT
  omega

theorem witness :
    LiveNow (A.at (MinYRec167Gap6Fresh.u (refineT 1))) ∧
    ¬Job26Gap6OddInverseDelta.Updated (A.at (MinYRec167Gap6Fresh.u (refineT 1))) :=
  fresh 1 (by decide) off71
theorem paid (t : Nat) (get : Rest28Triple.Get (A.at (MinYRec167Gap6Fresh.u (refineT t)))) :
    Transfer (A.at (MinYRec167Gap6Fresh.u (refineT t))) :=
  MinYRec167Gap6OddWide64Active.paid t get
end MinYRec167Gap6OddWideFresh
#print axioms MinYRec167Gap6OddWideFresh.fresh
#print axioms MinYRec167Gap6OddWideFresh.witness
#print axioms MinYRec167Gap6OddWideFresh.paid
