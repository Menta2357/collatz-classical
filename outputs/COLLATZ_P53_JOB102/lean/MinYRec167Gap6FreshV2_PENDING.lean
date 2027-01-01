import MinYRec167FreshHP_PENDING
import MinYRec167Gap6Direct_PENDING
import Job22Wide198Delta
namespace MinYRec167Gap6Fresh
open RepairCore RepairBoth Phase85Unweighted CentralBridge K16Q64
open CollatzCharacterBridge.CoberturaInverted
open Q19Decode (Walk)
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
def u (t : Nat) := 783864971268484865694981800934274356818069261311281740939731195014189854+883423532389192164791648750371459257913741948437809479060803100646309888*t
def k (t : Nat) := 4969129610907388009325759484298450478548334411130010594939373950109158285930068298960440+5600257945783307936669432915073003132951276140478003373383875809234751732712091800305664*t
theorem Q (t : Nat) : MinYRecIngress167.A+MinYRecIngress167.B*u t=MinYRecIngress167.D*(113+128*k t) := by
  unfold MinYRecIngress167.A MinYRecIngress167.B MinYRecIngress167.D u k
  omega
theorem de (t : Nat) : 8+9*k t=32768+65536*(682406105013526795714291921366669529829940943911286855384130333724707406209878764200+769078392212673514252088870783340884346946491459686742560651890306286096106091708416*t) := by unfold k;omega
theorem noOld (t : Nat) : ¬Pass (113+128*k t) ∧ ¬∃ tag i, Q19Rec.Derives tag i (113+128*k t) := by
  have W : Walk 1 (113+128*k t) (8+9*k t) := .step _ (.nil _)
  exact ⟨impossible W (by rw [de];exact MinYRecUniform167HistoricFresh.wall32768 _), rejects W (by rw [de];omega)⟩
theorem before (t : Nat) : LiveNow (A.at (u t)) ∧ ¬RepairDelta.Updated (A.at (u t)) := by
  obtain ⟨b,j,F⟩:=MinYRecUniform167HistoricFresh.frame167 (u t) (k t) (Q t)
  have R:=MinYRecIngress167Link.residue (u t) (k t) (Q t)
  have P : u t%32768≠9062 := by rw [←Nat.mod_mod_of_dvd _ (show 32768∣4194304 by decide),R];decide
  obtain ⟨L,G⟩:=RepairNet.fresh167 F (by omega) (noOld t).2 P
  refine ⟨L,?_⟩
  rintro (old|⟨t',_,eq⟩|⟨u',h',a',b',t',s',G',R',eq⟩)
  · exact G old
  · have H0 : (A.at (u t))%2048=167 := by simp only [A,Prog.at];omega
    have H1 : Q19Second.org t'%2048=1021 := by
      unfold Q19Second.org Q19Second.u Q19Mask.org Q19Mask.w Rest28Shadow34.a Rest28Shadow34.ad
      omega
    rw [eq] at H0;omega
  · have U : u'=u t := by simp only [A,Prog.at] at eq;omega
    subst u'
    have C := RepairNet.unique_c F G'.2.1 G'.2.2.1 (by have := G'.2.2.2;omega)
    have S : s'=113+128*k t := by have F0:=F.2.2.2;have G0:=G'.2.2.2;omega
    subst s'
    exact (noOld t).1 (RepairBoth.reentry R').2.1
theorem beforeIndependent (t : Nat) : LiveNow (A.at (u t)) ∧ ¬Independent469Delta.Updated (A.at (u t)) := by
  obtain ⟨L,R⟩:=before t
  have P : (A.at (u t))%2048=167 := by simp only [A,Prog.at];omega
  refine ⟨L,fun g => ?_⟩
  have B := (MinYRecCommonLateFresh.beforeLate _ (by omega)).mp g
  have C := MinYRecCommonMiddleFresh.beforeMiddle _ (.inl P) B
  rcases C with old|⟨t',_,eq⟩
  · exact R old
  · have H : Q19Second.org t'%2048=1021 := by
      unfold Q19Second.org Q19Second.u Q19Mask.org Q19Mask.w Rest28Shadow34.a Rest28Shadow34.ad
      omega
    rw [eq] at P;omega
theorem disjoint (t s : Nat) : A.at (u t)≠A.at (MinYRec167WideFresh.u s) := by
  intro E
  have H : u t=MinYRec167WideFresh.u s := by simp only [A,Prog.at] at E;omega
  have R := congrArg (fun x : Nat => x%883423532389192164791648750371459257913741948437809479060803100646309888) H
  have L : u t%883423532389192164791648750371459257913741948437809479060803100646309888=783864971268484865694981800934274356818069261311281740939731195014189854 := by
    unfold u
    rw [Nat.add_mod,Nat.mul_mod]
    simp
  have Q : MinYRec167WideFresh.u s%883423532389192164791648750371459257913741948437809479060803100646309888=342153205073888783299157425748544727861198287092377001409329644691034910 := by
    unfold MinYRec167WideFresh.u
    rw [Nat.add_mod,Nat.mul_mod]
    simp
  change u t % 883423532389192164791648750371459257913741948437809479060803100646309888 = MinYRec167WideFresh.u s % 883423532389192164791648750371459257913741948437809479060803100646309888 at R
  rw [L,Q] at R
  contradiction
theorem fresh (t : Nat) : LiveNow (A.at (u t)) ∧ ¬Job22Wide198Delta.Updated (A.at (u t)) := by
  obtain ⟨L,R⟩:=beforeIndependent t
  refine ⟨L,fun g => ?_⟩
  rcases g with ((old|job20)|job21)|job22
  · exact R old
  · obtain ⟨⟨s,E⟩,_,_⟩:=job20
    rw [MinYRec167WideFresh.oldSubset] at E
    exact disjoint t _ E
  · obtain ⟨⟨s,E⟩,_,_⟩:=job21
    have P : (A.at (u t))%2048=167 := by simp only [A,Prog.at];omega
    have H : Q19Second.org (MinYRecShadow2Wide145Active.t s)%2048=1021 := by
      unfold Q19Second.org Q19Second.u Q19Mask.org Q19Mask.w Rest28Shadow34.a Rest28Shadow34.ad
      omega
    rw [E] at P;omega
  · obtain ⟨⟨s,_,E⟩,_,_⟩:=job22
    exact disjoint t s E
theorem paid (t : Nat) (G : MinYRec167Gap6Direct.Guard t) (get : Rest28Triple.Get (A.at (u t))) : Transfer (A.at (u t)) :=
  MinYRec167Gap6DirectActive.paid t G get
end MinYRec167Gap6Fresh
#print axioms MinYRec167Gap6Fresh.fresh
#print axioms MinYRec167Gap6Fresh.paid
#print axioms MinYRec167Gap6Fresh.disjoint
