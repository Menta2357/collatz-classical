import MinYRecUniform167HistoricFreshV2_PENDING
import MinYRecCommonMiddleFresh_PENDING
import MinYRecCommonLateFresh_PENDING
import MinYRecHeightFreeRealV2_PENDING
namespace MinYRec167FreshHP
open CentralBridge Phase85Unweighted K16Q64
open MinYRecUniform167HistoricFresh (u w before uEq)
set_option maxHeartbeats 6000000
def v (t : Nat) := 1713840524118512668097739+2871591950767410355080996*t
theorem ingress (t : Nat) :
    Portable167HeightFree.x.at (v t)=Portable167HeightFreeAdmission.ingressX (w t) := by
  simp only [Portable167HeightFree.x,PortableCollatz.Prog.at,v,Portable167HeightFreeAdmission.ingressX,w]
  omega
theorem fresh (t : Nat) : LiveNow (A.at (u t)) ∧ ¬Independent469Delta.Updated (A.at (u t)) := by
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
theorem support (t : Nat) :
    ∃ v' w', Portable167HeightFree.x.at v'=Portable167HeightFreeAdmission.ingressX w' ∧
      K16Q64.A.at (MinYRecUniformReal167.uorig w')=A.at (u t) := by
  exact ⟨v t,w t,ingress t,by rw [uEq]⟩
theorem paid (t : Nat) (get : Rest28Triple.Get (A.at (u t))) :
    CollatzCharacterBridge.CoberturaInverted.Transfer (A.at (u t)) := by
  rw [←uEq] at get ⊢
  exact MinYRecHeightFreeReal.paid (ingress t) get
end MinYRec167FreshHP
#print axioms MinYRec167FreshHP.fresh
#print axioms MinYRec167FreshHP.support
#print axioms MinYRec167FreshHP.paid
