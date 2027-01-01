import Even4DirectPort
namespace Even4HoldoutUnion
open CentralBridge CollatzCharacterBridge.CoberturaInverted Phase85Unweighted
open J22EarlyOddSource (a b)
structure Row where
  z0 : Nat
  zd : Nat
  c0 : Nat
  cd : Nat
  l : Nat
  r : Nat
  deriving Repr
def Row.z (e : Row) (v : Nat) := e.z0+e.zd*v
def Row.s1 (e : Row) : Prog :=
  ⟨10269216608115228529+30359882774148562944*e.z0,30359882774148562944*e.zd⟩
def Row.s3 (e : Row) : Prog :=
  ⟨311927454471500066589+922181439264762599424*e.z0,922181439264762599424*e.zd⟩
def Row.c (e : Row) : Prog := ⟨e.c0,e.cd⟩
def Row.links (e : Row) : Bool :=
  meet (yp e.s1) e.l (xp e.c) 0 && meet (yp e.c) 0 (xp e.s3) e.r
theorem bridge (e : Row) (v : Nat) (hl : e.links=true) (hc : Transfer (e.c.at v)) :
    J22Rest28W173H1Direct.Bridge (e.z v) := by
  simp only [Row.links,Bool.and_eq_true] at hl
  have H := shift_meet (yp e.s1) e.l (xp e.c) 0 hl.1 v
  have G := shift_meet (yp e.c) 0 (xp e.s3) e.r hl.2 v
  rw [yp_at,xp_at] at H G
  have s1eq : e.s1.at v=10269216608115228529+30359882774148562944*e.z v := by
    unfold Row.s1 Row.z Prog.at
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have s3eq : e.s3.at v=311927454471500066589+922181439264762599424*e.z v := by
    unfold Row.s3 Row.z Prog.at
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [s1eq] at H
  rw [s3eq] at G
  exact fun hx => G (hc (H hx))

private theorem historical (z : Nat) (hz : J22Rest28W173H1Direct.Bridge z)
    (ih : RankedUnion.Lower Joint1001.Candidate (a (173+512*z))) :
    Transfer (a (173+512*z)) := by
  rw [show a (173+512*z)=32346101093147148119037+95627921278110315577344*z by unfold a; omega] at ih
  apply J22EarlyOddSource.route
  rw [show b (173+512*z)=427884025338134521+1264995115589523456*z by unfold b; omega]
  have T1 := J22Rest28RankedCore.pay 32346101093147148119037 95627921278110315577344 10269216608115228529 30359882774148562944 z ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T2 := J22Rest28RankedCore.pay 32346101093147148119037 95627921278110315577344 311927454471500066589 922181439264762599424 z ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T3 := J22Rest28RankedCore.pay 32346101093147148119037 95627921278110315577344 246461198594765484711 728637186579565510656 z ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have T4 := J22Rest28RankedCore.pay 32346101093147148119037 95627921278110315577344 10269216608115228523 30359882774148562944 z ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have H0 := shift_meet (xp ⟨427884025338134521,1264995115589523456⟩) 11 (xp ⟨10269216608115228529,30359882774148562944⟩) 14 (by decide +kernel) z
  rw [xp_at,xp_at] at H0
  have H2 := shift_meet (yp ⟨311927454471500066589,922181439264762599424⟩) 11 (xp ⟨246461198594765484711,728637186579565510656⟩) 17 (by decide +kernel) z
  rw [yp_at,xp_at] at H2
  have H3 := shift_meet (yp ⟨246461198594765484711,728637186579565510656⟩) 17 (xp ⟨10269216608115228523,30359882774148562944⟩) 14 (by decide +kernel) z
  rw [yp_at,xp_at] at H3
  have H4 := shift_meet (yp ⟨10269216608115228523,30359882774148562944⟩) 14 (yp ⟨427884025338134521,1264995115589523456⟩) 11 (by decide +kernel) z
  rw [yp_at,yp_at] at H4

  exact fun hx => H4 (T4 (H3 (T3 (H2 (T2 (hz (T1 (H0 hx))))))))




def rows : List Row := [⟨616,1024,7112718445981425627644,11817250826203334794572,22,19⟩,⟨474,2048,5473998116566510060428,23634501652406669589144,22,19⟩,⟨506,2048,3895524803256909515172,15756334434937779726096,21,18⟩,⟨1130,2048,6522212213551510706600,11817250826203334794572,23,20⟩,⟨1498,2048,17291248942769844855000,23634501652406669589144,22,19⟩,⟨1530,2048,11773692020725799378220,15756334434937779726096,21,18⟩,⟨1818,2048,31476209738937580467456,35451752478610004383716,23,20⟩,⟨2042,2048,15712775629460244309744,15756334434937779726096,21,18⟩]
theorem links : rows.all Row.links=true := by decide +kernel
def Proposed (i : Nat) : Prop :=
  ∃ e∈rows, ∃ v, Even4DirectPort.Domain (e.c.at v) ∧ i=a (173+512*e.z v)
def Cut (i : Nat) := Joint1001.Candidate i ∨ Proposed i

theorem solves : RankedUnion.Solves Joint1001.Candidate Proposed := by
  rintro i ⟨e,he,v,hv,rfl⟩ _ _ ih
  exact historical _ (bridge _ _ (List.all_eq_true.mp links _ he) (Even4DirectPort.direct _ hv)) ih

theorem remaining_iff : Rest Joint1001.Candidate ↔ Rest Cut := RankedUnion.cut solves

theorem exact_delta (i : Nat) :
    (LiveNow i ∧ ¬Joint1001.Candidate i ∧ Cut i) ↔ Proposed i := by
  constructor
  · rintro ⟨_,ho,h|p⟩
    · exact (ho h).elim
    · exact p
  · rintro ⟨e,he,v,hv,rfl⟩
    have eq : JointGate92V7Last22Guard.edge22 (188+1024*(173+512*e.z v)) = a (173+512*e.z v) := by
      unfold JointGate92V7Last22Guard.edge22 a
      omega
    have live := J22HistoricalGuardExact.edge_alive_fresh (188+1024*(173+512*e.z v))
    rw [eq] at live
    exact ⟨live.1,live.2,.inr ⟨e,he,v,hv,rfl⟩⟩
end Even4HoldoutUnion
