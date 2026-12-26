import Even594ParametricPort
import J22Rest28W173Even854Table
namespace Even594HoldoutCore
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
def Row.c (e : Row) : Prog := ⟨594+1024*e.c0,1024*e.cd⟩
def Row.k (e : Row) : Prog := ⟨55+96*e.c0,96*e.cd⟩
def Row.origin (e : Row) : Prog :=
  ⟨32346101093147148119037+95627921278110315577344*e.z0,95627921278110315577344*e.zd⟩
def Row.links (e : Row) : Bool :=
  meet (yp e.s1) e.l (xp e.c) 0 && meet (yp e.c) 0 (xp e.s3) e.r
def Row.admiss (e : Row) (r : Nat) : Bool :=
  let A:=e.origin.at r
  let AD:=e.origin.d*64
  let K:=e.k.at r
  let KD:=e.k.d*64
  J22Rest28RankedCore.leafCore A AD K KD &&
  @decide (PortV7ExteriorGuard.Avoids K KD) (by unfold PortV7ExteriorGuard.Avoids; infer_instance) &&
  decide (JointGate92V7Last22Guard.Avoid42 K KD) &&
  decide (J22Rest28RankedCore.LateOK K KD)

theorem origin_eq (e : Row) (v : Nat) : a (173+512*e.z v)=e.origin.at v := by
  unfold a Row.z Row.origin Prog.at
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
  omega

theorem kpay (e : Row) (v : Nat) (hv : e.admiss (v%64)=true)
    (ih : RankedUnion.Lower Joint1001.Candidate (a (173+512*e.z v))) :
    Transfer (e.k.at v) := by
  let r:=v%64
  let q:=v/64
  have eq : v=r+64*q := by dsimp [r,q]; omega
  have aa : a (173+512*e.z v)=e.origin.at r+(e.origin.d*64)*q := by
    rw [origin_eq,eq]
    simp only [Prog.at,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have kk : e.k.at v=e.k.at r+(e.k.d*64)*q := by
    rw [eq]
    simp only [Prog.at,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have h : e.admiss r=true := hv
  simp only [Row.admiss,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,he⟩,hf⟩,hl⟩ := h
  rw [aa] at ih
  rw [kk]
  exact J22Rest28RankedCore.pay _ _ _ _ q ih hc (PortV7ExteriorGuard.notRemoved _ _ _ he) hf hl

theorem bridge (e : Row) (v : Nat) (hl : e.links=true) (hk : Transfer (e.k.at v)) :
    J22Rest28W173H1Direct.Bridge (e.z v) := by
  simp only [Row.links,Bool.and_eq_true] at hl
  have ek : e.k.at v = Even594ParametricPort.k (e.c0+e.cd*v) := by
    unfold Row.k Prog.at Even594ParametricPort.k
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have ec : e.c.at v = Even594ParametricPort.c (e.c0+e.cd*v) := by
    unfold Row.c Prog.at Even594ParametricPort.c
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  rw [ek] at hk
  have hc : Transfer (e.c.at v) := by
    rw [ec]
    exact Even594ParametricPort.route _ hk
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



theorem solve (e : Row) (v : Nat) (hl : e.links=true) (hv : e.admiss (v%64)=true)
    (ih : RankedUnion.Lower Joint1001.Candidate (a (173+512*e.z v))) :
    Transfer (a (173+512*e.z v)) :=
  historical _ (bridge e v hl (kpay e v hv ih)) ih

end Even594HoldoutCore
