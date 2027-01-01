import J22Rest28W221Guarded1107
namespace J22Rest28W221Pay
open CentralBridge CollatzCharacterBridge.CoberturaInverted
def c0 : Nat := 5533082838924605011
def cd : Nat := 12808075545343924992
set_option maxHeartbeats 15000000
def C (z : Nat) := c0+cd*z

private theorem residue (a m r p v0 g sd inv k z v : Nat)
    (hg : 0<g) (hd : cd=g*sd) (hm : m=g*p)
    (hinv : inv*sd=1+p*k) (hr : r<p)
    (h0 : C r=a+m*v0) (h : C z=a+m*v) : z%p=r := by
  change c0+cd*r=a+m*v0 at h0
  change c0+cd*z=a+m*v at h
  have e : cd*z+m*v0=cd*r+m*v := by
    apply Nat.add_left_cancel (n:=c0)
    calc
      c0+(cd*z+m*v0) = (c0+cd*z)+m*v0 := by ac_rfl
      _ = (a+m*v)+m*v0 := by rw [h]
      _ = (a+m*v0)+m*v := by ac_rfl
      _ = (c0+cd*r)+m*v := by rw [h0]
      _ = c0+(cd*r+m*v) := by ac_rfl
  have eq : sd*z+p*v0=sd*r+p*v := by
    apply Nat.eq_of_mul_eq_mul_left hg
    simp only [Nat.mul_add, ←Nat.mul_assoc]
    rw [hd,hm] at e
    exact e
  have red (x y : Nat) : (inv*(sd*x+p*y))%p=x%p := by
    have mulEq : inv*(sd*x+p*y)=x+p*(k*x+inv*y) := by
      rw [Nat.mul_add,←Nat.mul_assoc,hinv,Nat.add_mul,Nat.one_mul,Nat.mul_add]
      ac_rfl
    rw [mulEq]
    exact Nat.add_mul_mod_self_left _ _ _
  rw [←red z v0,eq,red r v,Nat.mod_eq_of_lt hr]


theorem notGuard (z : Nat) (hz : z%67108864≠28305674) : ¬ Phase1107GuardedCandidate.Cut (C z) := by
  rintro ⟨v,h,_⟩
  apply hz
  have eq : C z=11239179347+17179869184*v := by rw [h]; rfl
  exact residue 11239179347 17179869184 28305674 67108864 21102676196428958 256 50031545098999707 31389331 23401628875045919 z v
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) eq

theorem notNet (z : Nat) : ¬ Phase1107AdaptiveNet.Cut (C z) := by
  rintro ⟨row,hr,v,eq,_⟩
  have all : Phase1107AdaptiveDirect.rows.all (fun r => decide (r.a%768=339 ∧ r.d%768=0)) = true := by decide +kernel
  obtain ⟨ha,hd⟩ := of_decide_eq_true (List.all_eq_true.mp all row hr)
  have he : (row.a+row.d*v)%768=339 := by
    rw [Nat.add_mod,Nat.mul_mod,ha,hd]; simp
  change C z=row.a+row.d*v at eq
  have hz : (C z)%768=595 := by unfold C c0 cd; omega
  rw [eq,he] at hz
  contradiction

theorem pay (z : Nat)
    (ih : RankedUnion.Lower Joint1001.Candidate (41311218712969990204413+95627921278110315577344*z)) :
    Transfer (5533082838924605011+12808075545343924992*z) := by
  by_cases hg : z%67108864=28305674
  · exact J22Rest28W221Guarded1107.payFrom z hg ih
  exact J22Rest28W66Retained.pay 41311218712969990204413 95627921278110315577344
    5533082838924605011 12808075545343924992 z ih
    (by decide +kernel) (PortV7ExteriorGuard.notRemoved _ _ _ (by unfold PortV7ExteriorGuard.Avoids; decide +kernel))
    (notNet z) (notGuard z hg) (by decide +kernel) (by decide +kernel)
end J22Rest28W221Pay
