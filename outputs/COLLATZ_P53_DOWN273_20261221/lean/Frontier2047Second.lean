import Frontier2047Wide
namespace Frontier2047Second
open CollatzCharacterBridge.CoberturaInverted
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CentralBridge (Below LiveNow Rest)
open P53Balance (newRank NewDown)
open CollatzResidualBase0Rank0P53Phase1107Nine (Remaining0)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def A (m : Nat) := 36205467554899+53496602689536*m
def C (m : Nat) := 1488256471039+2199023255552*m
def OK (m : Nat) : Prop := m%9=0 ∨ m%9=3 ∨ m%9=4 ∨ m%9=6 ∨ m%9=7

theorem gates : ∀ r : Fin 9, OK r.val →
    GapSkewFast103.good (A r.val) (53496602689536*9) (C r.val) (2199023255552*9)=true := by
  unfold OK
  decide +kernel

theorem pay (m : Nat) (ok : OK m) (ih : Below (A m)) : Transfer (A m) := by
  let r := m%9
  let t := m/9
  have et : r+9*t=m := Nat.mod_add_div m 9
  have ea : A r +(53496602689536*9)*t=A m := by unfold A; rw [←et]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have ec : C r +(2199023255552*9)*t=C m := by unfold C; rw [←et]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have hr : OK r := by
    unfold OK at ok ⊢
    have e3 : r%3=m%3 := Nat.mod_mod_of_dvd m (by decide : 3 ∣ 9)
    have e9 : r%9=m%9 := by unfold r; omega
    rwa [e9]
  have h := CentralBridge.below _ ih
  rw [←ea] at h
  have pj := GapSkewFast103.paid (A r) _ (C r) _ t h
    (gates ⟨r,Nat.mod_lt _ (by decide)⟩ hr)
    (by intro w; unfold C; omega) (by intro w; unfold C; omega)
    (by intro w; unfold C; omega) (by intro w; unfold C; omega)
  rw [ec] at pj
  have c0 := shift_meet (xp ⟨36205467554899,53496602689536⟩) 0 (xp ⟨1488256471039,2199023255552⟩) 16 (by decide +kernel) m
  have c1 := shift_meet (yp ⟨1488256471039,2199023255552⟩) 23 (yp ⟨36205467554899,53496602689536⟩) 7 (by decide +kernel) m
  rw [xp_at,xp_at] at c0
  rw [yp_at,yp_at] at c1
  exact fun hx => c1 (pj (c0 hx))


def Cut (i : Nat) : Prop := Frontier2047Wide.Cut i ∨ (∃ t, OK t ∧ i=A t)

theorem payCut (i : Nat) (c : Cut i) : Below i → Transfer i := by
  rcases c with ⟨m,ok,rfl⟩|⟨t,ok,rfl⟩
  · exact Frontier2047Wide.pay m ok
  · exact pay t ok

theorem remaining_iff : Remaining0 ↔ Rest Cut := by
  refine ⟨fun rem i hl _ => rem i hl.1 hl.2, ?_⟩
  intro ext
  have aux : ∀ n : Nat, ∀ i, newRank i=n → LiveNow i → Transfer i := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n rec i hr live
    by_cases hit : Cut i
    · apply payCut i hit
      intro j hj down
      have low : newRank j<n := by unfold NewDown at down; omega
      exact rec _ low j rfl hj
    · exact ext i live hit
  exact fun i hp hn => aux _ i rfl ⟨hp,hn⟩

theorem strict_over_wide : Cut (A 0) ∧ LiveNow (A 0) ∧ ¬Frontier2047Wide.Cut (A 0) := by
  refine ⟨Or.inr ⟨0,by unfold OK; decide +kernel,rfl⟩,⟨?_,?_⟩,?_⟩
  · exact Salida545875.activeA 5754704
  · rintro ⟨v,_,_,e⟩
    unfold A NineCRT.origin NineCRT.idx at e
    omega
  · rintro ⟨v,ok,e⟩
    have eq : v=2 := by unfold A Frontier2047Wide.A at e; omega
    subst v
    exact (by unfold Frontier2047Wide.OK; decide +kernel : ¬Frontier2047Wide.OK 2) ok
#print axioms pay
#print axioms remaining_iff
#print axioms strict_over_wide
end Frontier2047Second
