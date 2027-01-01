import Frontier2047Direct
namespace Frontier2047Wide
open CollatzCharacterBridge.CoberturaInverted
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CentralBridge (Below LiveNow Rest)
open P53Balance (newRank NewDown)
open CollatzResidualBase0Rank0P53Phase1107Nine (Remaining0)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def A (m : Nat) := 541065761875+17832200896512*m
def C (m : Nat) := 33361451007+1099511627776*m
def OK (m : Nat) : Prop := m%3≠2 ∧ m%9≠3

theorem gates : ∀ r : Fin 9, OK r.val →
    GapSkewFast103.good (A r.val) (17832200896512*9) (C r.val) (1099511627776*9)=true := by
  unfold OK
  decide +kernel

theorem pay (m : Nat) (ok : OK m) (ih : Below (A m)) : Transfer (A m) := by
  let r := m%9
  let t := m/9
  have et : r+9*t=m := Nat.mod_add_div m 9
  have ea : A r +(17832200896512*9)*t=A m := by unfold A; rw [←et]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have ec : C r +(1099511627776*9)*t=C m := by unfold C; rw [←et]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have hr : OK r := by
    unfold OK at ok ⊢
    have e3 : r%3=m%3 := Nat.mod_mod_of_dvd m (by decide : 3 ∣ 9)
    have e9 : r%9=m%9 := by unfold r; omega
    rwa [e3,e9]
  have h := CentralBridge.below _ ih
  rw [←ea] at h
  have pj := GapSkewFast103.paid (A r) _ (C r) _ t h
    (gates ⟨r,Nat.mod_lt _ (by decide)⟩ hr)
    (by intro w; unfold C; omega) (by intro w; unfold C; omega)
    (by intro w; unfold C; omega) (by intro w; unfold C; omega)
  rw [ec] at pj
  have c0 := shift_meet (xp ⟨541065761875,17832200896512⟩) 0 (xp ⟨33361451007,1099511627776⟩) 15 (by decide +kernel) m
  have c1 := shift_meet (yp ⟨33361451007,1099511627776⟩) 22 (yp ⟨541065761875,17832200896512⟩) 7 (by decide +kernel) m
  rw [xp_at,xp_at] at c0
  rw [yp_at,yp_at] at c1
  exact fun hx => c1 (pj (c0 hx))

def Cut (i : Nat) : Prop := ∃ m, OK m ∧ i=A m
theorem remaining_iff : Remaining0 ↔ Rest Cut := by
  refine ⟨fun rem i hl _ => rem i hl.1 hl.2, ?_⟩
  intro ext
  have aux : ∀ n : Nat, ∀ i, newRank i=n → LiveNow i → Transfer i := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n rec i hr live
    by_cases hit : Cut i
    · obtain ⟨u,ok,rfl⟩ := hit
      apply pay u ok
      intro j hj down
      have low : newRank j<n := by unfold NewDown at down; omega
      exact rec _ low j rfl hj
    · exact ext i live hit
  exact fun i hp hn => aux _ i rfl ⟨hp,hn⟩

theorem strict_over_expanded : Cut (A 0) ∧ LiveNow (A 0) ∧ ¬Frontier512Expanded.Cut (A 0) := by
  refine ⟨⟨0,by unfold OK; decide +kernel,rfl⟩,⟨?_,?_⟩,?_⟩
  · exact Salida545875.activeA 86000
  · rintro ⟨v,_,_,e⟩
    unfold A NineCRT.origin NineCRT.idx at e
    omega
  · rintro (⟨v,e⟩|⟨v,e⟩|⟨v,e⟩|⟨v,e⟩)
    · unfold A FrontierQuarterCanonical.origin at e; omega
    · unfold A Frontier512Repair.origin at e; omega
    · unfold A Frontier512Periodic.origin6261 at e; omega
    · unfold A Frontier512Periodic.origin9333 at e; omega
#print axioms pay
#print axioms remaining_iff
#print axioms strict_over_expanded
end Frontier2047Wide
