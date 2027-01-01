import Frontier2047Second
namespace Frontier2047Ternary
open CollatzCharacterBridge.CoberturaInverted
open Phase85Unweighted (shift_meet xp yp xp_at yp_at)
open CentralBridge (Below LiveNow Rest)
open P53Balance (newRank NewDown)
open CollatzResidualBase0Rank0P53Phase1107Nine (Remaining0)
set_option maxHeartbeats 150000000
set_option maxRecDepth 16384

def A (m : Nat) := 541065761875+17832200896512*m
def C (m : Nat) := 33361451007+1099511627776*m
def OK (m : Nat) : Prop := m%3≠2 ∧ m%27≠3

theorem gates1 : ∀ r : Fin 27, OK r.val →
    GapSkewFast103.good (A r.val) (17832200896512*27) (C r.val) (1099511627776*27)=true := by
  unfold OK
  decide +kernel

theorem pay1 (m : Nat) (ok : OK m) (ih : Below (A m)) : Transfer (A m) := by
  let r := m%27
  let t := m/27
  have et : r+27*t=m := Nat.mod_add_div m 27
  have ea : A r +(17832200896512*27)*t=A m := by unfold A; rw [←et]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have ec : C r +(1099511627776*27)*t=C m := by unfold C; rw [←et]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have hr : OK r := by
    unfold OK at ok ⊢
    have e3 : r%3=m%3 := Nat.mod_mod_of_dvd m (by decide : 3 ∣ 27)
    have e9 : r%27=m%27 := by unfold r; omega
    rwa [e3,e9]
  have h := CentralBridge.below _ ih
  rw [←ea] at h
  have pj := GapSkewFast103.paid (A r) _ (C r) _ t h
    (gates1 ⟨r,Nat.mod_lt _ (by decide)⟩ hr)
    (by intro w; unfold C; omega) (by intro w; unfold C; omega)
    (by intro w; unfold C; omega) (by intro w; unfold C; omega)
  rw [ec] at pj
  have c0 := shift_meet (xp ⟨541065761875,17832200896512⟩) 0 (xp ⟨33361451007,1099511627776⟩) 15 (by decide +kernel) m
  have c1 := shift_meet (yp ⟨33361451007,1099511627776⟩) 22 (yp ⟨541065761875,17832200896512⟩) 7 (by decide +kernel) m
  rw [xp_at,xp_at] at c0
  rw [yp_at,yp_at] at c1
  exact fun hx => c1 (pj (c0 hx))


def B (m : Nat) := 36205467554899+53496602689536*m
def D (m : Nat) := 1488256471039+2199023255552*m
def OK2 (m : Nat) : Prop := m%3≠2 ∧ m%27≠10

theorem gates2 : ∀ r : Fin 27, OK2 r.val →
    GapSkewFast103.good (B r.val) (53496602689536*27) (D r.val) (2199023255552*27)=true := by
  unfold OK2
  decide +kernel

theorem pay2 (m : Nat) (ok : OK2 m) (ih : Below (B m)) : Transfer (B m) := by
  let r := m%27
  let t := m/27
  have et : r+27*t=m := Nat.mod_add_div m 27
  have ea : B r +(53496602689536*27)*t=B m := by unfold B; rw [←et]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have ec : D r +(2199023255552*27)*t=D m := by unfold D; rw [←et]; simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have hr : OK2 r := by
    unfold OK2 at ok ⊢
    have e3 : r%3=m%3 := Nat.mod_mod_of_dvd m (by decide : 3 ∣ 27)
    have e9 : r%27=m%27 := by unfold r; omega
    rwa [e3,e9]
  have h := CentralBridge.below _ ih
  rw [←ea] at h
  have pj := GapSkewFast103.paid (B r) _ (D r) _ t h
    (gates2 ⟨r,Nat.mod_lt _ (by decide)⟩ hr)
    (by intro w; unfold D; omega) (by intro w; unfold D; omega)
    (by intro w; unfold D; omega) (by intro w; unfold D; omega)
  rw [ec] at pj
  have c0 := shift_meet (xp ⟨36205467554899,53496602689536⟩) 0 (xp ⟨1488256471039,2199023255552⟩) 16 (by decide +kernel) m
  have c1 := shift_meet (yp ⟨1488256471039,2199023255552⟩) 23 (yp ⟨36205467554899,53496602689536⟩) 7 (by decide +kernel) m
  rw [xp_at,xp_at] at c0
  rw [yp_at,yp_at] at c1
  exact fun hx => c1 (pj (c0 hx))



def Cut (i : Nat) : Prop := (∃ m, OK m ∧ i=A m) ∨ (∃ t, OK2 t ∧ i=B t)

theorem pay (i : Nat) (c : Cut i) : Below i → Transfer i := by
  rcases c with ⟨m,ok,rfl⟩|⟨t,ok,rfl⟩
  · exact pay1 m ok
  · exact pay2 t ok

theorem remaining_iff : Remaining0 ↔ Rest Cut := by
  refine ⟨fun rem i hl _ => rem i hl.1 hl.2, ?_⟩
  intro ext
  have aux : ∀ n : Nat, ∀ i, newRank i=n → LiveNow i → Transfer i := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n rec i hr live
    by_cases hit : Cut i
    · apply pay i hit
      intro j hj down
      have low : newRank j<n := by unfold NewDown at down; omega
      exact rec _ low j rfl hj
    · exact ext i live hit
  exact fun i hp hn => aux _ i rfl ⟨hp,hn⟩

theorem strict_over_second : Cut (A 12) ∧ LiveNow (A 12) ∧ ¬Frontier2047Second.Cut (A 12) := by
  refine ⟨Or.inl ⟨12,by unfold OK; decide +kernel,rfl⟩,⟨?_,?_⟩,?_⟩
  · exact Salida545875.activeA 34098224
  · rintro ⟨v,_,_,e⟩
    unfold A NineCRT.origin NineCRT.idx at e
    omega
  · rintro (⟨v,ok,e⟩|⟨t,ok,e⟩)
    · have eq : v=12 := by unfold A Frontier2047Wide.A at e; omega
      subst v
      exact (by unfold Frontier2047Wide.OK; decide +kernel : ¬Frontier2047Wide.OK 12) ok
    · unfold A Frontier2047Second.A at e
      omega
#print axioms pay1
#print axioms pay2
#print axioms remaining_iff
#print axioms strict_over_second
end Frontier2047Ternary
