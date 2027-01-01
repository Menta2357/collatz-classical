import CollatzResidualBase0Historical620

/-! Exact domain of the historical exclusions. This only reorganises the
    remaining transfer obligations. There is no new orbital edge. -/
namespace Base0Domain620
open CollatzCharacterBridge.CoberturaInverted VecinosResiduals Base0Regional574
open CollatzResidualBase0Historical620 (Added Covered0 Remaining0)
open Base0Reserve15Witness (Outside)
set_option maxHeartbeats 1500000

private theorem gap (j : Nat) : Added (w (Base0Reserve14Gap7.t j)) :=
  ⟨_, by unfold Base0Reserve14Gap7.t; omega, rfl⟩

private theorem early {u : Nat} (h : CollatzResidualBase0WholeQ.Covered0 u) :
    Added u := by
  rcases h with (((((prior | ⟨j,rfl,_⟩) | ⟨v,rfl⟩) | ⟨r,rfl⟩) | ⟨s,rfl,_⟩) | ⟨s,rfl⟩)
  · rcases prior with early | ⟨v,h,p,d,e,rfl,_,_,guard⟩
    · rcases early with rupture | ⟨j,rfl⟩
      · rcases rupture with reserve | ⟨f,a,v,d,rfl,phase,_⟩
        · rcases reserve with ⟨v,h,d,rfl,phase,_⟩ | ⟨j,rfl⟩
          · exact ⟨v,phase,rfl⟩
          · exact ⟨Base0Reserve67.t j,by unfold Base0Reserve67.t; omega,rfl⟩
        · exact ⟨v,phase,rfl⟩
      · exact ⟨Base0Shadow32.t j,by unfold Base0Shadow32.t; omega,rfl⟩
    · exact ⟨v,guard.1,rfl⟩
  all_goals exact gap _

theorem covered_iff_added (u : Nat) : Covered0 u ↔ Added u := by
  refine ⟨?_, Or.inr⟩
  rintro (((((old | ⟨v,h,d,rfl,phase,_⟩) | ⟨r,rfl⟩) | ⟨x,phase,rfl⟩) | ⟨y,full,rfl⟩) | added)
  · exact early old
  · exact ⟨v,phase,rfl⟩
  · exact ⟨Base0Reserve15Whole.t r,by unfold Base0Reserve15Whole.t; omega,
      by unfold Base0Reserve15Whole.orig Base0Reserve15Whole.t w; omega⟩
  · exact ⟨x,((CollatzResidualBase0SisterPhases.six_exact x).mp (Or.inl phase)).1,rfl⟩
  · exact ⟨y,full.1,rfl⟩
  · exact added

theorem single_residue (u : Nat) : Covered0 u ↔ u%75497472 = 45774844 := by
  rw [covered_iff_added]
  constructor
  · rintro ⟨t,ht,rfl⟩
    unfold w
    omega
  · intro hu
    exact ⟨620+1024*(u/75497472), by omega, by unfold w; omega⟩

theorem admissible (t : Nat) : LowRank (w t) ∧ Eligible0 (w t) := by
  unfold w
  refine ⟨⟨1,31743+36864*t,by decide,by omega,by omega⟩,?_,?_,?_⟩
  · rintro ⟨m,hm⟩; omega
  · rintro ⟨m,hm⟩; omega
  · rintro (⟨b,k,c,atIndex,reserve,phase⟩ | ⟨b,_,_,atIndex,_,_⟩)
    · have residue : (9*b+1)%64=56 := by omega
      match k with
      | 0 => simp at reserve; omega
      | 1 => simp at reserve phase; omega
      | k+2 =>
        rw [show 2*4^(k+2)*c=32*(4^k*c) by
          rw [Nat.pow_add]
          change 2*(4^k*(2*2*2*2))*c=(2*2*2*2*2)*(4^k*c)
          ac_rfl] at reserve
        omega
    · omega

theorem high_iff (t : Nat) : 1024 ∣ B t+1 ↔ t%1024=620 := by
  unfold B
  constructor
  · rintro ⟨d,hd⟩
    have e : 803*1024*d+620=1024*(1478+1715*t)+t := by omega
    rw [show 803*1024*d=1024*(803*d) by omega] at e
    have r := congrArg (fun z : Nat => z%1024) e
    change (1024*(803*d)+620)%1024=(1024*(1478+1715*t)+t)%1024 at r
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.add_comm, Nat.add_mul_mod_self_left] at r
    exact r.symm
  · intro ht
    exact ⟨1326+2187*(t/1024),by omega⟩

theorem domain (t : Nat) : Covered0 (w t) ↔ 1024 ∣ B t+1 := by
  rw [covered_iff_added, high_iff]
  constructor
  · rintro ⟨x,h,he⟩
    unfold w at he
    rwa [show t=x by omega]
  · exact fun h => ⟨t,h,rfl⟩

def LowOrders : Prop := ∀ t, ¬1024 ∣ B t+1 → Transfer (w t)

theorem split_remaining : Remaining0 ↔ Outside ∧ LowOrders := by
  constructor
  · intro rest
    refine ⟨CollatzResidualBase0Historical620.outside rest,?_⟩
    intro t ht
    exact rest _ (admissible t).1 (admissible t).2 (fun hc => ht ((domain t).mp hc))
  · rintro ⟨ext,low⟩ u rk el free
    by_cases h : u%73728=63484
    · have e : u = w (u/73728) := by unfold w; omega
      let v := u/73728
      change u=w v at e
      rw [e] at free ⊢
      exact low v (fun hv => free ((domain v).mpr hv))
    · exact ext u rk el h

theorem convergence_iff_split :
    (∀ n : Nat, 0<n → Converges n) ↔ ((Outside ∧ LowOrders) ∧ CollatzResidualP2H0.Remaining65) :=
  CollatzResidualBase0Historical620.convergence_iff_remaining.trans
    (and_congr split_remaining Iff.rfl)
end Base0Domain620
