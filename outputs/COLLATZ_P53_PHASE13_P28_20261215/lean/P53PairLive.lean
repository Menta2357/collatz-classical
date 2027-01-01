import P53PairSelector

namespace P53Pair
open CollatzCharacterBridge.CoberturaInverted TerrasClock VecinosResiduals
open P53Three (U)

set_option maxHeartbeats 3000000

theorem noDirect1075 {i : Nat} (phase : i%2048=1075) :
    ¬ Base0Direct27.Direct i := by
  rintro ⟨s,_,h,c,pre,e,odd,last⟩
  have hs : (s+1)%16=4 := by cases pre <;> omega
  by_cases large : 3 ≤ h
  · obtain ⟨k,rfl⟩ := (show ∃ k, h=k+3 from ⟨h-3,by omega⟩)
    rw [Nat.pow_add, Nat.mul_right_comm] at e
    change s+1=2^k*c*8 at e
    omega
  rcases (show h=0 ∨ h=1 ∨ h=2 by omega) with rfl|rfl|rfl
  · change s+1=1*c at e
    omega
  · change s+1=2*c at e
    omega
  · change s+1=4*c at e
    change (9*c)%4=3 at last
    omega

theorem notFavorable1075 {i : Nat} (hp : i%2048=1075) :
    ¬ CollatzResidualBase0Rank0A11Favorable.Removed i := by
  rintro ⟨_,_,_,_,_,row,_,_,_⟩
  cases row <;> unfold A11Favorable.a at hp <;> omega

theorem live1075 (t : Nat) :
    U (1075+6144*t) ∧ (1075+6144*t)%2048=1075 ∧ (1075+6144*t)%32≠3 := by
  have hp : (1075+6144*t)%2048=1075 := by omega
  refine ⟨P53Three.uOfSafe ?_ (noDirect1075 hp) ?_, hp, by omega⟩
  · exact P53Three.affineSafe 1075 6144 t (by unfold P53Three.AffineSafe; decide)
  · exact notFavorable1075 hp

/-- The excluded old dependency is genuine. -/
theorem oldChild (t : Nat) : U (4369459+6291456*t) := by
  rw [show 4369459+6291456*t=1075+6144*(711+1024*t) by omega]
  exact (live1075 _).1

theorem oldUp : ¬ Down 8533 4369459 := by
  unfold Down rank
  decide

theorem check8533 (src : Sources) : Transfer 8533 :=
  fromSources src _ (.inl (by decide))

theorem check1075 (src : Sources) : Transfer 1075 :=
  phase1075 src _ (by decide)

end P53Pair
