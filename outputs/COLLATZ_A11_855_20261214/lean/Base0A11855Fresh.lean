import Base0A11855Complete

namespace Base0A11855Fresh

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

private theorem noPrefix4951 {i s : Nat} {rev : Bool}
    (pre : Base0Direct27.Prefix i s rev) (eq : i=4951) : False := by
  cases pre <;> omega

private theorem terminal4951 {i s : Nat} (row : A11Favorable.Bank i s)
    (eq : i=4951) : s=5288 := by
  cases row <;> unfold A11Favorable.a at eq <;> omega

private theorem noFavor4951 :
    ¬CollatzResidualBase0Rank0A11Favorable.Removed 4951 := by
  rintro ⟨_,_,s,h,u,row,entry,odd,phase⟩
  have terminal := terminal4951 row rfl
  have entry' : 5289=2^h*u := by omega
  cases h with
  | zero =>
      simp at entry' phase
      omega
  | succ h =>
      have even : 5289=2*(2^h*u) := by
        simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          using entry'
      omega

private theorem noCylinder4951 : ¬Excluded 4951 := by
  rintro (⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩) <;>
    (unfold Base0Return45.originalA at eq; omega)

private theorem qOriginPhase (q : Nat) : Base0K1L15.a q%32=17 := by
  unfold Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a
  omega

/-- 4951 satisfies the old residual guards and lies in the newly paid cut. -/
theorem fresh4951 :
    CollatzResidualBase0Rank0A11Favorable.PriorAdmitted 4951 ∧
    ¬CollatzResidualBase0Rank0A11Favorable.Removed 4951 ∧
    4951%2048≠443 ∧ 4951%256≠205 ∧ 4951%512=343 := by
  have eligible : Eligible0 4951 := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨k,eq⟩; omega
    · rintro ⟨k,eq⟩; omega
    · rintro (⟨b,k,d,eq,_,_⟩ | ⟨b,k,d,eq,_,_⟩) <;> omega
  have no17 : 4951%32≠17 := by decide
  have no54 : 4951%54≠9 := by decide
  refine ⟨?_,noFavor4951,by decide,by decide,by decide⟩
  refine ⟨by decide,eligible,by decide,?_,noCylinder4951,by decide,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨_,_,_,_,pre,_,_,_⟩
    exact noPrefix4951 pre rfl
  · exact fun hit => no17 (Base0K1FirstCut.retired_phase hit)
  · exact fun hit => no17 (Base0K1Q0.removed_phase hit)
  · exact fun hit => no17 (Base0K1Q3.removed_phase hit)
  · exact fun hit => no17 (Base0K1Q6.removed_phase hit)
  · exact fun hit => no17 (Base0K1L15.direct17_phase hit)
  · exact fun hit => no17 (Base0K1L15.removed_phase hit)
  · exact fun hit => no17 (Base0K1L15Odds.removed_phase hit)
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    exact no17 (by rw [eq]; exact qOriginPhase q)
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    exact no17 (by rw [eq]; simpa only [CollatzResidualBase0Rank0K1L15Adaptive.a] using qOriginPhase q)
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    exact no17 (by rw [eq]; exact qOriginPhase q)
  · rintro ⟨q,_,_,_,_,_,eq,_⟩
    exact no17 (by rw [eq]; simpa only [CollatzResidualBase0Rank0K1L15Exit147.a] using qOriginPhase q)
  · exact fun hit => no17 (Base0K1Q9.removedPhase hit)
  · exact fun hit => no17 (Base0Reserve15.removedPhase hit)
  · exact fun hit => no17 (Base0Corte58Q12.removed58Phase hit)
  · exact fun hit => no17 (Base0Corte58Q12.removedQ12Phase hit)
  · exact fun hit => no17 (Base0Q12H5H4R0.removedPhase hit)
  · exact fun hit => no17 (Base0Q12H4RPos.removedPhase hit)
  · exact fun hit => no17 (Base0Q12H3_52.removedPhase hit)
  · intro p eq
    exact no54 (by rw [eq]; unfold Base0Lift59Direct.a59; simp only [Nat.reducePow]; omega)
  · intro n eq
    exact no54 (by rw [eq]; unfold Base0Lift1Direct.a1; omega)
  · rintro ⟨n,eq⟩
    exact no54 (by rw [eq]; unfold CollatzResidualBase0Rank0Phase63.a; omega)
  · rintro ⟨n,eq⟩
    exact no54 (by rw [eq]; unfold CollatzResidualBase0Rank0Phase117.a; omega)

end Base0A11855Fresh
