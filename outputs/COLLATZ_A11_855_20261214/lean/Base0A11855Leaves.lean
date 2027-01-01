import Base0A11855

namespace Base0A11855Leaves

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

private theorem qOriginPhase (q : Nat) : Base0K1L15.a q%32=17 := by
  unfold Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a
  omega

private theorem noCylinder45 {i : Nat} (phase : i%196608≠45) : ¬Excluded i := by
  intro hit
  rcases hit with ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ <;>
    (unfold Base0Return45.originalA at eq; omega)

private theorem origin59_mod54 (j : Nat) : Base0Lift59Direct.a59 j%54=9 := by
  unfold Base0Lift59Direct.a59
  simp only [Nat.reducePow]
  omega

private theorem origin1_mod54 (j : Nat) : Base0Lift1Direct.a1 j%54=9 := by
  unfold Base0Lift1Direct.a1
  omega

private theorem origin63_mod54 (j : Nat) : CollatzResidualBase0Rank0Phase63.a j%54=9 := by
  unfold CollatzResidualBase0Rank0Phase63.a
  omega

private theorem origin117_mod54 (j : Nat) : CollatzResidualBase0Rank0Phase117.a j%54=9 := by
  unfold CollatzResidualBase0Rank0Phase117.a
  omega

/-- Admission of an odd source outside the former 9 mod 54 sector. -/
theorem payOuterAny (rem : Base0A11855.Remaining0) (i : Nat)
    (odd : i%2=1) (ternary : i%3≠2) (no54 : i%54≠9)
    (reserve : i%8192≠8191)
    (no15 : i%32≠15) (no17 : i%32≠17) (no45 : i%196608≠45)
    (no103 : i%128≠103) (no443 : i%2048≠443)
    (no205 : i%256≠205) (no343 : i%512≠343) : Transfer i := by
  by_cases neighbor : Fusion701Pruned.NeighborGuard i
  · rcases neighbor with ⟨c,k,d,eq,book,phase⟩ | ⟨c,k,d,eq,book,phase⟩
    · omega
    · rw [eq]
      exact (Base0Neighbors.base0_odd_transfer Fusion701Cobertura.stable c k d book phase).mp
  by_cases direct : Base0Direct27.Direct i
  · exact Base0Direct27.transfer i direct
  by_cases favorable : CollatzResidualBase0Rank0A11Favorable.Removed i
  · exact CollatzResidualBase0Rank0A11Favorable.transferRemoved favorable
  have eligible : Eligible0 i := by
    refine ⟨?_,?_,neighbor⟩
    · rintro ⟨k,eq⟩; omega
    · rintro ⟨k,eq⟩; omega
  apply rem i ?_ favorable no443 no205 no343
  refine ⟨odd,eligible,no15,direct,noCylinder45 no45,no103,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun hit => no17 (Base0K1FirstCut.retired_phase hit)
  · exact fun hit => no17 (Base0K1Q0.removed_phase hit)
  · exact fun hit => no17 (Base0K1Q3.removed_phase hit)
  · exact fun hit => no17 (Base0K1Q6.removed_phase hit)
  · exact fun hit => no17 (Base0K1L15.direct17_phase hit)
  · exact fun hit => no17 (Base0K1L15.removed_phase hit)
  · exact fun hit => no17 (Base0K1L15Odds.removed_phase hit)
  · rintro ⟨q,_,_,_,_,_,rfl,_⟩; exact no17 (qOriginPhase q)
  · rintro ⟨q,_,_,_,_,_,rfl,_⟩; exact no17 (qOriginPhase q)
  · rintro ⟨q,_,_,_,_,_,rfl,_⟩; exact no17 (qOriginPhase q)
  · rintro ⟨q,_,_,_,_,_,rfl,_⟩; exact no17 (qOriginPhase q)
  · exact fun hit => no17 (Base0K1Q9.removedPhase hit)
  · exact fun hit => no17 (Base0Reserve15.removedPhase hit)
  · exact fun hit => no17 (Base0Corte58Q12.removed58Phase hit)
  · exact fun hit => no17 (Base0Corte58Q12.removedQ12Phase hit)
  · exact fun hit => no17 (Base0Q12H5H4R0.removedPhase hit)
  · exact fun hit => no17 (Base0Q12H4RPos.removedPhase hit)
  · exact fun hit => no17 (Base0Q12H3_52.removedPhase hit)
  · intro p eq; exact no54 (eq.symm ▸ origin59_mod54 p)
  · intro n eq; exact no54 (eq.symm ▸ origin1_mod54 n)
  · rintro ⟨n,eq⟩; exact no54 (eq.symm ▸ origin63_mod54 n)
  · rintro ⟨n,eq⟩; exact no54 (eq.symm ▸ origin117_mod54 n)

theorem payOuterOdd (rem : Base0A11855.Remaining0) (i : Nat)
    (odd : i%2=1) (ternary : i%3=1) (reserve : i%8192≠8191)
    (no15 : i%32≠15) (no17 : i%32≠17) (no45 : i%196608≠45)
    (no103 : i%128≠103) (no443 : i%2048≠443)
    (no205 : i%256≠205) (no343 : i%512≠343) : Transfer i :=
  payOuterAny rem i odd (by omega) (by omega) reserve no15 no17 no45
    no103 no443 no205 no343

theorem payU1 (rem : Base0A11855.Remaining0) (t : Nat) :
    Transfer (Base0A11855.u1 t) := by
  apply payOuterOdd rem <;> unfold Base0A11855.u1 <;> omega

theorem payU3 (rem : Base0A11855.Remaining0) (t : Nat) :
    Transfer (Base0A11855.u3 t) := by
  apply payOuterOdd rem <;> unfold Base0A11855.u3 <;> omega

theorem payU5 (rem : Base0A11855.Remaining0) (t : Nat) :
    Transfer (Base0A11855.u5 t) := by
  apply payOuterOdd rem <;> unfold Base0A11855.u5 <;> omega

theorem payU6 (rem : Base0A11855.Remaining0) (t : Nat) :
    Transfer (Base0A11855.u6 t) := by
  apply payOuterOdd rem <;> unfold Base0A11855.u6 <;> omega

theorem payU7 (rem : Base0A11855.Remaining0) (t : Nat) :
    Transfer (Base0A11855.u7 t) := by
  apply payOuterOdd rem <;> unfold Base0A11855.u7 <;> omega

theorem payU4 (rem : Base0A11855.Remaining0) (t : Nat) :
    Transfer (Base0A11855.u4 t) := by
  let q := 290+432*t
  have source : Base0A11855.u4 t=Base0A11443.a q := by
    unfold Base0A11855.u4 Base0A11443.a q
    omega
  rw [source]
  apply Base0A11443.transferViaB q
  apply payOuterOdd rem
  · unfold Base0A11443.b q; omega
  · unfold Base0A11443.b q; omega
  · unfold Base0A11443.b q; omega
  · unfold Base0A11443.b q; omega
  · unfold Base0A11443.b q; omega
  · unfold Base0A11443.b q; omega
  · unfold Base0A11443.b q; omega
  · unfold Base0A11443.b q; omega
  · unfold Base0A11443.b q; omega
  · unfold Base0A11443.b q; omega

theorem transferFamilyOfEven (rem : Base0A11855.Remaining0) (t : Nat)
    (e0 : Transfer (Base0A11855.u0 t))
    (e2 : Transfer (Base0A11855.u2 t))
    (e8 : Transfer (Base0A11855.u8 t))
    (e9 : Transfer (Base0A11855.u9 t))
    (e10 : Transfer (Base0A11855.u10 t))
    (e11 : Transfer (Base0A11855.u11 t))
    (e12 : Transfer (Base0A11855.u12 t)) : Transfer (Base0A11855.a t) :=
  Base0A11855.transferViaB t
    (Base0A11855.transferBOfAux t e0 (payU1 rem t) e2 (payU3 rem t)
      (payU4 rem t) (payU5 rem t) (payU6 rem t) (payU7 rem t)
      e8 e9 e10 e11 e12)

end Base0A11855Leaves
