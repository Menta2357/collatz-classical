import Base0A11Cut205

namespace CollatzResidualBase0Rank0A11Cut205

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open CollatzResidualBase0Rank0A11Favorable (PriorAdmitted Removed)
open Base0Lift1Direct (a1)
open A11Favorable (Bank)

def Remaining0 : Prop := Base0A11Cut205.Remaining0

theorem remaining_iff : CollatzResidualBase0Rank0A11443.Remaining0 ↔ Remaining0 :=
  ⟨fun old i admitted noFavor no443 _ => old i admitted noFavor no443, Base0A11Cut205.restore⟩

theorem convergence_iff_remaining : (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0A11443.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0<n → Converges n) ↔
      (∀ i, PriorAdmitted i → ¬Removed i → i%2048≠443 → i%256≠205 → Transfer i) := by
  apply convergence_iff_remaining.trans
  constructor
  · intro rem i admitted noFavor no443 no205
    exact rem i admitted noFavor no443 (fun hit => no205 ((Base0A11Cut205.support_iff i).mp hit))
  · intro rem i admitted noFavor no443 no205
    exact rem i admitted noFavor no443 (fun hit => no205 ((Base0A11Cut205.support_iff i).mpr hit))

theorem fresh973 : PriorAdmitted 973 ∧ ¬Removed 973 ∧ 973%2048≠443 ∧ 973%256=205 := by
  obtain ⟨admitted,noFavor,no443,hit⟩ := Base0A11Cut205.fresh973
  exact ⟨admitted,noFavor,no443,(Base0A11Cut205.support_iff 973).mp hit⟩

private theorem origin117_mod54 (j : Nat) : CollatzResidualBase0Rank0Phase117.a j%54=9 := by
  unfold CollatzResidualBase0Rank0Phase117.a
  omega

private theorem origin63_mod54 (j : Nat) : CollatzResidualBase0Rank0Phase63.a j%54=9 := by
  unfold CollatzResidualBase0Rank0Phase63.a
  omega

private theorem origin59_mod54 (j : Nat) : Base0Lift59Direct.a59 j%54=9 := by
  unfold Base0Lift59Direct.a59
  simp only [Nat.reducePow]
  omega

private theorem origin1_mod54 (j : Nat) : a1 j%54=9 := by
  unfold a1
  omega

private theorem qOriginPhase (q : Nat) : Base0K1L15.a q%32=17 := by
  unfold Base0K1L15.a Base0K1Direct17.a Base0K1FirstCut.a
  omega

private theorem noCylinder45 {i : Nat} (phase : i%196608≠45) : ¬Excluded i := by
  intro hit
  rcases hit with ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ | ⟨j,eq⟩ <;>
    (unfold Base0Return45.originalA at eq; omega)

private theorem guardedAdmitted {i : Nat} (odd : i%2=1) (eligible : Eligible0 i)
    (no15 : i%32≠15) (direct : ¬Base0Direct27.Direct i) (no45 : i%196608≠45)
    (no103 : i%128≠103) (no17 : i%32≠17) (no54 : i%54≠9) : PriorAdmitted i := by
  refine ⟨odd,eligible,no15,direct,noCylinder45 no45,no103,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun hit => no17 (Base0K1FirstCut.retired_phase hit)
  · exact fun hit => no17 (Base0K1Q0.removed_phase hit)
  · exact fun hit => no17 (Base0K1Q3.removed_phase hit)
  · exact fun hit => no17 (Base0K1Q6.removed_phase hit)
  · exact fun hit => no17 (Base0K1L15.direct17_phase hit)
  · exact fun hit => no17 (Base0K1L15.removed_phase hit)
  · exact fun hit => no17 (Base0K1L15Odds.removed_phase hit)
  · rintro ⟨q,_,_,_,_,_,rfl,_⟩
    exact no17 (qOriginPhase q)
  · rintro ⟨q,_,_,_,_,_,rfl,_⟩
    exact no17 (qOriginPhase q)
  · rintro ⟨q,_,_,_,_,_,rfl,_⟩
    exact no17 (qOriginPhase q)
  · rintro ⟨q,_,_,_,_,_,rfl,_⟩
    exact no17 (qOriginPhase q)
  · exact fun hit => no17 (Base0K1Q9.removedPhase hit)
  · exact fun hit => no17 (Base0Reserve15.removedPhase hit)
  · exact fun hit => no17 (Base0Corte58Q12.removed58Phase hit)
  · exact fun hit => no17 (Base0Corte58Q12.removedQ12Phase hit)
  · exact fun hit => no17 (Base0Q12H5H4R0.removedPhase hit)
  · exact fun hit => no17 (Base0Q12H4RPos.removedPhase hit)
  · exact fun hit => no17 (Base0Q12H3_52.removedPhase hit)
  · intro p eq
    exact no54 (eq.symm ▸ origin59_mod54 p)
  · intro n eq
    exact no54 (eq.symm ▸ origin1_mod54 n)
  · rintro ⟨n,eq⟩
    exact no54 (eq.symm ▸ origin63_mod54 n)
  · rintro ⟨n,eq⟩
    exact no54 (eq.symm ▸ origin117_mod54 n)

private theorem prefix2845 {i s : Nat} {rev : Bool}
    (pre : Base0Direct27.Prefix i s rev) (seed : i=2845) : False := by
  cases pre <;> omega

private theorem bank2845_terminal {i s : Nat} (row : Bank i s) (seed : i=2845) :
    s=1013 := by
  cases row <;> unfold A11Favorable.a at seed <;> omega

theorem pending2845 :
    PriorAdmitted 2845 ∧ ¬Removed 2845 ∧ 2845%2048≠443 ∧ 2845%256≠205 := by
  refine ⟨?_,?_,by decide,by decide⟩
  · refine guardedAdmitted (by decide) ?_ (by decide) ?_ (by decide) (by decide)
      (by decide) (by decide)
    · refine ⟨?_,?_,?_⟩
      · rintro ⟨k,eq⟩
        omega
      · rintro ⟨k,eq⟩
        omega
      · rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,k,e,eq,book,_⟩)
        · omega
        · have multiple : 81*b+25=32*(4^k*e) := by simpa [Nat.mul_assoc] using book
          omega
    · rintro ⟨_,_,_,_,pre,_,_,_⟩
      exact prefix2845 pre rfl
  · rintro ⟨_,_,s,h,u,row,entry,odd,phase⟩
    rw [bank2845_terminal row rfl] at entry
    have powEq : 2^h*u=2^1*507 := entry.symm.trans (by decide)
    have hEq := Base0K1L15.uniqueOddPow h 1 u 507 odd (by decide) powEq
    subst h
    have uEq : u=507 := Nat.mul_left_cancel (Nat.pow_pos (by decide)) powEq
    subst u
    exact (by decide : (3^1*507:Nat)%4≠3) phase

end CollatzResidualBase0Rank0A11Cut205
