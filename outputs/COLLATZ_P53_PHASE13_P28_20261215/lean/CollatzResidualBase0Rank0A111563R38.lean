import A1563R38

namespace CollatzResidualBase0Rank0A111563R38

open CollatzCharacterBridge.CoberturaInverted VecinosResiduals
open CollatzResidualBase0Rank0Cylinder45 (Excluded)
open CollatzResidualBase0Rank0A11Favorable (PriorAdmitted Removed)
open Base0Lift1Direct (a1)
open A1563History (seed w)
open A1563R38 (Hit)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def Remaining0 : Prop := A1563R38.Outside38

theorem remaining_iff : CollatzResidualBase0Rank0A11855.Remaining0 ↔ Remaining0 :=
  ⟨fun old i admitted noFavor no443 no205 no343 _ =>
      old i admitted noFavor no443 no205 no343, A1563R38.restore⟩

theorem convergence_iff_remaining :
    (∀ n : Nat, 0<n → Converges n) ↔ Remaining0 :=
  CollatzResidualBase0Rank0A11855.convergence_iff_remaining.trans remaining_iff

theorem convergence_iff_exterior :
    (∀ n : Nat, 0<n → Converges n) ↔
      (∀ i, PriorAdmitted i → ¬Removed i → i%2048≠443 → i%256≠205 →
        i%512≠343 → ¬Hit i → Transfer i) :=
  convergence_iff_remaining

theorem fresh4951 :
    PriorAdmitted 4951 ∧ ¬Removed 4951 ∧ 4951%2048≠443 ∧ 4951%256≠205 ∧ 4951%512=343 :=
  CollatzResidualBase0Rank0A11855.fresh4951

theorem pending2845 :
    PriorAdmitted 2845 ∧ ¬Removed 2845 ∧ 2845%2048≠443 ∧ 2845%256≠205 ∧
      2845%512≠343 ∧ ¬Hit 2845 := by
  obtain ⟨admitted,noFavor,no443,no205,no343⟩ := CollatzResidualBase0Rank0A11855.pending2845
  exact ⟨admitted,noFavor,no443,no205,no343,fun hit => (by decide : (2845:Nat)%2048≠1563) (A1563R38.support hit)⟩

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

private theorem prefixWitness {i s : Nat} {rev : Bool}
    (pre : Base0Direct27.Prefix i s rev) (eq : i=seed 60148311707) : False := by
  have residue : i%1024=539 := by rw [eq]; decide +kernel
  cases pre <;> omega

private theorem bankWitnessTerminal {i s : Nat} (row : A11Favorable.Bank i s)
    (eq : i=seed 60148311707) : s=227490478208588953287360928307192 := by
  change i=213031778404750880810477906343451 at eq
  cases row <;> unfold A11Favorable.a at eq <;> omega

theorem witnessValuation :
    w 60148311707+1=2^38*5320638968702318843 ∧
    (5320638968702318843:Nat)%2=1 ∧
    (3^24*5320638968702318843+1:Nat)%8=4 := by
  unfold w
  decide +kernel

theorem freshWitness :
    let i := seed 60148311707
    PriorAdmitted i ∧ ¬Removed i ∧ i%2048≠443 ∧ i%256≠205 ∧ i%512≠343 ∧ Hit i := by
  refine ⟨?_,?_,by decide,by decide,by decide,A1563R38.hitWitness⟩
  · have eligible : Eligible0 (seed 60148311707) := by
      have three : (seed 60148311707+1)%3≠0 := by decide
      have dyadic : (seed 60148311707+1)%8192≠0 := by decide
      have bphase : seed 60148311707%4=3 := by decide
      refine ⟨fun h => three (Nat.dvd_iff_mod_eq_zero.mp h),
        fun h => dyadic (Nat.dvd_iff_mod_eq_zero.mp h),?_⟩
      rintro (⟨b,_,_,eq,_,_⟩ | ⟨b,_,_,eq,_,_⟩) <;> omega
    refine guardedAdmitted (by decide) eligible (by decide) ?_ (by decide)
      (by decide) (by decide) (by decide)
    rintro ⟨_,_,_,_,pre,_,_,_⟩
    exact prefixWitness pre rfl
  · rintro ⟨_,_,s,h,u,bank,entry,odd,phase⟩
    rw [bankWitnessTerminal bank rfl] at entry
    have powEq : 2^h*u=2^0*227490478208588953287360928307193 := entry.symm.trans (by decide)
    have hEq := Base0K1L15.uniqueOddPow h 0 u 227490478208588953287360928307193 odd
      (by decide) powEq
    subst h
    have uEq : u=227490478208588953287360928307193 :=
      Nat.mul_left_cancel (Nat.pow_pos (by decide)) powEq
    subst u
    exact (by decide : (3^0*227490478208588953287360928307193:Nat)%4≠3) phase

end CollatzResidualBase0Rank0A111563R38
